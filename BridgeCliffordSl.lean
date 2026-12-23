-- === [BRIDGE-BLOCK 1 START: Сжатые операторы Клиффорда на W_n и матричное ядро] ===

/-!
# BridgeCliffordSl: Склейка пробоя на W_n и базиса Шевалле sl(2^n - 2)
Автономный модуль на чистом ядре `Init` (без импортов и `Mathlib`).
-/

namespace CliffordOdd.BridgeCliffordSl

abbrev Mat (m : Nat) := Fin m → Fin m → Int

def workDim (n : Nat) : Nat := 2 ^ n - 2

abbrev WorkIdx (n : Nat) := Fin (workDim n)
abbrev WorkMat (n : Nat) := Mat (workDim n)

/-- Вложение рабочего индекса `i ∈ Fin (2^n - 2)` в гиперкуб `𝔽₂ⁿ \ {0, 2^n - 1}`: `i ↦ i + 1`. -/
@[simp] def toCube {n : Nat} (i : WorkIdx n) : Nat := i.val + 1

/-- Обратное проектирование из гиперкуба в `W_n` с поглощением границ `0` и `ω = 2^n - 1`. -/
def fromCube (n x : Nat) : Option (WorkIdx n) :=
  if 1 ≤ x then
    if h2 : x - 1 < workDim n then some ⟨x - 1, h2⟩ else none
  else none

/-- Сжатый оператор левого умножения `L_a^(F)` на выколотом гиперкубе `W_n`. -/
def compressedL {n : Nat} (F : Nat → Nat → Int) (a : WorkIdx n) : WorkMat n :=
  fun i j =>
    match fromCube n (Nat.xor (toCube a) (toCube j)) with
    | some k => if k = i then F (toCube a) (toCube j) else 0
    | none => 0

/-- Сжатый оператор правого умножения `R_b^(F)` на выколотом гиперкубе `W_n`. -/
def compressedR {n : Nat} (F : Nat → Nat → Int) (b : WorkIdx n) : WorkMat n :=
  fun i j =>
    match fromCube n (Nat.xor (toCube j) (toCube b)) with
    | some k => if k = i then F (toCube j) (toCube b) else 0
    | none => 0

@[simp] def matAdd {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j + B i j
@[simp] def matSub {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j - B i j
@[simp] def matSmul {m : Nat} (c : Int) (A : Mat m) : Mat m := fun i j => c * A i j

def matMul {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => Fin.foldl m (fun acc k => acc + A i k * B k j) 0

def matComm {m : Nat} (A B : Mat m) : Mat m :=
  matSub (matMul A B) (matMul B A)

def matTrace {m : Nat} (A : Mat m) : Int :=
  Fin.foldl m (fun acc k => acc + A k k) 0

@[simp] def elemE {m : Nat} (u v : Fin m) : Mat m :=
  fun i j => if i = u ∧ j = v then 1 else 0

@[simp] def skewGen {m : Nat} (u v : Fin m) : Mat m := matSub (elemE u v) (elemE v u)
@[simp] def symRoot {m : Nat} (u v : Fin m) : Mat m := matAdd (elemE u v) (elemE v u)
@[simp] def elemCartan {m : Nat} (u v : Fin m) : Mat m := matSub (elemE u u) (elemE v v)

/-- Симметрический дефект матрицы `M` на ребре `(u, v)`. -/
@[simp] def symDefect {m : Nat} (M : Mat m) (u v : Fin m) : Int := M u v + M v u

/-- Конкретное порождающее семейство сжатых операторов Клиффорда `{L_a^(F), R_b^(F)}`. -/
inductive CliffordGen (n : Nat) (F : Nat → Nat → Int) : WorkMat n → Prop where
  | left (a : WorkIdx n) : CliffordGen n F (compressedL F a)
  | right (b : WorkIdx n) : CliffordGen n F (compressedR F b)

/-- Алгебра Ли, порождённая **исключительно** сжатыми операторами `CliffordGen n F`. -/
inductive CliffordLieAlg (n : Nat) (F : Nat → Nat → Int) : WorkMat n → Prop where
  | of_gen {A : WorkMat n} : CliffordGen n F A → CliffordLieAlg n F A
  | add {A B : WorkMat n} : CliffordLieAlg n F A → CliffordLieAlg n F B → CliffordLieAlg n F (matAdd A B)
  | smul (c : Int) {A : WorkMat n} : CliffordLieAlg n F A → CliffordLieAlg n F (matSmul c A)
  | comm {A B : WorkMat n} : CliffordLieAlg n F A → CliffordLieAlg n F B → CliffordLieAlg n F (matComm A B)

/-- Условие полноты транспортного слоя: сжатые операторы Клиффорда сами
    порождают все вращения `E_{u,v} - E_{v,u}` внутри `CliffordLieAlg n F`. -/
def HasFullSkewTransport (n : Nat) (F : Nat → Nat → Int) : Prop :=
  ∀ u v : WorkIdx n, CliffordLieAlg n F (skewGen u v)

/-- При `n ≥ 4` размерность рабочего пространства `workDim n = 2^n - 2 ≥ 14 ≥ 5`. -/
theorem workDim_ge_five_of_ge_four {n : Nat} (hn : 4 ≤ n) : 5 ≤ workDim n := by
  have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  dsimp only [workDim]
  omega

-- === [BRIDGE-BLOCK 1 END] ===


-- === [BRIDGE-BLOCK 2 START: Умножение на elemE и формула коммутатора с skewGen] ===

private theorem foldl_single_nat {m : Nat} (p : Nat) (hp : p < m) (val : Int) :
    Fin.foldl m (fun acc (k : Fin m) => acc + if k.val = p then val else 0) 0 = val := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + if k.val = p then val else 0) 0 =
      if p < lim then val else 0 := by
    intro lim
    induction lim with
    | zero =>
      intro _
      rfl
    | succ d ih =>
      intro hl
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      by_cases hpd : d = p
      · subst hpd
        have h1 : d < d + 1 := by omega
        have h2 : ¬ (d < d) := by omega
        simp only [h1, h2, ↓reduceIte, Int.zero_add]
      · have hne : ¬ (d = p) := hpd
        have hiff : p < d + 1 ↔ p < d := by omega
        simp only [hne, hiff, ↓reduceIte, Int.add_zero]
  rw [gen m (Nat.le_refl _)]
  simp only [hp, ↓reduceIte]

private theorem foldl_zeros (lim : Nat) :
    Fin.foldl lim (fun acc (_ : Fin lim) => acc + (0 : Int)) 0 = 0 := by
  induction lim with
  | zero => rfl
  | succ d ih =>
    rw [Fin.foldl_succ_last]
    simp only [Int.add_zero]
    exact ih

theorem matMul_elemE_right {m : Nat} (M : Mat m) (u v i j : Fin m) :
    matMul M (elemE u v) i j = if j = v then M i u else 0 := by
  dsimp only [matMul, elemE]
  by_cases hjv : j = v
  · subst hjv
    have hfn : (fun acc (k : Fin m) => acc + M i k * if k = u ∧ j = j then 1 else 0) =
        (fun acc (k : Fin m) => acc + if k.val = u.val then M i u else 0) := by
      funext acc k
      by_cases hku : k.val = u.val
      · have hkeq : k = u := Fin.ext hku
        simp only [hkeq, hku, and_self, ↓reduceIte, Int.mul_one]
      · have hkne : ¬ (k = u) := fun h => hku (congrArg Fin.val h)
        simp only [hkne, hku, false_and, ↓reduceIte, Int.mul_zero]
    rw [hfn, foldl_single_nat u.val u.isLt]
    simp only [↓reduceIte]
  · have hfn : (fun acc (k : Fin m) => acc + M i k * if k = u ∧ j = v then 1 else 0) =
        (fun acc (_ : Fin m) => acc + 0) := by
      funext acc _
      simp only [hjv, and_false, ↓reduceIte, Int.mul_zero]
    rw [hfn, foldl_zeros]
    simp only [hjv, ↓reduceIte]

theorem matMul_elemE_left {m : Nat} (u v : Fin m) (M : Mat m) (i j : Fin m) :
    matMul (elemE u v) M i j = if i = u then M v j else 0 := by
  dsimp only [matMul, elemE]
  by_cases hiu : i = u
  · subst hiu
    have hfn : (fun acc (k : Fin m) => acc + (if i = i ∧ k = v then 1 else 0) * M k j) =
        (fun acc (k : Fin m) => acc + if k.val = v.val then M v j else 0) := by
      funext acc k
      by_cases hkv : k.val = v.val
      · have hkeq : k = v := Fin.ext hkv
        simp only [hkeq, hkv, and_self, ↓reduceIte, Int.one_mul]
      · have hkne : ¬ (k = v) := fun h => hkv (congrArg Fin.val h)
        simp only [hkne, hkv, and_false, ↓reduceIte, Int.zero_mul]
    rw [hfn, foldl_single_nat v.val v.isLt]
    simp only [↓reduceIte]
  · have hfn : (fun acc (k : Fin m) => acc + (if i = u ∧ k = v then 1 else 0) * M k j) =
        (fun acc (_ : Fin m) => acc + 0) := by
      funext acc _
      simp only [hiu, false_and, ↓reduceIte, Int.zero_mul]
    rw [hfn, foldl_zeros]
    simp only [hiu, ↓reduceIte]

/-- Явная поэлементная формула коммутатора `[M, E_{ab} - E_{ba}]`. -/
theorem matComm_with_skewGen {m : Nat} (M : Mat m) (a b i j : Fin m) :
    matComm M (skewGen a b) i j =
      (if j = b then M i a else 0) - (if j = a then M i b else 0) -
      ((if i = a then M b j else 0) - (if i = b then M a j else 0)) := by
  dsimp only [matComm, skewGen, matSub]
  have h1 : matMul M (fun r c => elemE a b r c - elemE b a r c) i j =
      matMul M (elemE a b) i j - matMul M (elemE b a) i j := by
    dsimp only [matMul]
    have gen : ∀ (lim : Nat) (hl : lim ≤ m),
        Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + M i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
            (elemE a b ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j -
             elemE b a ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j)) 0 =
        Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + M i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
            elemE a b ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 -
        Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + M i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
            elemE b a ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
      intro lim; induction lim with
      | zero => intro _; rfl
      | succ d ih =>
        intro hl
        rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hl), Int.mul_sub]
        omega
    exact gen m (Nat.le_refl _)
  have h2 : matMul (fun r c => elemE a b r c - elemE b a r c) M i j =
      matMul (elemE a b) M i j - matMul (elemE b a) M i j := by
    dsimp only [matMul]
    have gen : ∀ (lim : Nat) (hl : lim ≤ m),
        Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + (elemE a b i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ -
                 elemE b a i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) *
            M ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 =
        Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + elemE a b i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
            M ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 -
        Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + elemE b a i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
            M ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
      intro lim; induction lim with
      | zero => intro _; rfl
      | succ d ih =>
        intro hl
        rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hl), Int.sub_mul]
        omega
    exact gen m (Nat.le_refl _)
  rw [h1, h2, matMul_elemE_right, matMul_elemE_right, matMul_elemE_left, matMul_elemE_left]

-- === [BRIDGE-BLOCK 2 END] ===

end CliffordOdd.BridgeCliffordSl

