-- === [BRIDGE-BLOCK 1 START: Автономное ядро W_n, бесследовость L_a/R_b и CliffordLieAlg] ===

/-!
# BridgeCliffordSl: Строгая склейка пробоя на `W_n` и базиса Шевалле `sl(2^n - 2)`
Автономный верифицированный модуль на чистом ядре Lean 4 (`Init`, без внешних зависимостей).
-/

namespace CliffordOdd.BridgeCliffordSl

abbrev CubeIdx (n : Nat) := Fin (2 ^ n)
def workDim (n : Nat) : Nat := 2 ^ n - 2
abbrev WorkIdx (n : Nat) := Fin (workDim n)
abbrev Mat (m : Nat) := Fin m → Fin m → Int
abbrev WorkMat (n : Nat) := Mat (workDim n)

def xorIdx {n : Nat} (x y : CubeIdx n) : CubeIdx n :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

def embedWork {n : Nat} (j : WorkIdx n) : CubeIdx n :=
  ⟨j.val + 1, by have hj : j.val < 2 ^ n - 2 := j.isLt; omega⟩

def genIdx {n : Nat} (a : Fin n) : CubeIdx n :=
  ⟨2 ^ a.val, Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt⟩

def SignCochain (n : Nat) := CubeIdx n → CubeIdx n → Int

def monomialShift {n : Nat} (sh : WorkIdx n → CubeIdx n) (wt : WorkIdx n → Int) : WorkMat n :=
  fun i j => if sh j = embedWork i then wt j else 0

def compressedL {n : Nat} (F : SignCochain n) (a : Fin n) : WorkMat n :=
  monomialShift (fun j => xorIdx (genIdx a) (embedWork j)) (fun j => F (genIdx a) (embedWork j))

def compressedR {n : Nat} (F : SignCochain n) (b : Fin n) : WorkMat n :=
  monomialShift (fun j => xorIdx (embedWork j) (genIdx b)) (fun j => F (embedWork j) (genIdx b))

def matAdd {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j + B i j
def matSub {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j - B i j
def matSmul {m : Nat} (c : Int) (A : Mat m) : Mat m := fun i j => c * A i j

def matMul {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => Fin.foldl m (fun acc k => acc + A i k * B k j) 0

def matComm {m : Nat} (A B : Mat m) : Mat m :=
  matSub (matMul A B) (matMul B A)

def matTrace {m : Nat} (A : Mat m) : Int :=
  Fin.foldl m (fun acc k => acc + A k k) 0

def elemE {m : Nat} (u v : Fin m) : Mat m :=
  fun i j => if i = u ∧ j = v then 1 else 0

def elemSym {m : Nat} (u v : Fin m) : Mat m := matAdd (elemE u v) (elemE v u)
def elemSkew {m : Nat} (u v : Fin m) : Mat m := matSub (elemE u v) (elemE v u)
def elemCartan {m : Nat} (u v : Fin m) : Mat m := matSub (elemE u u) (elemE v v)

/-- Порождающее семейство сжатых операторов Клиффорда `{L_a^(F), R_b^(F)}` на `W_n`. -/
inductive CliffordGen (n : Nat) (F : SignCochain n) : WorkMat n → Prop where
  | left (a : Fin n) : CliffordGen n F (compressedL F a)
  | right (b : Fin n) : CliffordGen n F (compressedR F b)

/-- Алгебра Ли, порождённая **исключительно** сжатыми операторами `CliffordGen n F`. -/
inductive CliffordLieAlg (n : Nat) (F : SignCochain n) : WorkMat n → Prop where
  | of_gen {A : WorkMat n} : CliffordGen n F A → CliffordLieAlg n F A
  | add {A B : WorkMat n} :
      CliffordLieAlg n F A → CliffordLieAlg n F B →
      CliffordLieAlg n F (matAdd A B)
  | smul (c : Int) {A : WorkMat n} :
      CliffordLieAlg n F A →
      CliffordLieAlg n F (matSmul c A)
  | comm {A B : WorkMat n} :
      CliffordLieAlg n F A → CliffordLieAlg n F B →
      CliffordLieAlg n F (matComm A B)

/-- Условие полноты транспортного слоя: сжатые операторы Клиффорда сами
    порождают все вращения `E_{u,v} - E_{v,u}` внутри `CliffordLieAlg n F`. -/
def HasFullSkewTransport (n : Nat) (F : SignCochain n) : Prop :=
  ∀ u v : WorkIdx n, CliffordLieAlg n F (elemSkew u v)

/-- При `n ≥ 4` размерность рабочего пространства `workDim n = 2^n - 2 ≥ 14 ≥ 5`. -/
theorem workDim_ge_five_of_ge_four {n : Nat} (hn : 4 ≤ n) : 5 ≤ workDim n := by
  have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  dsimp only [workDim]
  omega

-- === [BRIDGE-BLOCK 1 END] ===


-- === [BRIDGE-BLOCK 2 START: Безусловная бесследовость CliffordLieAlg ⊆ sl(2^n - 2)] ===

private theorem foldl_zero (m : Nat) (f : Fin m → Int) (hz : ∀ k : Fin m, f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 = 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), hz ⟨d, hl⟩, Int.zero_add]
  exact gen m (Nat.le_refl m)

private theorem foldl_add (m : Nat) (f g : Fin m → Int) :
    Fin.foldl m (fun acc k => acc + (f k + g k)) 0 =
      Fin.foldl m (fun acc k => acc + f k) 0 + Fin.foldl m (fun acc k => acc + g k) 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩)) 0 =
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 +
      Fin.foldl lim (fun acc (k : Fin lim) => acc + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]; omega
  exact gen m (Nat.le_refl m)

private theorem foldl_sub (m : Nat) (f g : Fin m → Int) :
    Fin.foldl m (fun acc k => acc + (f k - g k)) 0 =
      Fin.foldl m (fun acc k => acc + f k) 0 - Fin.foldl m (fun acc k => acc + g k) 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ - g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩)) 0 =
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 -
      Fin.foldl lim (fun acc (k : Fin lim) => acc + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]; omega
  exact gen m (Nat.le_refl m)

private theorem xor_two_pow_ne_self (a x : Nat) : 2 ^ a ^^^ x ≠ x := by
  intro h
  have h1 : (2 ^ a ^^^ x) ^^^ x = x ^^^ x := congrArg (· ^^^ x) h
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
  have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
  omega

private theorem xor_two_pow_ne_self_right (x b : Nat) : x ^^^ 2 ^ b ≠ x := by
  rw [Nat.xor_comm]
  exact xor_two_pow_ne_self b x

/-- Сжатый оператор левого умножения `L_a^(F)` имеет строго нулевой след. -/
theorem trace_compressedL_zero {n : Nat} (F : SignCochain n) (a : Fin n) :
    matTrace (compressedL F a) = 0 := by
  dsimp only [matTrace]
  apply foldl_zero; intro k
  dsimp only [compressedL, monomialShift]
  have hne : xorIdx (genIdx a) (embedWork k) ≠ embedWork k := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [xorIdx, genIdx, embedWork] at hv
    exact xor_two_pow_ne_self a.val (k.val + 1) hv
  rw [ite_eq_right hne]

/-- Сжатый оператор правого умножения `R_b^(F)` имеет строго нулевой след. -/
theorem trace_compressedR_zero {n : Nat} (F : SignCochain n) (b : Fin n) :
    matTrace (compressedR F b) = 0 := by
  dsimp only [matTrace]
  apply foldl_zero; intro k
  dsimp only [compressedR, monomialShift]
  have hne : xorIdx (embedWork k) (genIdx b) ≠ embedWork k := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [xorIdx, genIdx, embedWork] at hv
    exact xor_two_pow_ne_self_right (k.val + 1) b.val hv
  rw [ite_eq_right hne]

theorem matTrace_add {m : Nat} (A B : Mat m) :
    matTrace (matAdd A B) = matTrace A + matTrace B :=
  foldl_add m (fun k => A k k) (fun k => B k k)

theorem matTrace_smul {m : Nat} (c : Int) (A : Mat m) :
    matTrace (matSmul c A) = c * matTrace A := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + matSmul c A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      c * Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim; induction lim with
    | zero => intro _; exact (Int.mul_zero c).symm
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      exact (Int.mul_add c _ _).symm
  exact gen m (Nat.le_refl m)

private theorem foldl_comm_2d (m : Nat) (f : Fin m → Fin m → Int) :
    Fin.foldl m (fun acc i => acc + Fin.foldl m (fun acc₂ j => acc₂ + f i j) 0) 0 =
      Fin.foldl m (fun acc j => acc + Fin.foldl m (fun acc₁ i => acc₁ + f i j) 0) 0 := by
  have gen : ∀ (limJ : Nat) (hlJ : limJ ≤ m),
      Fin.foldl m (fun acc i => acc + Fin.foldl limJ (fun acc₂ (j : Fin limJ) =>
        acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0) 0 =
      Fin.foldl limJ (fun acc (j : Fin limJ) =>
        acc + Fin.foldl m (fun acc₁ i => acc₁ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0) 0 := by
    intro limJ; induction limJ with
    | zero => intro _; exact foldl_zero m (fun _ => 0) (fun _ => rfl)
    | succ d ih =>
      intro hlJ; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      have hbody : (fun acc i => acc + Fin.foldl (d + 1) (fun acc₂ (j : Fin (d + 1)) =>
          acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0) =
        (fun acc i => acc + (Fin.foldl d (fun acc₂ (j : Fin d) =>
          acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hlJ)⟩) 0 +
          f i ⟨d, hlJ⟩)) := by
        funext acc i; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [hbody, foldl_add m _ _, ih (Nat.le_of_succ_le hlJ)]
  exact gen m (Nat.le_refl m)

theorem matTrace_comm_zero {m : Nat} (A B : Mat m) :
    matTrace (matComm A B) = 0 := by
  dsimp only [matComm, matTrace, matSub, matMul]
  rw [foldl_sub, foldl_comm_2d m (fun i k => A i k * B k i)]
  have hfn : (fun acc k => acc + Fin.foldl m (fun acc₁ i => acc₁ + A i k * B k i) 0) =
      (fun acc k => acc + Fin.foldl m (fun acc₁ i => acc₁ + B k i * A i k) 0) := by
    funext acc k
    have hinner : (fun acc₁ i => acc₁ + A i k * B k i) = (fun acc₁ i => acc₁ + B k i * A i k) := by
      funext acc₁ i; rw [Int.mul_comm]
    rw [hinner]
  rw [hfn, Int.sub_self]

/-- **Теорема 1 (Безусловная бесследовость `CliffordLieAlg n F`):**
    Любой оператор из алгебры Ли, порождённой сжатыми генераторами `{L_a^(F), R_b^(F)}`,
    имеет строго нулевой след (`CliffordLieAlg n F ⊆ sl(2^n - 2)`). -/
theorem trace_zero_of_cliffordLieAlg {n : Nat} {F : SignCochain n}
    {X : WorkMat n} (hX : CliffordLieAlg n F X) :
    matTrace X = 0 := by
  induction hX with
  | of_gen hg =>
    cases hg with
    | left a => exact trace_compressedL_zero F a
    | right b => exact trace_compressedR_zero F b
  | add _ _ ihA ihB => rw [matTrace_add, ihA, ihB, Int.add_zero]
  | smul c _ ihA => rw [matTrace_smul, ihA, Int.mul_zero]
  | comm _ _ => exact matTrace_comm_zero _ _

-- === [BRIDGE-BLOCK 2 END] ===

-- === [BRIDGE-BLOCK 3 START: Умножение на elemE и полная экстракция симметрического корня] ===

private theorem foldl_single (m : Nat) (f : Fin m → Int) (k₀ : Fin m)
    (hz : ∀ k : Fin m, k ≠ k₀ → f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = f k₀ := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      if h : k₀.val < lim then f k₀ else 0 := by
    intro lim; induction lim with
    | zero => intro _; rw [dite_eq_right (Nat.not_lt_zero k₀.val)]; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      by_cases hlast : d = k₀.val
      · have hk : (⟨d, hl⟩ : Fin m) = k₀ := Fin.ext hlast
        have hlt1 : ¬ (k₀.val < d) := by rw [← hlast]; exact Nat.lt_irrefl d
        have hlt2 : k₀.val < d + 1 := by rw [← hlast]; exact Nat.lt_succ_self d
        rw [dite_eq_right hlt1, dite_eq_left hlt2, Int.zero_add, hk]
      · have hne : (⟨d, hl⟩ : Fin m) ≠ k₀ := fun h => hlast (congrArg Fin.val h)
        rw [hz ⟨d, hl⟩ hne, Int.add_zero]
        by_cases hp : k₀.val < d
        · rw [dite_eq_left hp, dite_eq_left (Nat.lt_succ_of_lt hp)]
        · rw [dite_eq_right hp, dite_eq_right (by omega : ¬ (k₀.val < d + 1))]
  have hres := gen m (Nat.le_refl m)
  rw [dite_eq_left k₀.isLt] at hres
  exact hres

theorem matMul_elemE_left {m : Nat} (u v : Fin m) (B : Mat m) (i j : Fin m) :
    matMul (elemE u v) B i j = if i = u then B v j else 0 := by
  dsimp only [matMul, elemE]
  by_cases hiu : i = u
  · rw [ite_eq_left hiu]
    rw [foldl_single m (fun k => (if i = u ∧ k = v then (1 : Int) else 0) * B k j) v]
    · rw [ite_eq_left ⟨hiu, rfl⟩, Int.one_mul]
    · intro k hkv; rw [ite_eq_right (fun h => hkv h.2), Int.zero_mul]
  · rw [ite_eq_right hiu]
    apply foldl_zero; intro k; rw [ite_eq_right (fun h => hiu h.1), Int.zero_mul]

theorem matMul_elemE_right {m : Nat} (A : Mat m) (u v : Fin m) (i j : Fin m) :
    matMul A (elemE u v) i j = if j = v then A i u else 0 := by
  dsimp only [matMul, elemE]
  by_cases hjv : j = v
  · rw [ite_eq_left hjv]
    rw [foldl_single m (fun k => A i k * (if k = u ∧ j = v then (1 : Int) else 0)) u]
    · rw [ite_eq_left ⟨rfl, hjv⟩, Int.mul_one]
    · intro k hku; rw [ite_eq_right (fun h => hku h.1), Int.mul_zero]
  · rw [ite_eq_right hjv]
    apply foldl_zero; intro k; rw [ite_eq_right (fun h => hjv h.2), Int.mul_zero]

/-- Поэлементная формула коммутатора `[X, elemSkew a b]`. -/
theorem matComm_elemSkew_apply {m : Nat} (X : Mat m) (a b r c : Fin m) :
    matComm X (elemSkew a b) r c =
      (if c = b then X r a else 0) - (if c = a then X r b else 0) -
      ((if r = a then X b c else 0) - (if r = b then X a c else 0)) := by
  dsimp only [matComm, elemSkew]
  have h1 : matMul X (matSub (elemE a b) (elemE b a)) r c =
      matMul X (elemE a b) r c - matMul X (elemE b a) r c := by
    dsimp only [matMul, matSub]
    have hfn : (fun acc k => acc + X r k * (elemE a b k c - elemE b a k c)) =
        (fun acc k => acc + (X r k * elemE a b k c - X r k * elemE b a k c)) := by
      funext acc k; rw [Int.mul_sub]
    rw [hfn, foldl_sub]
  have h2 : matMul (matSub (elemE a b) (elemE b a)) X r c =
      matMul (elemE a b) X r c - matMul (elemE b a) X r c := by
    dsimp only [matMul, matSub]
    have hfn : (fun acc k => acc + (elemE a b r k - elemE b a r k) * X k c) =
        (fun acc k => acc + (elemE a b r k * X k c - elemE b a r k * X k c)) := by
      funext acc k; rw [Int.sub_mul]
    rw [hfn, foldl_sub]
  dsimp only [matSub]
  rw [h1, h2, matMul_elemE_right, matMul_elemE_right, matMul_elemE_left, matMul_elemE_left]

/-- Перенос симметрического `2×2` блока `α • E_{w,w'} + α • E_{w',w}`
    в чистый корень `α • elemSym w z`. -/
theorem transport_symBlock_to_elemSym {m : Nat} (α : Int) (w w' z : Fin m)
    (hww' : w ≠ w') (hwz : w ≠ z) (hw'z : w' ≠ z) :
    matComm (matAdd (matSmul α (elemE w w')) (matSmul α (elemE w' w))) (elemSkew w' z) =
      matSmul α (elemSym w z) := by
  have hw'w := hww'.symm; have hzw := hwz.symm; have hzw' := hw'z.symm
  funext r c
  rw [matComm_elemSkew_apply]
  dsimp only [matAdd, matSmul, elemE, elemSym]
  by_cases hcz : c = z
  · by_cases hrz : r = z <;> by_cases hrw' : r = w' <;> by_cases hrw : r = w <;> simp [*]
  by_cases hcw' : c = w'
  · by_cases hrz : r = z <;> by_cases hrw' : r = w' <;> by_cases hrw : r = w <;> simp [*]
  by_cases hcw : c = w
  · by_cases hrz : r = z <;> by_cases hrw' : r = w' <;> by_cases hrw : r = w <;> simp [*]
  by_cases hrz : r = z
  · simp [*]
  by_cases hrw' : r = w'
  · simp [*]
  by_cases hrw : r = w
  · simp [*]
  simp [*]

private theorem isolate_row_w {m : Nat} (M : Mat m) (u v w w' c : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (hM_uw' : M u w' = 0) :
    matComm (matComm M (elemSkew u w)) (elemSkew v w') w c =
      matAdd (matSmul (M u v) (elemE w w')) (matSmul (M v u) (elemE w' w)) w c := by
  have hvu := huv.symm; have hwu := huw.symm; have hw'u := huw'.symm
  have hwv := hvw.symm; have hw'v := hvw'.symm; have hw'w := hww'.symm
  rw [matComm_elemSkew_apply, matComm_elemSkew_apply, matComm_elemSkew_apply,
      matComm_elemSkew_apply, matComm_elemSkew_apply]
  dsimp only [matAdd, matSmul, elemE]
  by_cases hcw' : c = w'
  · subst hcw'; simp [*]
  by_cases hcv : c = v
  · subst hcv; simp [*]
  by_cases hcu : c = u
  · subst hcu; simp [*]
  by_cases hcw : c = w
  · subst hcw; simp [*]
  have hw'c := Ne.symm hcw'; have hvc := Ne.symm hcv; have huc := Ne.symm hcu; have hwc := Ne.symm hcw
  simp [*]

private theorem isolate_row_w' {m : Nat} (M : Mat m) (u v w w' c : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (hM_vw : M v w = 0) :
    matComm (matComm M (elemSkew u w)) (elemSkew v w') w' c =
      matAdd (matSmul (M u v) (elemE w w')) (matSmul (M v u) (elemE w' w)) w' c := by
  have hvu := huv.symm; have hwu := huw.symm; have hw'u := huw'.symm
  have hwv := hvw.symm; have hw'v := hvw'.symm; have hw'w := hww'.symm
  rw [matComm_elemSkew_apply, matComm_elemSkew_apply, matComm_elemSkew_apply,
      matComm_elemSkew_apply, matComm_elemSkew_apply]
  dsimp only [matAdd, matSmul, elemE]
  by_cases hcw : c = w
  · subst hcw; simp [*]
  by_cases hcw' : c = w'
  · subst hcw'; simp [*]
  by_cases hcv : c = v
  · subst hcv; simp [*]
  by_cases hcu : c = u
  · subst hcu; simp [*]
  have hwc := Ne.symm hcw; have hw'c := Ne.symm hcw'; have hvc := Ne.symm hcv; have huc := Ne.symm hcu
  simp [*]

/-- Изоляция `2×2` блока `[[M, elemSkew u w], elemSkew v w'] = M_{u,v} • E_{w,w'} + M_{v,u} • E_{w',w}`
    при обнулении `M` на строках и столбцах свободной пары `w, w'`. -/
theorem isolate_two_by_two_block {m : Nat} (M : Mat m) (u v w w' : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (hM_row_w : ∀ k : Fin m, M w k = 0)
    (hM_col_w : ∀ k : Fin m, M k w = 0)
    (hM_row_w' : ∀ k : Fin m, M w' k = 0)
    (hM_col_w' : ∀ k : Fin m, M k w' = 0) :
    matComm (matComm M (elemSkew u w)) (elemSkew v w') =
      matAdd (matSmul (M u v) (elemE w w')) (matSmul (M v u) (elemE w' w)) := by
  funext r c
  by_cases hrw : r = w
  · rw [hrw]; exact isolate_row_w M u v w w' c huv huw huw' hvw hvw' hww' (hM_col_w' u)
  by_cases hrw' : r = w'
  · rw [hrw']; exact isolate_row_w' M u v w w' c huv huw huw' hvw hvw' hww' (hM_col_w v)
  have hvu := huv.symm; have hwu := huw.symm; have hw'u := huw'.symm
  have hwv := hvw.symm; have hw'v := hvw'.symm; have hw'w := hww'.symm
  have hwr := Ne.symm hrw; have hw'r := Ne.symm hrw'
  rw [matComm_elemSkew_apply, matComm_elemSkew_apply, matComm_elemSkew_apply,
      matComm_elemSkew_apply, matComm_elemSkew_apply]
  dsimp only [matAdd, matSmul, elemE]
  simp [*]

/-- **Экстракция чистого симметрического корня в `CliffordLieAlg n F`:**
    из матрицы дефекта `M ∈ CliffordLieAlg n F` с симметрическим ребром `M u v = M v u`
    выделяется `M u v • elemSym w z ∈ CliffordLieAlg n F`. -/
theorem clifford_extract_elemSym {n : Nat} {F : SignCochain n}
    (htrans : HasFullSkewTransport n F)
    {M : WorkMat n} (hM : CliffordLieAlg n F M)
    (u v w w' z : WorkIdx n)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (hwz : w ≠ z) (hw'z : w' ≠ z)
    (heq : M u v = M v u)
    (hM_row_w : ∀ k : WorkIdx n, M w k = 0)
    (hM_col_w : ∀ k : WorkIdx n, M k w = 0)
    (hM_row_w' : ∀ k : WorkIdx n, M w' k = 0)
    (hM_col_w' : ∀ k : WorkIdx n, M k w' = 0) :
    CliffordLieAlg n F (matSmul (M u v) (elemSym w z)) := by
  have h1 := CliffordLieAlg.comm hM (htrans u w)
  have h2 := CliffordLieAlg.comm h1 (htrans v w')
  have h3 := CliffordLieAlg.comm h2 (htrans w' z)
  rw [isolate_two_by_two_block M u v w w' huv huw huw' hvw hvw' hww'
        hM_row_w hM_col_w hM_row_w' hM_col_w', ← heq,
      transport_symBlock_to_elemSym (M u v) w w' z hww' hwz hw'z] at h3
  exact h3

-- === [BRIDGE-BLOCK 3 END] ===


-- === [BRIDGE-BLOCK 4.1 START: Алгебраическая билинейность и коммутаторы корней elemSym] ===

private theorem matMul_add_left {m : Nat} (A B C : Mat m) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; dsimp only [matMul, matAdd]
  have hfn : (fun acc k => acc + (A i k + B i k) * C k j) =
      (fun acc k => acc + (A i k * C k j + B i k * C k j)) := by
    funext acc k; rw [Int.add_mul]
  rw [hfn, foldl_add]

private theorem matMul_sub_left {m : Nat} (A B C : Mat m) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j; dsimp only [matMul, matSub]
  have hfn : (fun acc k => acc + (A i k - B i k) * C k j) =
      (fun acc k => acc + (A i k * C k j - B i k * C k j)) := by
    funext acc k; rw [Int.sub_mul]
  rw [hfn, foldl_sub]

private theorem matMul_add_right {m : Nat} (A B C : Mat m) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; dsimp only [matMul, matAdd]
  have hfn : (fun acc k => acc + A i k * (B k j + C k j)) =
      (fun acc k => acc + (A i k * B k j + A i k * C k j)) := by
    funext acc k; rw [Int.mul_add]
  rw [hfn, foldl_add]

private theorem matMul_sub_right {m : Nat} (A B C : Mat m) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j; dsimp only [matMul, matSub]
  have hfn : (fun acc k => acc + A i k * (B k j - C k j)) =
      (fun acc k => acc + (A i k * B k j - A i k * C k j)) := by
    funext acc k; rw [Int.mul_sub]
  rw [hfn, foldl_sub]

private theorem matMul_elemE_same {m : Nat} (a b d : Fin m) :
    matMul (elemE a b) (elemE b d) = elemE a d := by
  funext i j
  rw [matMul_elemE_left]
  by_cases hia : i = a
  · rw [ite_eq_left hia]; dsimp only [elemE]
    by_cases hjd : j = d
    · rw [ite_eq_left ⟨rfl, hjd⟩, ite_eq_left ⟨hia, hjd⟩]
    · rw [ite_eq_right (fun h => hjd h.2), ite_eq_right (fun h => hjd h.2)]
  · rw [ite_eq_right hia]; dsimp only [elemE]; rw [ite_eq_right (fun h => hia h.1)]

private theorem matMul_elemE_diff {m : Nat} (a b c d : Fin m) (hbc : b ≠ c) :
    matMul (elemE a b) (elemE c d) = fun _ _ => (0 : Int) := by
  funext i j
  rw [matMul_elemE_left]
  by_cases hia : i = a
  · rw [ite_eq_left hia]; dsimp only [elemE]; rw [ite_eq_right (fun h => hbc h.1)]
  · rw [ite_eq_right hia]

/-- Картановская диагональ без координатного перебора: `[elemSym u v, elemSkew u v] = 2 • elemCartan v u`. -/
theorem comm_elemSym_elemSkew_cartan {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemSym u v) (elemSkew u v) = matSmul 2 (elemCartan v u) := by
  have hvu := huv.symm
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left, matMul_sub_right, matMul_sub_right,
      matMul_sub_left, matMul_add_right, matMul_add_right]
  rw [matMul_elemE_diff u v u v hvu, matMul_elemE_same u v u,
      matMul_elemE_same v u v, matMul_elemE_diff v u v u huv]
  funext i j
  dsimp only [matAdd, matSub, matSmul, elemCartan]
  omega

/-- Перенос симметрического корня по графу индексов: `[elemSym u v, elemSkew v w] = elemSym u w`. -/
theorem comm_elemSym_elemSkew_transport {m : Nat} (u v w : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    matComm (elemSym u v) (elemSkew v w) = elemSym u w := by
  have hvu := huv.symm; have hwu := huw.symm; have hwv := hvw.symm
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left, matMul_sub_right, matMul_sub_right,
      matMul_sub_left, matMul_add_right, matMul_add_right]
  rw [matMul_elemE_same u v w, matMul_elemE_diff u v w v hvw,
      matMul_elemE_diff v u v w huv, matMul_elemE_diff v u w v huw,
      matMul_elemE_diff v w u v hwu, matMul_elemE_diff v w v u hwv,
      matMul_elemE_diff w v u v hvu, matMul_elemE_same w v u]
  funext i j
  dsimp only [matAdd, matSub, elemSym]
  omega

-- === [BRIDGE-BLOCK 4.1 END] ===

-- === [BRIDGE-BLOCK 4.2 START: Транзитивное порождение базиса Шевалле и сертификат sl(2^n - 2)] ===

private theorem matComm_smul_left {m : Nat} (c : Int) (A B : Mat m) :
    matComm (matSmul c A) B = matSmul c (matComm A B) := by
  have hL : ∀ i j, matMul (matSmul c A) B i j = c * matMul A B i j := by
    intro i j; dsimp only [matMul, matSmul]
    have gen : ∀ (lim : Nat) (hl : lim ≤ m),
        Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + (c * A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) *
            B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 =
        c * Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
            B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
      intro lim; induction lim with
      | zero => intro _; exact (Int.mul_zero c).symm
      | succ d ih =>
        intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hl), Int.mul_add, Int.mul_assoc]
    exact gen m (Nat.le_refl m)
  have hR : ∀ i j, matMul B (matSmul c A) i j = c * matMul B A i j := by
    intro i j; dsimp only [matMul, matSmul]
    have gen : ∀ (lim : Nat) (hl : lim ≤ m),
        Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + B i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
            (c * A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j)) 0 =
        c * Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + B i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
            A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
      intro lim; induction lim with
      | zero => intro _; exact (Int.mul_zero c).symm
      | succ d ih =>
        intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hl), Int.mul_add]
        have hswap : B i ⟨d, hl⟩ * (c * A ⟨d, hl⟩ j) =
            c * (B i ⟨d, hl⟩ * A ⟨d, hl⟩ j) := Int.mul_left_comm _ _ _
        rw [hswap]
    exact gen m (Nat.le_refl m)
  funext i j; dsimp only [matComm, matSub, matSmul]; rw [hL, hR, Int.mul_sub]

private theorem elemSym_symm {m : Nat} (u v : Fin m) : elemSym u v = elemSym v u := by
  funext i j; dsimp only [elemSym, matAdd]; exact Int.add_comm _ _

/-- **Транзитивное порождение полного базиса Шевалле в `CliffordLieAlg n F`:**
    из одного симметрического корня `c • elemSym u₀ v₀ ∈ CliffordLieAlg n F` (`u₀ ≠ v₀`)
    и транспортного слоя `HasFullSkewTransport n F` порождаются все корневые единицы
    `2c • elemE x y` и все картановские диагонали `2c • elemCartan y x` (`x ≠ y`). -/
theorem clifford_chevalley_basis_from_root {n : Nat} {F : SignCochain n}
    (htrans : HasFullSkewTransport n F)
    (c : Int) (u₀ v₀ : WorkIdx n) (h0 : u₀ ≠ v₀)
    (hroot : CliffordLieAlg n F (matSmul c (elemSym u₀ v₀))) :
    (∀ x y : WorkIdx n, x ≠ y → CliffordLieAlg n F (matSmul (2 * c) (elemE x y))) ∧
    (∀ x y : WorkIdx n, x ≠ y → CliffordLieAlg n F (matSmul (2 * c) (elemCartan y x))) := by
  have step_second : ∀ (a b z : WorkIdx n), a ≠ b → a ≠ z →
      CliffordLieAlg n F (matSmul c (elemSym a b)) →
      CliffordLieAlg n F (matSmul c (elemSym a z)) := by
    intro a b z hab haz hS
    by_cases hbz : b = z
    · rw [← hbz]; exact hS
    · have hcomm := CliffordLieAlg.comm hS (htrans b z)
      rw [matComm_smul_left, comm_elemSym_elemSkew_transport a b z hab haz hbz] at hcomm
      exact hcomm
  have all_sym : ∀ x y : WorkIdx n, x ≠ y → CliffordLieAlg n F (matSmul c (elemSym x y)) := by
    intro x y hxy
    by_cases hux : u₀ = x
    · rw [← hux]; exact step_second u₀ v₀ y h0 (fun h => hxy (hux.symm.trans h)) hroot
    · by_cases huy : u₀ = y
      · have h_ux := step_second u₀ v₀ x h0 hux hroot
        rw [elemSym_symm] at h_ux
        rw [← huy]; exact h_ux
      · have h_uy := step_second u₀ v₀ y h0 huy hroot
        rw [elemSym_symm] at h_uy
        have h_yx := step_second y u₀ x (Ne.symm huy) (Ne.symm hxy) h_uy
        rw [elemSym_symm] at h_yx
        exact h_yx
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
  · have hS := all_sym x y hxy
    have hA : CliffordLieAlg n F (matSmul c (elemSkew x y)) :=
      CliffordLieAlg.smul c (htrans x y)
    have hsum := CliffordLieAlg.add hS hA
    have heq : matAdd (matSmul c (elemSym x y)) (matSmul c (elemSkew x y)) =
        matSmul (2 * c) (elemE x y) := by
      funext i j; dsimp only [matAdd, matSmul, elemSym, elemSkew, matSub]
      have h1 : c * (elemE x y i j + elemE y x i j) + c * (elemE x y i j - elemE y x i j) =
          c * (2 * elemE x y i j) := by
        rw [← Int.mul_add]; congr 1; omega
      rw [h1, ← Int.mul_assoc, Int.mul_comm c 2]
    rw [heq] at hsum
    exact hsum
  · have hS := all_sym x y hxy
    have hcomm := CliffordLieAlg.comm hS (htrans x y)
    rw [matComm_smul_left, comm_elemSym_elemSkew_cartan x y hxy] at hcomm
    have heq : matSmul c (matSmul 2 (elemCartan y x)) = matSmul (2 * c) (elemCartan y x) := by
      funext i j; dsimp only [matSmul]
      rw [← Int.mul_assoc, Int.mul_comm c 2]
    rw [heq] at hcomm
    exact hcomm

/-- **Сквозная мостовая теорема из матричного дефекта `M` в невырожденный базис Шевалле `sl(2^n - 2)`**
    (требует 5 попарно различных индексов в `W_n`, что реализуется при `n ≥ 4` с пробоем `M u v ≠ 0`):
    1. Порождает все корневые единицы `2 M_{u,v} • E_{x,y}`;
    2. Порождает все картановские диагонали `2 M_{u,v} • H_{y,x}`;
    3. Сертифицирует строгую невырожденность базиса при `M_{u,v} ≠ 0`;
    4. Сертифицирует строгую бесследовость всей подалгебры `CliffordLieAlg n F ⊆ sl(2^n - 2)`. -/
theorem clifford_chevalley_basis_from_defect {n : Nat} {F : SignCochain n}
    (htrans : HasFullSkewTransport n F)
    {M : WorkMat n} (hM : CliffordLieAlg n F M)
    (u v w w' z : WorkIdx n)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (hwz : w ≠ z) (hw'z : w' ≠ z)
    (heq : M u v = M v u)
    (hne : M u v ≠ 0)
    (hM_row_w : ∀ k : WorkIdx n, M w k = 0)
    (hM_col_w : ∀ k : WorkIdx n, M k w = 0)
    (hM_row_w' : ∀ k : WorkIdx n, M w' k = 0)
    (hM_col_w' : ∀ k : WorkIdx n, M k w' = 0) :
    (∀ x y : WorkIdx n, x ≠ y → CliffordLieAlg n F (matSmul (2 * M u v) (elemE x y))) ∧
    (∀ x y : WorkIdx n, x ≠ y → CliffordLieAlg n F (matSmul (2 * M u v) (elemCartan y x))) ∧
    (∀ x y : WorkIdx n, x ≠ y → matSmul (2 * M u v) (elemE x y) ≠ (fun _ _ => (0 : Int))) ∧
    (∀ X : WorkMat n, CliffordLieAlg n F X → matTrace X = 0) := by
  have hbasis := clifford_chevalley_basis_from_root htrans (M u v) w z hwz
    (clifford_extract_elemSym htrans hM u v w w' z huv huw huw' hvw hvw' hww' hwz hw'z
      heq hM_row_w hM_col_w hM_row_w' hM_col_w')
  refine ⟨hbasis.1, hbasis.2, fun x y _ hzero => ?_, fun X hX => trace_zero_of_cliffordLieAlg hX⟩
  have hxy := congrFun (congrFun hzero x) y
  dsimp only [matSmul, elemE] at hxy
  rw [ite_eq_left ⟨rfl, rfl⟩, Int.mul_one] at hxy
  omega

-- === [BRIDGE-BLOCK 4.2 END] ===

-- === [BRIDGE-BLOCK 5.1 START: Свидетель C₂ при n ≥ 4 и побитовое обнуление межблочных элементов] ===

/-- Кубическая 2-коцепь `D_{a,b,c}(x, y) = (-1)^{x_a y_b y_c}`. -/
def cubicCochain {n : Nat} (a b c : Fin n) : SignCochain n :=
  fun x y =>
    if ((x.val >>> a.val) &&& 1) = 1 ∧
       ((y.val >>> b.val) &&& 1) = 1 ∧
       ((y.val >>> c.val) &&& 1) = 1 then -1 else 1

private theorem eight_le_two_pow_add3 (k : Nat) : 8 ≤ 2 ^ (3 + k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.add_succ, Nat.pow_succ]
    omega

private theorem shiftRight3_xor_lt8 (a x : Nat) (ha : a < 8) :
    (a ^^^ x) >>> 3 = x >>> 3 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_xor]
  have hlt : a < 2 ^ (3 + k) := Nat.lt_of_lt_of_le ha (eight_le_two_pow_add3 k)
  have hbit : a.testBit (3 + k) = false := by
    unfold Nat.testBit
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    rfl
  rw [hbit, Bool.false_xor]

private theorem compressedL_bit3_eq {n : Nat} (F : SignCochain n) (a : Fin n)
    (ha : 2 ^ a.val < 8) (i j : WorkIdx n)
    (hneq : (i.val + 1) >>> 3 ≠ (j.val + 1) >>> 3) :
    compressedL F a i j = 0 := by
  dsimp only [compressedL]
  apply ite_eq_right
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [xorIdx, genIdx, embedWork] at hv
  have h3 := congrArg (· >>> 3) hv
  rw [shiftRight3_xor_lt8 (2 ^ a.val) (j.val + 1) ha] at h3
  omega

private theorem compressedR_bit3_eq {n : Nat} (F : SignCochain n) (b : Fin n)
    (hb : 2 ^ b.val < 8) (i j : WorkIdx n)
    (hneq : (i.val + 1) >>> 3 ≠ (j.val + 1) >>> 3) :
    compressedR F b i j = 0 := by
  dsimp only [compressedR]
  apply ite_eq_right
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [xorIdx, genIdx, embedWork] at hv
  rw [Nat.xor_comm] at hv
  have h3 := congrArg (· >>> 3) hv
  rw [shiftRight3_xor_lt8 (2 ^ b.val) (j.val + 1) hb] at h3
  omega

private theorem matMul_preserves_bit3_block {n : Nat} (A B : WorkMat n)
    (hA : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → A p q = 0)
    (hB : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → B p q = 0)
    (i j : WorkIdx n) (hneq : (i.val + 1) >>> 3 ≠ (j.val + 1) >>> 3) :
    matMul A B i j = 0 := by
  dsimp only [matMul]
  have gen : ∀ (lim : Nat) (hl : lim ≤ workDim n),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
          B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 = 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), Int.zero_add]
      let kd : WorkIdx n := ⟨d, hl⟩
      by_cases hik : (i.val + 1) >>> 3 = (kd.val + 1) >>> 3
      · have hkj : (kd.val + 1) >>> 3 ≠ (j.val + 1) >>> 3 := by omega
        rw [hB kd j hkj, Int.mul_zero]
      · rw [hA i kd hik, Int.zero_mul]
  exact gen (workDim n) (Nat.le_refl _)

private theorem matComm_preserves_bit3_block {n : Nat} (A B : WorkMat n)
    (hA : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → A p q = 0)
    (hB : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → B p q = 0)
    (i j : WorkIdx n) (hneq : (i.val + 1) >>> 3 ≠ (j.val + 1) >>> 3) :
    matComm A B i j = 0 := by
  dsimp only [matComm, matSub]
  rw [matMul_preserves_bit3_block A B hA hB i j hneq,
      matMul_preserves_bit3_block B A hB hA i j hneq, Int.sub_self]

/-- **Инвариантность 3-го бита на втором коммутаторе `C₂ = [[L_{e_0}, R_{e_2}], L_{e_1}]`:**
    для любого `n ≥ 4` любой элемент `C₂ i j` с `(i + 1) >>> 3 ≠ (j + 1) >>> 3` равен нулю. -/
theorem cubic_C2_bit3_block_zero (n : Nat) (hn : 4 ≤ n) (F : SignCochain n)
    (i j : WorkIdx n) (hneq : (i.val + 1) >>> 3 ≠ (j.val + 1) >>> 3) :
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    let e2 : Fin n := ⟨2, by omega⟩
    let C2 := matComm (matComm (compressedL F e0) (compressedR F e2)) (compressedL F e1)
    C2 i j = 0 := by
  intro e0 e1 e2 C2
  have hL0 : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → compressedL F e0 p q = 0 :=
    compressedL_bit3_eq F e0 (by dsimp [e0]; decide)
  have hL1 : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → compressedL F e1 p q = 0 :=
    compressedL_bit3_eq F e1 (by dsimp [e1]; decide)
  have hR2 : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → compressedR F e2 p q = 0 :=
    compressedR_bit3_eq F e2 (by dsimp [e2]; decide)
  exact matComm_preserves_bit3_block _ _
    (matComm_preserves_bit3_block _ _ hL0 hR2) hL1 i j hneq

-- === [BRIDGE-BLOCK 5.1 END] ===


-- === [BRIDGE-BLOCK 5.2A START: Редукция сдвигов и умножения слоя 0..6 из n ≥ 4 в n = 4] ===

theorem compressedL_lt7_eq_n4 (n : Nat) (hn : 4 ≤ n) (a : Fin n) (ha : a.val < 3)
    (i j : WorkIdx n) (hi : i.val < 7) (hj : j.val < 7) :
    let F_n := cubicCochain (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩
    let F_4 := cubicCochain (0 : Fin 4) 1 2
    let a4 : Fin 4 := ⟨a.val, by omega⟩
    let i4 : WorkIdx 4 := ⟨i.val, by dsimp [workDim]; omega⟩
    let j4 : WorkIdx 4 := ⟨j.val, by dsimp [workDim]; omega⟩
    compressedL F_n a i j = compressedL F_4 a4 i4 j4 := by
  intro F_n F_4 a4 i4 j4
  dsimp only [compressedL, monomialShift]
  by_cases h1 : xorIdx (genIdx a) (embedWork j) = embedWork i
  · have h2 : xorIdx (genIdx a4) (embedWork j4) = embedWork i4 := by
      apply Fin.ext
      have hv := congrArg Fin.val h1
      dsimp only [xorIdx, genIdx, embedWork, a4, i4, j4] at hv ⊢
      exact hv
    rw [ite_eq_left h1, ite_eq_left h2]
    dsimp only [F_n, F_4, cubicCochain, genIdx, embedWork, a4, j4]
    rfl
  · have h2 : xorIdx (genIdx a4) (embedWork j4) ≠ embedWork i4 := by
      intro heq; apply h1; apply Fin.ext
      have hv := congrArg Fin.val heq
      dsimp only [xorIdx, genIdx, embedWork, a4, i4, j4] at hv ⊢
      exact hv
    rw [ite_eq_right h1, ite_eq_right h2]

theorem compressedR_lt7_eq_n4 (n : Nat) (hn : 4 ≤ n) (b : Fin n) (hb : b.val < 3)
    (i j : WorkIdx n) (hi : i.val < 7) (hj : j.val < 7) :
    let F_n := cubicCochain (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩
    let F_4 := cubicCochain (0 : Fin 4) 1 2
    let b4 : Fin 4 := ⟨b.val, by omega⟩
    let i4 : WorkIdx 4 := ⟨i.val, by dsimp [workDim]; omega⟩
    let j4 : WorkIdx 4 := ⟨j.val, by dsimp [workDim]; omega⟩
    compressedR F_n b i j = compressedR F_4 b4 i4 j4 := by
  intro F_n F_4 b4 i4 j4
  dsimp only [compressedR, monomialShift]
  by_cases h1 : xorIdx (embedWork j) (genIdx b) = embedWork i
  · have h2 : xorIdx (embedWork j4) (genIdx b4) = embedWork i4 := by
      apply Fin.ext
      have hv := congrArg Fin.val h1
      dsimp only [xorIdx, genIdx, embedWork, b4, i4, j4] at hv ⊢
      exact hv
    rw [ite_eq_left h1, ite_eq_left h2]
    dsimp only [F_n, F_4, cubicCochain, genIdx, embedWork, b4, j4]
    rfl
  · have h2 : xorIdx (embedWork j4) (genIdx b4) ≠ embedWork i4 := by
      intro heq; apply h1; apply Fin.ext
      have hv := congrArg Fin.val heq
      dsimp only [xorIdx, genIdx, embedWork, b4, i4, j4] at hv ⊢
      exact hv
    rw [ite_eq_right h1, ite_eq_right h2]

private theorem shiftRight3_neq_of_lt7_ge7 (a b : Nat) (ha : a < 7) (hb : ¬(b < 7)) :
    (a + 1) >>> 3 ≠ (b + 1) >>> 3 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h1 : (a + 1) / 8 = 0 := Nat.div_eq_of_lt (by omega)
  have h2 : 1 ≤ (b + 1) / 8 := Nat.div_pos (by omega) (by decide)
  omega

-- === [BRIDGE-BLOCK 5.2A END] ===

-- === [BRIDGE-BLOCK 5.2A END] ===

-- === [BRIDGE-BLOCK 5.2B-1 START: Безопасная обрезка сумм Fin.foldl на слое 0..6] ===

private def natSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | d + 1, g => natSum d g + g d

private theorem foldl_eq_natSum (lim : Nat) (g : Nat → Int) :
    Fin.foldl lim (fun acc (k : Fin lim) => acc + g k.val) 0 = natSum lim g := by
  induction lim with
  | zero => rfl
  | succ d ih =>
    rw [Fin.foldl_succ_last]
    dsimp only [Fin.val_castSucc, Fin.val_last, natSum]
    rw [ih]

private theorem natSum_trunc7 (m : Nat) (hm7 : 7 ≤ m) (g : Nat → Int)
    (hz : ∀ k : Nat, k < m → ¬(k < 7) → g k = 0) :
    natSum m g = natSum 7 g := by
  have aux : ∀ (r : Nat) (hr : 7 + r ≤ m), natSum (7 + r) g = natSum 7 g := by
    intro r; induction r with
    | zero => intro _; rfl
    | succ d ih =>
      intro hr
      have hassoc : 7 + (d + 1) = (7 + d) + 1 := Nat.add_assoc 7 d 1
      rw [hassoc]
      dsimp only [natSum]
      have hnot : ¬(7 + d < 7) := by omega
      rw [hz (7 + d) (by omega) hnot, Int.add_zero]
      exact ih (by omega)
  have hmr : 7 + (m - 7) = m := Nat.add_sub_of_le hm7
  have h0 := aux (m - 7) (by omega)
  rw [hmr] at h0
  exact h0

private theorem foldl_lt7_eq_n4 (n : Nat) (hn : 4 ≤ n)
    (f_n : WorkIdx n → Int) (f_4 : WorkIdx 4 → Int)
    (h_eq : ∀ (k : Nat) (hk : k < 7),
      f_n ⟨k, by have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn; dsimp [workDim]; omega⟩ =
      f_4 ⟨k, by dsimp [workDim]; omega⟩)
    (h_zero_n : ∀ k : WorkIdx n, ¬(k.val < 7) → f_n k = 0)
    (h_zero_4 : ∀ k : WorkIdx 4, ¬(k.val < 7) → f_4 k = 0) :
    Fin.foldl (workDim n) (fun acc k => acc + f_n k) 0 =
    Fin.foldl (workDim 4) (fun acc k => acc + f_4 k) 0 := by
  have h16 : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hn_7 : 7 ≤ workDim n := by dsimp [workDim]; omega
  have h4_7 : 7 ≤ workDim 4 := by dsimp [workDim]; decide
  let gn : Nat → Int := fun k => if hk : k < workDim n then f_n ⟨k, hk⟩ else 0
  let g4 : Nat → Int := fun k => if hk : k < workDim 4 then f_4 ⟨k, hk⟩ else 0
  have hfn_eq : (fun acc (k : Fin (workDim n)) => acc + f_n k) =
      (fun acc (k : Fin (workDim n)) => acc + gn k.val) := by
    funext acc k; dsimp only [gn]; rw [dite_eq_left k.isLt]
  have hf4_eq : (fun acc (k : Fin (workDim 4)) => acc + f_4 k) =
      (fun acc (k : Fin (workDim 4)) => acc + g4 k.val) := by
    funext acc k; dsimp only [g4]; rw [dite_eq_left k.isLt]
  rw [hfn_eq, hf4_eq, foldl_eq_natSum, foldl_eq_natSum]
  rw [natSum_trunc7 (workDim n) hn_7 gn (fun k hk1 hk2 => by
        dsimp only [gn]; rw [dite_eq_left hk1]; exact h_zero_n ⟨k, hk1⟩ hk2),
      natSum_trunc7 (workDim 4) h4_7 g4 (fun k hk1 hk2 => by
        dsimp only [g4]; rw [dite_eq_left hk1]; exact h_zero_4 ⟨k, hk1⟩ hk2)]
  have hpt : ∀ (k : Nat) (hk : k < 7), gn k = g4 k := by
    intro k hk
    dsimp only [gn, g4]
    rw [dite_eq_left (Nat.lt_of_lt_of_le hk hn_7), dite_eq_left (Nat.lt_of_lt_of_le hk h4_7)]
    exact h_eq k hk
  dsimp only [natSum]
  rw [hpt 0 (by decide), hpt 1 (by decide), hpt 2 (by decide),
      hpt 3 (by decide), hpt 4 (by decide), hpt 5 (by decide), hpt 6 (by decide)]

-- === [BRIDGE-BLOCK 5.2B-1 END] ===

-- === [BRIDGE-BLOCK 5.2B-1 END] ===

-- === [BRIDGE-BLOCK 5.2B-2 START: Редукция matMul и matComm слоя 0..6 из n ≥ 4 в n = 4] ===

/-- Редукция матричного умножения на слое `0..6` из произвольного `n ≥ 4` в `n = 4`. -/
theorem matMul_lt7_eq_n4 (n : Nat) (hn : 4 ≤ n) (A B : WorkMat n) (A4 B4 : WorkMat 4)
    (hA0 : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → A p q = 0)
    (hA40 : ∀ p q : WorkIdx 4, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → A4 p q = 0)
    (hAeq : ∀ (p q : WorkIdx n) (hp : p.val < 7) (hq : q.val < 7),
      A p q = A4 ⟨p.val, by dsimp [workDim]; omega⟩ ⟨q.val, by dsimp [workDim]; omega⟩)
    (hBeq : ∀ (p q : WorkIdx n) (hp : p.val < 7) (hq : q.val < 7),
      B p q = B4 ⟨p.val, by dsimp [workDim]; omega⟩ ⟨q.val, by dsimp [workDim]; omega⟩)
    (i j : WorkIdx n) (hi : i.val < 7) (hj : j.val < 7) :
    matMul A B i j = matMul A4 B4 ⟨i.val, by dsimp [workDim]; omega⟩ ⟨j.val, by dsimp [workDim]; omega⟩ := by
  have h16 : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  dsimp only [matMul]
  refine foldl_lt7_eq_n4 n hn
    (fun k => A i k * B k j)
    (fun k => A4 ⟨i.val, by dsimp [workDim]; omega⟩ k * B4 k ⟨j.val, by dsimp [workDim]; omega⟩)
    ?_ ?_ ?_
  · intro k hk
    rw [hAeq i ⟨k, by dsimp [workDim]; omega⟩ hi hk, hBeq ⟨k, by dsimp [workDim]; omega⟩ j hk hj]
  · intro k hk
    rw [hA0 i k (shiftRight3_neq_of_lt7_ge7 i.val k.val hi hk), Int.zero_mul]
  · intro k hk
    rw [hA40 ⟨i.val, by dsimp [workDim]; omega⟩ k (shiftRight3_neq_of_lt7_ge7 i.val k.val hi hk), Int.zero_mul]

/-- Редукция матричного коммутатора на слое `0..6` из произвольного `n ≥ 4` в `n = 4`. -/
theorem matComm_lt7_eq_n4 (n : Nat) (hn : 4 ≤ n) (A B : WorkMat n) (A4 B4 : WorkMat 4)
    (hA0 : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → A p q = 0)
    (hB0 : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → B p q = 0)
    (hA40 : ∀ p q : WorkIdx 4, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → A4 p q = 0)
    (hB40 : ∀ p q : WorkIdx 4, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → B4 p q = 0)
    (hAeq : ∀ (p q : WorkIdx n) (hp : p.val < 7) (hq : q.val < 7),
      A p q = A4 ⟨p.val, by dsimp [workDim]; omega⟩ ⟨q.val, by dsimp [workDim]; omega⟩)
    (hBeq : ∀ (p q : WorkIdx n) (hp : p.val < 7) (hq : q.val < 7),
      B p q = B4 ⟨p.val, by dsimp [workDim]; omega⟩ ⟨q.val, by dsimp [workDim]; omega⟩)
    (i j : WorkIdx n) (hi : i.val < 7) (hj : j.val < 7) :
    matComm A B i j = matComm A4 B4 ⟨i.val, by dsimp [workDim]; omega⟩ ⟨j.val, by dsimp [workDim]; omega⟩ := by
  dsimp only [matComm, matSub]
  rw [matMul_lt7_eq_n4 n hn A B A4 B4 hA0 hA40 hAeq hBeq i j hi hj,
      matMul_lt7_eq_n4 n hn B A B4 A4 hB0 hB40 hBeq hAeq i j hi hj]

-- === [BRIDGE-BLOCK 5.2B-2 END] ===

-- === [BRIDGE-BLOCK 5.2B-2 END] ===

-- === [BRIDGE-BLOCK 5.2C START: Сжатие WorkMat 4 → Mat7 и пошаговый свидетель witnessC2_mat7] ===

private abbrev Mat7 := Fin 7 → Fin 7 → Int

private def sum7 (g : Nat → Int) : Int :=
  g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6

private theorem natSum_7_eq_sum7 (g : Nat → Int) : natSum 7 g = sum7 g := by
  dsimp only [natSum, sum7]; omega

private def matMul7 (A B : Mat7) (i j : Fin 7) : Int :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j +
  A i 4 * B 4 j + A i 5 * B 5 j + A i 6 * B 6 j

private def matComm7 (A B : Mat7) (i j : Fin 7) : Int :=
  matMul7 A B i j - matMul7 B A i j

private theorem matMul_n4_lt7_eq_matMul7 (A4 B4 : WorkMat 4)
    (hA40 : ∀ p q : WorkIdx 4, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → A4 p q = 0)
    (i j : Fin 7) :
    matMul A4 B4 ⟨i.val, by dsimp [workDim]; omega⟩ ⟨j.val, by dsimp [workDim]; omega⟩ =
      matMul7 (fun p q : Fin 7 => A4 ⟨p.val, by dsimp [workDim]; omega⟩ ⟨q.val, by dsimp [workDim]; omega⟩)
              (fun p q : Fin 7 => B4 ⟨p.val, by dsimp [workDim]; omega⟩ ⟨q.val, by dsimp [workDim]; omega⟩) i j := by
  have h4_7 : 7 ≤ workDim 4 := by dsimp [workDim]; decide
  dsimp only [matMul]
  let g14 : Nat → Int := fun k =>
    if hk : k < workDim 4 then
      A4 ⟨i.val, by dsimp [workDim]; omega⟩ ⟨k, hk⟩ * B4 ⟨k, hk⟩ ⟨j.val, by dsimp [workDim]; omega⟩
    else 0
  have h1 : (fun acc (k : Fin (workDim 4)) =>
      acc + A4 ⟨i.val, by dsimp [workDim]; omega⟩ k * B4 k ⟨j.val, by dsimp [workDim]; omega⟩) =
      (fun acc (k : Fin (workDim 4)) => acc + g14 k.val) := by
    funext acc k; dsimp only [g14]; rw [dite_eq_left k.isLt]
  rw [h1, foldl_eq_natSum]
  rw [natSum_trunc7 (workDim 4) h4_7 g14 (fun k hk1 hk2 => by
        dsimp only [g14]; rw [dite_eq_left hk1]
        rw [hA40 ⟨i.val, by dsimp [workDim]; omega⟩ ⟨k, hk1⟩ (shiftRight3_neq_of_lt7_ge7 i.val k i.isLt hk2), Int.zero_mul])]
  rw [natSum_7_eq_sum7]
  have hpt : ∀ (k : Nat) (hk : k < 7), g14 k =
      A4 ⟨i.val, by dsimp [workDim]; omega⟩ ⟨k, by dsimp [workDim]; omega⟩ *
      B4 ⟨k, by dsimp [workDim]; omega⟩ ⟨j.val, by dsimp [workDim]; omega⟩ := by
    intro k hk; dsimp only [g14]; rw [dite_eq_left (Nat.lt_of_lt_of_le hk h4_7)]
  dsimp only [sum7, matMul7]
  rw [hpt 0 (by decide), hpt 1 (by decide), hpt 2 (by decide),
      hpt 3 (by decide), hpt 4 (by decide), hpt 5 (by decide), hpt 6 (by decide)]
  rfl

private theorem matComm_n4_lt7_eq_matComm7 (A4 B4 : WorkMat 4)
    (hA40 : ∀ p q : WorkIdx 4, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → A4 p q = 0)
    (hB40 : ∀ p q : WorkIdx 4, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → B4 p q = 0)
    (i j : Fin 7) :
    matComm A4 B4 ⟨i.val, by dsimp [workDim]; omega⟩ ⟨j.val, by dsimp [workDim]; omega⟩ =
      matComm7 (fun p q : Fin 7 => A4 ⟨p.val, by dsimp [workDim]; omega⟩ ⟨q.val, by dsimp [workDim]; omega⟩)
               (fun p q : Fin 7 => B4 ⟨p.val, by dsimp [workDim]; omega⟩ ⟨q.val, by dsimp [workDim]; omega⟩) i j := by
  dsimp only [matComm, matSub, matComm7]
  rw [matMul_n4_lt7_eq_matMul7 A4 B4 hA40 i j, matMul_n4_lt7_eq_matMul7 B4 A4 hB40 i j]

private def L0_7 : Mat7 := fun p q =>
  compressedL (cubicCochain (0 : Fin 4) 1 2) 0 ⟨p.val, by dsimp [workDim]; omega⟩ ⟨q.val, by dsimp [workDim]; omega⟩
private def L1_7 : Mat7 := fun p q =>
  compressedL (cubicCochain (0 : Fin 4) 1 2) 1 ⟨p.val, by dsimp [workDim]; omega⟩ ⟨q.val, by dsimp [workDim]; omega⟩
private def R2_7 : Mat7 := fun p q =>
  compressedR (cubicCochain (0 : Fin 4) 1 2) 2 ⟨p.val, by dsimp [workDim]; omega⟩ ⟨q.val, by dsimp [workDim]; omega⟩

private theorem witnessC2_mat7_2_3 : matComm7 (matComm7 L0_7 R2_7) L1_7 2 3 = 3 := by
  let C1_7 : Mat7 := matComm7 L0_7 R2_7
  change matComm7 C1_7 L1_7 2 3 = 3
  have h1 : C1_7 2 5 = 2 := by decide
  have h2 : C1_7 0 3 = -1 := by decide
  have hl0 : L1_7 2 0 = 1 := by decide
  have hl1 : L1_7 2 1 = 0 := by decide
  have hl2 : L1_7 2 2 = 0 := by decide
  have hl3 : L1_7 2 3 = 0 := by decide
  have hl4 : L1_7 2 4 = 0 := by decide
  have hl5 : L1_7 2 5 = 0 := by decide
  have hl6 : L1_7 2 6 = 0 := by decide
  have hr0 : L1_7 0 3 = 0 := by decide
  have hr1 : L1_7 1 3 = 0 := by decide
  have hr3 : L1_7 3 3 = 0 := by decide
  have hr4 : L1_7 4 3 = 0 := by decide
  have hr5 : L1_7 5 3 = 1 := by decide
  have hr6 : L1_7 6 3 = 0 := by decide
  dsimp only [matComm7, matMul7]
  rw [h1, h2, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hr0, hr1, hr3, hr4, hr5, hr6]
  simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]
  decide

private theorem witnessC2_mat7_3_2 : matComm7 (matComm7 L0_7 R2_7) L1_7 3 2 = 3 := by
  let C1_7 : Mat7 := matComm7 L0_7 R2_7
  change matComm7 C1_7 L1_7 3 2 = 3
  have h1 : C1_7 3 0 = 1 := by decide
  have h2 : C1_7 5 2 = -2 := by decide
  have hl0 : L1_7 3 0 = 0 := by decide
  have hl1 : L1_7 3 1 = 0 := by decide
  have hl2 : L1_7 3 2 = 0 := by decide
  have hl3 : L1_7 3 3 = 0 := by decide
  have hl4 : L1_7 3 4 = 0 := by decide
  have hl5 : L1_7 3 5 = 1 := by decide
  have hl6 : L1_7 3 6 = 0 := by decide
  have hr0 : L1_7 0 2 = 1 := by decide
  have hr1 : L1_7 1 2 = 0 := by decide
  have hr2 : L1_7 2 2 = 0 := by decide
  have hr4 : L1_7 4 2 = 0 := by decide
  have hr5 : L1_7 5 2 = 0 := by decide
  have hr6 : L1_7 6 2 = 0 := by decide
  dsimp only [matComm7, matMul7]
  rw [h1, h2, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hr0, hr1, hr2, hr4, hr5, hr6]
  simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]
  decide

-- === [BRIDGE-BLOCK 5.2D-1 START: Тождество коммутатора [M, E_{a,b} - E_{b,a}] для локализации дефекта] ===

private theorem foldl_ite_val (m : Nat) (a : Fin m) (c : Int) :
    Fin.foldl m (fun acc (k : Fin m) => acc + (if k = a then c else 0)) 0 = c := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (if (⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ : Fin m) = a then c else 0)) 0 =
      (if a.val < lim then c else 0) := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl
      rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      by_cases hda : d = a.val
      · have heq : (⟨d, hl⟩ : Fin m) = a := Fin.ext hda
        rw [ite_eq_left heq, ite_eq_right (by omega), Int.zero_add, ite_eq_left (by omega)]
      · have hneq : (⟨d, hl⟩ : Fin m) ≠ a := fun h => hda (congrArg Fin.val h)
        rw [ite_eq_right hneq, Int.add_zero]
        by_cases halt : a.val < d
        · rw [ite_eq_left halt, ite_eq_left (by omega)]
        · rw [ite_eq_right halt, ite_eq_right (by omega)]
  have h0 := gen m (Nat.le_refl m)
  rw [ite_eq_left a.isLt] at h0
  exact h0

private theorem foldl_sub_linear (m : Nat) (f g : Fin m → Int) :
    Fin.foldl m (fun acc k => acc + (f k - g k)) 0 =
    Fin.foldl m (fun acc k => acc + f k) 0 - Fin.foldl m (fun acc k => acc + g k) 0 := by
  induction m with
  | zero => rfl
  | succ d ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
    rw [ih]; omega

private theorem matComm_skew_val {n : Nat} (M : WorkMat n) (a b p q : WorkIdx n) :
    matComm M (matSub (elemE a b) (elemE b a)) p q =
      (if q = b then M p a else 0) - (if q = a then M p b else 0) -
      ((if p = a then M b q else 0) - (if p = b then M a q else 0)) := by
  dsimp only [matComm, matSub, matMul, elemE]
  have h1 : Fin.foldl (workDim n) (fun acc k =>
      acc + M p k * ((if k = a ∧ q = b then 1 else 0) - (if k = b ∧ q = a then 1 else 0))) 0 =
      (if q = b then M p a else 0) - (if q = a then M p b else 0) := by
    have hsplit : (fun acc k => acc + M p k * ((if k = a ∧ q = b then 1 else 0) - (if k = b ∧ q = a then 1 else 0))) =
        (fun acc k => acc + ((if k = a then (if q = b then M p a else 0) else 0) -
          (if k = b then (if q = a then M p b else 0) else 0))) := by
      funext acc k
      by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hqb : q = b <;> by_cases hqa : q = a <;>
        simp_all [Ne.symm]
    rw [hsplit, foldl_sub_linear, foldl_ite_val, foldl_ite_val]
  have h2 : Fin.foldl (workDim n) (fun acc k =>
      acc + ((if p = a ∧ k = b then 1 else 0) - (if p = b ∧ k = a then 1 else 0)) * M k q) 0 =
      (if p = a then M b q else 0) - (if p = b then M a q else 0) := by
    have hsplit : (fun acc k => acc + ((if p = a ∧ k = b then 1 else 0) - (if p = b ∧ k = a then 1 else 0)) * M k q) =
        (fun acc k => acc + ((if k = b then (if p = a then M b q else 0) else 0) -
          (if k = a then (if p = b then M a q else 0) else 0))) := by
      funext acc k
      by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hpa : p = a <;> by_cases hpb : p = b <;>
        simp_all [Ne.symm]
    rw [hsplit, foldl_sub_linear, foldl_ite_val, foldl_ite_val]
  rw [h1, h2]

-- === [BRIDGE-BLOCK 5.2D-1 END] ===

-- === [BRIDGE-BLOCK 5.2D-1 END] ===

-- === [BRIDGE-BLOCK 5.2D-1 END] ===

-- === [BRIDGE-BLOCK 5.2D-1 END] ===

-- === [BRIDGE-BLOCK 5.2D-2 START: Финальный сертификат базиса Шевалле sl(2^n - 2) для всех n ≥ 4] ===

theorem cubic_twist_generates_chevalley_basis_for_all_n_ge_4 (n : Nat) (hn : 4 ≤ n)
    (htrans : HasFullSkewTransport n (cubicCochain ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)) :
    let F := cubicCochain (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩
    (∀ x y : WorkIdx n, x ≠ y → CliffordLieAlg n F (matSmul 6 (elemE x y))) ∧
    (∀ x y : WorkIdx n, x ≠ y → CliffordLieAlg n F (matSmul 6 (elemCartan y x))) ∧
    (∀ X : WorkMat n, CliffordLieAlg n F X → matTrace X = 0) := by
  intro F
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  let C1 := matComm (compressedL F e0) (compressedR F e2)
  let C2 := matComm C1 (compressedL F e1)
  have hC2_alg : CliffordLieAlg n F C2 :=
    CliffordLieAlg.comm
      (CliffordLieAlg.comm (CliffordLieAlg.of_gen (CliffordGen.left e0))
                           (CliffordLieAlg.of_gen (CliffordGen.right e2)))
      (CliffordLieAlg.of_gen (CliffordGen.left e1))
  have hL0 : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → compressedL F e0 p q = 0 :=
    compressedL_bit3_eq F e0 (by dsimp [e0]; omega)
  have hL1 : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → compressedL F e1 p q = 0 :=
    compressedL_bit3_eq F e1 (by dsimp [e1]; omega)
  have hR2 : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → compressedR F e2 p q = 0 :=
    compressedR_bit3_eq F e2 (by dsimp [e2]; omega)
  have hC1_0 : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → C1 p q = 0 :=
    matComm_preserves_bit3_block _ _ hL0 hR2
  let F4 := cubicCochain (0 : Fin 4) 1 2
  have hL0_4 : ∀ p q : WorkIdx 4, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → compressedL F4 0 p q = 0 :=
    compressedL_bit3_eq F4 0 (by decide)
  have hL1_4 : ∀ p q : WorkIdx 4, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → compressedL F4 1 p q = 0 :=
    compressedL_bit3_eq F4 1 (by decide)
  have hR2_4 : ∀ p q : WorkIdx 4, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 → compressedR F4 2 p q = 0 :=
    compressedR_bit3_eq F4 2 (by decide)
  have hC1_40 : ∀ p q : WorkIdx 4, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 →
      matComm (compressedL F4 0) (compressedR F4 2) p q = 0 :=
    matComm_preserves_bit3_block _ _ hL0_4 hR2_4
  have hC1_eq : ∀ (p q : WorkIdx n) (hp : p.val < 7) (hq : q.val < 7),
      C1 p q = matComm (compressedL F4 0) (compressedR F4 2)
        ⟨p.val, by dsimp [workDim]; omega⟩ ⟨q.val, by dsimp [workDim]; omega⟩ := fun p q hp hq =>
    matComm_lt7_eq_n4 n hn _ _ _ _ hL0 hR2 hL0_4 hR2_4
      (fun a b ha hb => compressedL_lt7_eq_n4 n hn e0 (by dsimp [e0]; omega) a b ha hb)
      (fun a b ha hb => compressedR_lt7_eq_n4 n hn e2 (by dsimp [e2]; omega) a b ha hb) p q hp hq
  have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hdim14 : 14 ≤ workDim n := by dsimp [workDim]; omega
  let i2 : WorkIdx n := ⟨2, by omega⟩
  let i3 : WorkIdx n := ⟨3, by omega⟩
  let u : WorkIdx n := ⟨7, by omega⟩
  let v : WorkIdx n := ⟨8, by omega⟩
  let w : WorkIdx n := ⟨9, by omega⟩
  let w' : WorkIdx n := ⟨10, by omega⟩
  let z : WorkIdx n := ⟨11, by omega⟩
  have hC2_23 : C2 i2 i3 = 3 := by
    dsimp only [C2]
    rw [matComm_lt7_eq_n4 n hn _ _ _ _ hC1_0 hL1 hC1_40 hL1_4 hC1_eq
          (fun a b ha hb => compressedL_lt7_eq_n4 n hn e1 (by dsimp [e1]; omega) a b ha hb)
          i2 i3 (by dsimp [i2]; omega) (by dsimp [i3]; omega)]
    rw [matComm_n4_lt7_eq_matComm7 _ _ hC1_40 hL1_4 ⟨2, by decide⟩ ⟨3, by decide⟩]
    have hinner : (fun a b : Fin 7 => matComm (compressedL F4 0) (compressedR F4 2)
        ⟨a.val, by dsimp [workDim]; omega⟩ ⟨b.val, by dsimp [workDim]; omega⟩) = matComm7 L0_7 R2_7 := by
      funext a b; exact matComm_n4_lt7_eq_matComm7 _ _ hL0_4 hR2_4 a b
    rw [hinner]; exact witnessC2_mat7_2_3
  have hC2_32 : C2 i3 i2 = 3 := by
    dsimp only [C2]
    rw [matComm_lt7_eq_n4 n hn _ _ _ _ hC1_0 hL1 hC1_40 hL1_4 hC1_eq
          (fun a b ha hb => compressedL_lt7_eq_n4 n hn e1 (by dsimp [e1]; omega) a b ha hb)
          i3 i2 (by dsimp [i3]; omega) (by dsimp [i2]; omega)]
    rw [matComm_n4_lt7_eq_matComm7 _ _ hC1_40 hL1_4 ⟨3, by decide⟩ ⟨2, by decide⟩]
    have hinner : (fun a b : Fin 7 => matComm (compressedL F4 0) (compressedR F4 2)
        ⟨a.val, by dsimp [workDim]; omega⟩ ⟨b.val, by dsimp [workDim]; omega⟩) = matComm7 L0_7 R2_7 := by
      funext a b; exact matComm_n4_lt7_eq_matComm7 _ _ hL0_4 hR2_4 a b
    rw [hinner]; exact witnessC2_mat7_3_2
  let K1 := matComm C2 (elemSkew i2 u)
  let K2 := matComm K1 (elemSkew i3 v)
  have hK2_alg : CliffordLieAlg n F K2 :=
    CliffordLieAlg.comm (CliffordLieAlg.comm hC2_alg (htrans i2 u)) (htrans i3 v)
  have hK2_uv : K2 u v = 3 := by
    dsimp only [K2, K1, elemSkew]; rw [matComm_skew_val]; simp only [matComm_skew_val]
    simp [i2, i3, u, v, Fin.ext_iff, hC2_23]
  have hK2_vu : K2 v u = 3 := by
    dsimp only [K2, K1, elemSkew]; rw [matComm_skew_val]; simp only [matComm_skew_val]
    simp [i2, i3, u, v, Fin.ext_iff, hC2_32]
  have hK2_row : ∀ p q : WorkIdx n, p.val = 9 ∨ p.val = 10 → K2 p q = 0 := by
    intro p q hp
    dsimp only [K2, K1, elemSkew]; rw [matComm_skew_val]; simp only [matComm_skew_val]
    have hp2 : p ≠ i2 := fun h => absurd (congrArg Fin.val h) (by dsimp [i2]; omega)
    have hp3 : p ≠ i3 := fun h => absurd (congrArg Fin.val h) (by dsimp [i3]; omega)
    have hp7 : p ≠ u := fun h => absurd (congrArg Fin.val h) (by dsimp [u]; omega)
    have hp8 : p ≠ v := fun h => absurd (congrArg Fin.val h) (by dsimp [v]; omega)
    simp [hp2, hp3, hp7, hp8, i2, i3, u, v, Fin.ext_iff]
  have hK2_col : ∀ p q : WorkIdx n, q.val = 9 ∨ q.val = 10 → K2 p q = 0 := by
    intro p q hq
    dsimp only [K2, K1, elemSkew]; rw [matComm_skew_val]; simp only [matComm_skew_val]
    have hq2 : q ≠ i2 := fun h => absurd (congrArg Fin.val h) (by dsimp [i2]; omega)
    have hq3 : q ≠ i3 := fun h => absurd (congrArg Fin.val h) (by dsimp [i3]; omega)
    have hq7 : q ≠ u := fun h => absurd (congrArg Fin.val h) (by dsimp [u]; omega)
    have hq8 : q ≠ v := fun h => absurd (congrArg Fin.val h) (by dsimp [v]; omega)
    simp [hq2, hq3, hq7, hq8, i2, i3, u, v, Fin.ext_iff]
  have hres := clifford_chevalley_basis_from_defect htrans hK2_alg u v w w' z
    (fun h => absurd (congrArg Fin.val h) (by dsimp [u, v]; omega))
    (fun h => absurd (congrArg Fin.val h) (by dsimp [u, w]; omega))
    (fun h => absurd (congrArg Fin.val h) (by dsimp [u, w']; omega))
    (fun h => absurd (congrArg Fin.val h) (by dsimp [v, w]; omega))
    (fun h => absurd (congrArg Fin.val h) (by dsimp [v, w']; omega))
    (fun h => absurd (congrArg Fin.val h) (by dsimp [w, w']; omega))
    (fun h => absurd (congrArg Fin.val h) (by dsimp [w, z]; omega))
    (fun h => absurd (congrArg Fin.val h) (by dsimp [w', z]; omega))
    (by rw [hK2_uv, hK2_vu]) (by rw [hK2_uv]; omega)
    (fun k => hK2_row w k (Or.inl rfl))
    (fun k => hK2_col k w (Or.inl rfl))
    (fun k => hK2_row w' k (Or.inr rfl))
    (fun k => hK2_col k w' (Or.inr rfl))
  rw [hK2_uv] at hres
  exact ⟨hres.1, hres.2.1, hres.2.2.2⟩

-- === ===
-- === [BRIDGE-BLOCK 6A START: Коцепь F_sl (ε = 1), пробой D-формы и редукция слоя 0..6] ===

/-- Коцепь Фазы III (`ε = 1`) с нарушением D-инвариантности:
    `F_sl(x, y) = (-1)^{x_0 y_0 ⊕ x_0 y_1 y_2}`. -/
def slTwistCochain (n : Nat) : SignCochain n :=
  fun x y =>
    let b0 := (x.val &&& 1) &&& (y.val &&& 1)
    let b1 := (x.val &&& 1) &&& ((y.val >>> 1) &&& 1) &&& ((y.val >>> 2) &&& 1)
    if (b0 ^^^ b1) == 1 then -1 else 1

/-- Нарушение D-инвариантности (`L_0^T D + D L_0 ≠ 0`):
    поскольку `D_{ii} = (-1)^{wt(i+1)}` меняет знак при сдвиге на `e_0` (`D_{66} = -D_{55}`),
    условие `(L_0^T D + D L_0)_{6,5} = 0` равносильно симметрии `L_0 6 5 = L_0 5 6`.
    Однако для `slTwistCochain` имеем `L_0 6 5 = -1`, а `L_0 5 6 = 1`, поэтому `L_0 6 5 - L_0 5 6 = -2 ≠ 0`. -/
theorem slTwist_breaks_D_invariance (n : Nat) (hn : 4 ≤ n) :
    let e0 : Fin n := ⟨0, by omega⟩
    let L0 := compressedL (slTwistCochain n) e0
    ∃ i j : WorkIdx n, L0 i j - L0 j i ≠ 0 := by
  intro e0 L0
  have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hi6_lt : 6 < workDim n := by dsimp [workDim]; omega
  have hi5_lt : 5 < workDim n := by dsimp [workDim]; omega
  let i6 : WorkIdx n := ⟨6, hi6_lt⟩
  let i5 : WorkIdx n := ⟨5, hi5_lt⟩
  refine ⟨i6, i5, ?_⟩
  have h65 : L0 i6 i5 = -1 := by
    have hcond : xorIdx (genIdx e0) (embedWork i5) = embedWork i6 := by
      apply Fin.ext
      dsimp only [xorIdx, genIdx, embedWork, i6, i5, e0]
      change 2 ^ 0 ^^^ (5 + 1) = 6 + 1
      decide
    dsimp only [L0, compressedL, monomialShift]
    rw [ite_eq_left hcond]
    dsimp only [slTwistCochain, genIdx, embedWork, i5, e0]
    change (if (((1 &&& 1) &&& (6 &&& 1)) ^^^
      (((1 &&& 1) &&& ((6 >>> 1) &&& 1)) &&& ((6 >>> 2) &&& 1))) == 1 then (-1 : Int) else 1) = -1
    decide
  have h56 : L0 i5 i6 = 1 := by
    have hcond : xorIdx (genIdx e0) (embedWork i6) = embedWork i5 := by
      apply Fin.ext
      dsimp only [xorIdx, genIdx, embedWork, i6, i5, e0]
      change 2 ^ 0 ^^^ (6 + 1) = 5 + 1
      decide
    dsimp only [L0, compressedL, monomialShift]
    rw [ite_eq_left hcond]
    dsimp only [slTwistCochain, genIdx, embedWork, i6, e0]
    change (if (((1 &&& 1) &&& (7 &&& 1)) ^^^
      (((1 &&& 1) &&& ((7 >>> 1) &&& 1)) &&& ((7 >>> 2) &&& 1))) == 1 then (-1 : Int) else 1) = 1
    decide
  rw [h65, h56]; decide

private theorem slTwist_bit3_eq (n : Nat) (a : Fin n) (ha : 2 ^ a.val < 8)
    (i j : WorkIdx n) (hneq : (i.val + 1) >>> 3 ≠ (j.val + 1) >>> 3) :
    compressedR (slTwistCochain n) a i j = 0 :=
  compressedR_bit3_eq (slTwistCochain n) a ha i j hneq

private theorem slTwist_lt7_eq_n4 (n : Nat) (_hn : 4 ≤ n) (b : Fin n) (hb : b.val < 3)
    (i j : WorkIdx n) (hi : i.val < 7) (hj : j.val < 7) :
    let b4 : Fin 4 := ⟨b.val, by omega⟩
    let i4 : WorkIdx 4 := ⟨i.val, by dsimp [workDim]; omega⟩
    let j4 : WorkIdx 4 := ⟨j.val, by dsimp [workDim]; omega⟩
    compressedR (slTwistCochain n) b i j = compressedR (slTwistCochain 4) b4 i4 j4 := by
  intro b4 i4 j4
  dsimp only [compressedR, monomialShift]
  by_cases h1 : xorIdx (embedWork j) (genIdx b) = embedWork i
  · have h2 : xorIdx (embedWork j4) (genIdx b4) = embedWork i4 := by
      apply Fin.ext
      have hv := congrArg Fin.val h1
      dsimp only [xorIdx, genIdx, embedWork, b4, i4, j4] at hv ⊢
      exact hv
    rw [ite_eq_left h1, ite_eq_left h2]
    dsimp only [slTwistCochain, genIdx, embedWork, b4, j4]
  · have h2 : xorIdx (embedWork j4) (genIdx b4) ≠ embedWork i4 := by
      intro heq; apply h1; apply Fin.ext
      have hv := congrArg Fin.val heq
      dsimp only [xorIdx, genIdx, embedWork, b4, i4, j4] at hv ⊢
      exact hv
    rw [ite_eq_right h1, ite_eq_right h2]

private theorem elemSkew13_lt7_eq_n4 (n : Nat) (hn : 4 ≤ n)
    (i j : WorkIdx n) (_hi : i.val < 7) (_hj : j.val < 7) :
    let hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    let u : WorkIdx n := ⟨1, by dsimp [workDim]; omega⟩
    let v : WorkIdx n := ⟨3, by dsimp [workDim]; omega⟩
    let u4 : WorkIdx 4 := ⟨1, by decide⟩
    let v4 : WorkIdx 4 := ⟨3, by decide⟩
    let i4 : WorkIdx 4 := ⟨i.val, by dsimp [workDim]; omega⟩
    let j4 : WorkIdx 4 := ⟨j.val, by dsimp [workDim]; omega⟩
    elemSkew u v i j = elemSkew u4 v4 i4 j4 := by
  intro hpow u v u4 v4 i4 j4
  dsimp only [elemSkew, matSub, elemE, u, v, u4, v4, i4, j4]
  simp only [Fin.ext_iff]

-- ===  ===
-- === [BRIDGE-BLOCK 6B START: Единичный корень c = 1 и диадический базис Шевалле sl(2^n - 2)] ===

private def R2_sl_7 : Mat7 := fun p q =>
  compressedR (slTwistCochain 4) 2 ⟨p.val, by dsimp [workDim]; omega⟩ ⟨q.val, by dsimp [workDim]; omega⟩

private def S13_7 : Mat7 := fun p q =>
  elemSkew (⟨1, by decide⟩ : WorkIdx 4) ⟨3, by decide⟩
    ⟨p.val, by dsimp [workDim]; omega⟩ ⟨q.val, by dsimp [workDim]; omega⟩

private theorem witness_R2_S13_7 :
    ∀ a b : Fin 7, matComm7 R2_sl_7 S13_7 a b =
      (if a = ⟨5, by decide⟩ ∧ b = ⟨3, by decide⟩ then (1 : Int) else 0) +
      (if a = ⟨3, by decide⟩ ∧ b = ⟨5, by decide⟩ then (1 : Int) else 0) := by
  intro a b; revert a b; decide

/-- **Универсальное тождество единичного симметрического корня для всех `n ≥ 4`:**
    `[R_2^{(F_sl)}, elemSkew 1 3] = 1 • elemSym 5 3` без множителя 3. -/
theorem comm_R2_elemSkew13_eq_elemSym53 (n : Nat) (hn : 4 ≤ n) :
    let hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    let e2 : Fin n := ⟨2, by omega⟩
    let i1 : WorkIdx n := ⟨1, by dsimp [workDim]; omega⟩
    let i3 : WorkIdx n := ⟨3, by dsimp [workDim]; omega⟩
    let i5 : WorkIdx n := ⟨5, by dsimp [workDim]; omega⟩
    matComm (compressedR (slTwistCochain n) e2) (elemSkew i1 i3) =
      matSmul 1 (elemSym i5 i3) := by
  intro hpow e2 i1 i3 i5
  have hR2_bit3 : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 →
      compressedR (slTwistCochain n) e2 p q = 0 :=
    slTwist_bit3_eq n e2 (by dsimp [e2]; decide)
  have hS13_bit3 : ∀ p q : WorkIdx n, (p.val + 1) >>> 3 ≠ (q.val + 1) >>> 3 →
      elemSkew i1 i3 p q = 0 := by
    intro p q hneq
    dsimp only [elemSkew, matSub, elemE]
    by_cases h1 : p = i1 ∧ q = i3
    · exfalso; apply hneq; rw [h1.1, h1.2]; dsimp [i1, i3]; decide
    · by_cases h2 : p = i3 ∧ q = i1
      · exfalso; apply hneq; rw [h2.1, h2.2]; dsimp [i1, i3]; decide
      · rw [ite_eq_right h1, ite_eq_right h2, Int.sub_self]
  funext p q
  by_cases hp7 : p.val < 7
  · by_cases hq7 : q.val < 7
    · have hR2_4_bit3 : ∀ a b : WorkIdx 4, (a.val + 1) >>> 3 ≠ (b.val + 1) >>> 3 →
          compressedR (slTwistCochain 4) 2 a b = 0 :=
        slTwist_bit3_eq 4 2 (by decide)
      have hS13_4_bit3 : ∀ a b : WorkIdx 4, (a.val + 1) >>> 3 ≠ (b.val + 1) >>> 3 →
          elemSkew (⟨1, by decide⟩ : WorkIdx 4) ⟨3, by decide⟩ a b = 0 := by
        intro a b hneq
        dsimp only [elemSkew, matSub, elemE]
        by_cases h1 : a = ⟨1, by decide⟩ ∧ b = ⟨3, by decide⟩
        · exfalso; apply hneq; rw [h1.1, h1.2]; decide
        · by_cases h2 : a = ⟨3, by decide⟩ ∧ b = ⟨1, by decide⟩
          · exfalso; apply hneq; rw [h2.1, h2.2]; decide
          · rw [ite_eq_right h1, ite_eq_right h2, Int.sub_self]
      have hstep1 := matComm_lt7_eq_n4 n hn
        (compressedR (slTwistCochain n) e2) (elemSkew i1 i3)
        (compressedR (slTwistCochain 4) 2) (elemSkew ⟨1, by decide⟩ ⟨3, by decide⟩)
        hR2_bit3 hS13_bit3 hR2_4_bit3 hS13_4_bit3
        (fun a b ha hb => slTwist_lt7_eq_n4 n hn e2 (by dsimp [e2]; decide) a b ha hb)
        (fun a b ha hb => elemSkew13_lt7_eq_n4 n hn a b ha hb)
        p q hp7 hq7
      have hstep2 := matComm_n4_lt7_eq_matComm7
        (compressedR (slTwistCochain 4) 2) (elemSkew ⟨1, by decide⟩ ⟨3, by decide⟩)
        hR2_4_bit3 hS13_4_bit3 ⟨p.val, hp7⟩ ⟨q.val, hq7⟩
      have hstep3 := witness_R2_S13_7 ⟨p.val, hp7⟩ ⟨q.val, hq7⟩
      have hfull : matComm (compressedR (slTwistCochain n) e2) (elemSkew i1 i3) p q =
          (if (⟨p.val, hp7⟩ : Fin 7) = ⟨5, by decide⟩ ∧ (⟨q.val, hq7⟩ : Fin 7) = ⟨3, by decide⟩ then (1 : Int) else 0) +
          (if (⟨p.val, hp7⟩ : Fin 7) = ⟨3, by decide⟩ ∧ (⟨q.val, hq7⟩ : Fin 7) = ⟨5, by decide⟩ then (1 : Int) else 0) :=
        (hstep1.trans hstep2).trans hstep3
      rw [hfull]
      dsimp only [matSmul, elemSym, matAdd, elemE, i5, i3]
      simp only [Fin.ext_iff, Int.one_mul]
    · have hcomm0 : matComm (compressedR (slTwistCochain n) e2) (elemSkew i1 i3) p q = 0 :=
        matComm_preserves_bit3_block _ _ hR2_bit3 hS13_bit3 p q
          (shiftRight3_neq_of_lt7_ge7 p.val q.val hp7 hq7)
      rw [hcomm0]
      dsimp only [matSmul, elemSym, matAdd, elemE]
      have hq3 : q ≠ i3 := fun h =>
        hq7 (by have hv := congrArg Fin.val h; dsimp [i3] at hv; omega)
      have hq5 : q ≠ i5 := fun h =>
        hq7 (by have hv := congrArg Fin.val h; dsimp [i5] at hv; omega)
      rw [ite_eq_right (fun h => hq3 h.2), ite_eq_right (fun h => hq5 h.2), Int.add_zero, Int.mul_zero]
  · have hp3 : p ≠ i3 := fun h =>
      hp7 (by have hv := congrArg Fin.val h; dsimp [i3] at hv; omega)
    have hp5 : p ≠ i5 := fun h =>
      hp7 (by have hv := congrArg Fin.val h; dsimp [i5] at hv; omega)
    have hrhs0 : matSmul 1 (elemSym i5 i3) p q = 0 := by
      dsimp only [matSmul, elemSym, matAdd, elemE]
      rw [ite_eq_right (fun h => hp5 h.1), ite_eq_right (fun h => hp3 h.1), Int.add_zero, Int.mul_zero]
    rw [hrhs0]
    by_cases hq7 : q.val < 7
    · exact matComm_preserves_bit3_block _ _ hR2_bit3 hS13_bit3 p q
        (fun h => shiftRight3_neq_of_lt7_ge7 q.val p.val hq7 hp7 h.symm)
    · dsimp only [matComm, matSub]
      have hm1 : matMul (compressedR (slTwistCochain n) e2) (elemSkew i1 i3) p q = 0 := by
        dsimp only [matMul]
        apply foldl_zero; intro _
        have hq1 : q ≠ i1 := fun h => hq7 (by have hv := congrArg Fin.val h; dsimp [i1] at hv; omega)
        have hq3 : q ≠ i3 := fun h => hq7 (by have hv := congrArg Fin.val h; dsimp [i3] at hv; omega)
        dsimp only [elemSkew, matSub, elemE]
        rw [ite_eq_right (fun h => hq3 h.2), ite_eq_right (fun h => hq1 h.2), Int.sub_self, Int.mul_zero]
      have hm2 : matMul (elemSkew i1 i3) (compressedR (slTwistCochain n) e2) p q = 0 := by
        dsimp only [matMul]
        apply foldl_zero; intro _
        have hp1 : p ≠ i1 := fun h => hp7 (by have hv := congrArg Fin.val h; dsimp [i1] at hv; omega)
        have hp3 : p ≠ i3 := fun h => hp7 (by have hv := congrArg Fin.val h; dsimp [i3] at hv; omega)
        dsimp only [elemSkew, matSub, elemE]
        rw [ite_eq_right (fun h => hp1 h.1), ite_eq_right (fun h => hp3 h.1), Int.sub_self, Int.zero_mul]
      rw [hm1, hm2, Int.sub_self]

/-- **Финальный сертификат диадического базиса Шевалле `sl(2^n - 2)` над `ℤ[1/2]` (`n ≥ 4`):**
    при наличии транспортного слоя `HasFullSkewTransport n (slTwistCochain n)`
    алгебра Ли `CliffordLieAlg n (slTwistCochain n)` порождает:
    1. Все корневые единицы `2 • elemE x y` (`= 1 • E_{x,y}` над `ℤ[1/2]`, без множителя 3);
    2. Все картановские диагонали `2 • elemCartan y x`;
    3. Имеет строго нулевой след (`⊆ sl(2^n - 2)`). -/
theorem slTwist_generates_dyadic_chevalley_basis_for_all_n_ge_4 (n : Nat) (hn : 4 ≤ n)
    (htrans : HasFullSkewTransport n (slTwistCochain n)) :
    (∀ x y : WorkIdx n, x ≠ y → CliffordLieAlg n (slTwistCochain n) (matSmul 2 (elemE x y))) ∧
    (∀ x y : WorkIdx n, x ≠ y → CliffordLieAlg n (slTwistCochain n) (matSmul 2 (elemCartan y x))) ∧
    (∀ X : WorkMat n, CliffordLieAlg n (slTwistCochain n) X → matTrace X = 0) := by
  have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  let e2 : Fin n := ⟨2, by omega⟩
  let i1 : WorkIdx n := ⟨1, by dsimp [workDim]; omega⟩
  let i3 : WorkIdx n := ⟨3, by dsimp [workDim]; omega⟩
  let i5 : WorkIdx n := ⟨5, by dsimp [workDim]; omega⟩
  have hroot : CliffordLieAlg n (slTwistCochain n) (matSmul 1 (elemSym i5 i3)) := by
    have hc := CliffordLieAlg.comm
      (CliffordLieAlg.of_gen (CliffordGen.right e2))
      (htrans i1 i3)
    rw [comm_R2_elemSkew13_eq_elemSym53 n hn] at hc
    exact hc
  have hne53 : i5 ≠ i3 := fun h => by
    have hv := congrArg Fin.val h; dsimp [i5, i3] at hv; omega
  have hbasis := clifford_chevalley_basis_from_root htrans 1 i5 i3 hne53 hroot
  have h2_1 : (2 : Int) * 1 = 2 := rfl
  rw [h2_1] at hbasis
  exact ⟨hbasis.1, hbasis.2, fun X hX => trace_zero_of_cliffordLieAlg hX⟩

-- === [BRIDGE-BLOCK 6B END] ===
        
