-- === [TRANSPORT-BLOCK 1 START: Ядро графа вращений so(W_n) и билинейность скобки Ли] ===

/-!
# SkewTransport: Конструктивный вывод транспортного слоя `so(2^n - 2)` из сжатых инверсий
Автономный верифицированный модуль на чистом ядре Lean 4 (`Init`, Zero-Mathlib, Zero-Sorry).
-/

namespace CliffordOdd.SkewTransport

abbrev Mat (m : Nat) := Fin m → Fin m → Int

def matAdd {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j + B i j
def matSub {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j - B i j
def matSmul {m : Nat} (c : Int) (A : Mat m) : Mat m := fun i j => c * A i j
def matMul {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => Fin.foldl m (fun acc k => acc + A i k * B k j) 0
def matComm {m : Nat} (A B : Mat m) : Mat m := matSub (matMul A B) (matMul B A)

def elemE {m : Nat} (u v : Fin m) : Mat m := fun i j => if i = u ∧ j = v then 1 else 0
def elemSkew {m : Nat} (u v : Fin m) : Mat m := matSub (elemE u v) (elemE v u)

/-- Антисимметрия элементарного поворота: `elemSkew v u = -1 • elemSkew u v`. -/
theorem elemSkew_antisymm {m : Nat} (u v : Fin m) :
    elemSkew v u = matSmul (-1) (elemSkew u v) := by
  funext i j; dsimp only [elemSkew, matSub, matSmul]; omega

/-- Нулевой поворот на диагонали: `elemSkew u u = 0`. -/
theorem elemSkew_self {m : Nat} (u : Fin m) :
    elemSkew u u = fun _ _ => (0 : Int) := by
  funext i j; dsimp only [elemSkew, matSub]; omega

private theorem foldl_zero_val (m : Nat) (f : Fin m → Int) (hz : ∀ k : Fin m, f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 = 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), hz ⟨d, hl⟩, Int.zero_add]
  exact gen m (Nat.le_refl m)

private theorem foldl_single_val (m : Nat) (f : Fin m → Int) (k₀ : Fin m)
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
        rw [dite_eq_right (by omega), dite_eq_left (by omega), Int.zero_add, hk]
      · have hne : (⟨d, hl⟩ : Fin m) ≠ k₀ := fun h => hlast (congrArg Fin.val h)
        rw [hz ⟨d, hl⟩ hne, Int.add_zero]
        by_cases hp : k₀.val < d
        · rw [dite_eq_left hp, dite_eq_left (by omega)]
        · rw [dite_eq_right hp, dite_eq_right (by omega)]
  have hres := gen m (Nat.le_refl m)
  rw [dite_eq_left k₀.isLt] at hres; exact hres

private theorem foldl_sub_elem (m : Nat) (f g : Fin m → Int) :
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

private theorem elemE_term_mul_zero {m : Nat} (a b c d i k j : Fin m)
    (h : ¬(i = a ∧ k = b ∧ k = c ∧ j = d)) :
    (if i = a ∧ k = b then (1 : Int) else 0) * (if k = c ∧ j = d then 1 else 0) = 0 := by
  by_cases h1 : i = a ∧ k = b
  · rw [ite_eq_left h1]
    have h2 : ¬(k = c ∧ j = d) := fun h2 => h ⟨h1.1, h1.2, h2.1, h2.2⟩
    rw [ite_eq_right h2, Int.mul_zero]
  · rw [ite_eq_right h1, Int.zero_mul]

/-- Умножение матричных единиц `elemE a b * elemE c d` при `b ≠ c` даёт нулевую матрицу. -/
private theorem matMul_elemE_ne {m : Nat} (a b c d i j : Fin m) (hbc : b ≠ c) :
    matMul (elemE a b) (elemE c d) i j = 0 := by
  dsimp only [matMul, elemE]
  apply foldl_zero_val; intro k
  exact elemE_term_mul_zero a b c d i k j (fun h => hbc (h.2.1.symm.trans h.2.2.1))

/-- Умножение матричных единиц `elemE a b * elemE b d` даёт `elemE a d`. -/
private theorem matMul_elemE_eq {m : Nat} (a b d i j : Fin m) :
    matMul (elemE a b) (elemE b d) i j = elemE a d i j := by
  dsimp only [matMul, elemE]
  by_cases had : i = a ∧ j = d
  · rw [ite_eq_left had]
    rw [foldl_single_val m _ b (fun k hkb => elemE_term_mul_zero a b b d i k j (fun h => hkb h.2.1))]
    rw [ite_eq_left ⟨had.1, rfl⟩, ite_eq_left ⟨rfl, had.2⟩, Int.one_mul]
  · rw [ite_eq_right had]
    apply foldl_zero_val; intro k
    exact elemE_term_mul_zero a b b d i k j (fun h => had ⟨h.1, h.2.2.2⟩)

private theorem matMul_sub_bilin {m : Nat} (A B C D : Mat m) (i j : Fin m) :
    matMul (matSub A B) (matSub C D) i j =
      matMul A C i j - matMul A D i j - (matMul B C i j - matMul B D i j) := by
  dsimp only [matMul, matSub]
  have h1 : (fun acc k => acc + (A i k - B i k) * (C k j - D k j)) =
      (fun acc k => acc + ((A i k * C k j - A i k * D k j) - (B i k * C k j - B i k * D k j))) := by
    funext acc k
    have hring : (A i k - B i k) * (C k j - D k j) =
        (A i k * C k j - A i k * D k j) - (B i k * C k j - B i k * D k j) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [hring]
  rw [h1, foldl_sub_elem, foldl_sub_elem, foldl_sub_elem]

/-- Строгая склейка рёбер графа вращений без ненадёжного `simp`:
    `[elemSkew a b, elemSkew b c] = elemSkew a c` для попарно различных `a, b, c`. -/
theorem comm_elemSkew_chain {m : Nat} (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    matComm (elemSkew a b) (elemSkew b c) = elemSkew a c := by
  have hba := hab.symm; have hca := hac.symm; have hcb := hbc.symm
  funext i j
  change matMul (matSub (elemE a b) (elemE b a)) (matSub (elemE b c) (elemE c b)) i j -
         matMul (matSub (elemE b c) (elemE c b)) (matSub (elemE a b) (elemE b a)) i j =
         elemE a c i j - elemE c a i j
  rw [matMul_sub_bilin, matMul_sub_bilin,
      matMul_elemE_eq a b c, matMul_elemE_ne a b c b i j hbc,
      matMul_elemE_ne b a b c i j hab, matMul_elemE_ne b a c b i j hac,
      matMul_elemE_ne b c a b i j hca, matMul_elemE_ne b c b a i j hcb,
      matMul_elemE_ne c b a b i j hba, matMul_elemE_eq c b a]
  omega

/-- Билинейность скобки Ли по скалярным множителям (для склейки рёбер с весами `2` и `4`). -/
theorem matComm_smul_both {m : Nat} (c₁ c₂ : Int) (A B : Mat m) :
    matComm (matSmul c₁ A) (matSmul c₂ B) = matSmul (c₁ * c₂) (matComm A B) := by
  funext i j
  dsimp only [matComm, matSub, matMul, matSmul]
  have hgen : ∀ (k₁ k₂ : Int) (X Y : Mat m) (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (k₁ * X i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) *
              (k₂ * Y ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j)) 0 =
      (k₁ * k₂) * Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + X i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
              Y ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
    intro k₁ k₂ X Y lim; induction lim with
    | zero => intro _; exact (Int.mul_zero _).symm
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), Int.mul_add]
      have hassoc : (k₁ * X i ⟨d, hl⟩) * (k₂ * Y ⟨d, hl⟩ j) =
          (k₁ * k₂) * (X i ⟨d, hl⟩ * Y ⟨d, hl⟩ j) := by
        rw [Int.mul_assoc, Int.mul_left_comm (X i ⟨d, hl⟩) k₂, ← Int.mul_assoc]
      rw [hassoc]
  rw [hgen c₁ c₂ A B m (Nat.le_refl m), hgen c₂ c₁ B A m (Nat.le_refl m),
      Int.mul_comm c₂ c₁, Int.mul_sub]

-- === [TRANSPORT-BLOCK 1 END] ===

-- === [TRANSPORT-BLOCK 2 START: Диадическое замыкание Z[1/2] и транзитивность графа вращений] ===

/-- Индуктивное замыкание алгебры Ли над диадическим кольцом `ℤ[1/2]`:
    помимо скобки Ли `comm`, сложения `add` и умножения на скаляр `smul`,
    разрешено сокращение на 2 (`div2`), соответствующее обратимости двойки в `ℤ[1/2]`. -/
inductive DyadicLieSpan {m : Nat} (Gen : Mat m → Prop) : Mat m → Prop where
  | of_gen {A : Mat m} : Gen A → DyadicLieSpan Gen A
  | add {A B : Mat m} : DyadicLieSpan Gen A → DyadicLieSpan Gen B → DyadicLieSpan Gen (matAdd A B)
  | smul (c : Int) {A : Mat m} : DyadicLieSpan Gen A → DyadicLieSpan Gen (matSmul c A)
  | comm {A B : Mat m} : DyadicLieSpan Gen A → DyadicLieSpan Gen B → DyadicLieSpan Gen (matComm A B)
  | div2 {A : Mat m} : DyadicLieSpan Gen (matSmul 2 A) → DyadicLieSpan Gen A

/-- Редукция произвольной степени двойки `2^k • A` к `A` в `DyadicLieSpan`. -/
theorem dyadic_cancel_pow2 {m : Nat} {Gen : Mat m → Prop} (k : Nat) {A : Mat m}
    (h : DyadicLieSpan Gen (matSmul (Int.ofNat (2 ^ k)) A)) :
    DyadicLieSpan Gen A := by
  induction k with
  | zero =>
    have h1 : matSmul (Int.ofNat (2 ^ 0)) A = A := by
      funext i j; dsimp only [matSmul]; change (1 : Int) * A i j = A i j; omega
    rw [h1] at h; exact h
  | succ d ih =>
    apply ih
    apply DyadicLieSpan.div2
    have h2 : matSmul 2 (matSmul (Int.ofNat (2 ^ d)) A) =
        matSmul (Int.ofNat (2 ^ (d + 1))) A := by
      funext i j; dsimp only [matSmul]
      rw [Nat.pow_succ]
      change (2 : Int) * (Int.ofNat (2 ^ d) * A i j) = (Int.ofNat (2 ^ d) * (2 : Int)) * A i j
      rw [Int.mul_comm (Int.ofNat (2 ^ d)) 2, Int.mul_assoc]
    rw [h2]; exact h

/-- Отношение диадической достижимости вершин `u` и `v` элементарным поворотом
    внутри `DyadicLieSpan Gen`. -/
def DyadicSkewReach {m : Nat} (Gen : Mat m → Prop) (u v : Fin m) : Prop :=
  ∃ k : Nat, DyadicLieSpan Gen (matSmul (Int.ofNat (2 ^ k)) (elemSkew u v))

/-- Из диадической достижимости немедленно следует наличие единичного поворота `elemSkew u v`. -/
theorem dyadic_reach_implies_unit {m : Nat} {Gen : Mat m → Prop} {u v : Fin m}
    (h : DyadicSkewReach Gen u v) : DyadicLieSpan Gen (elemSkew u v) := by
  obtain ⟨k, hk⟩ := h
  exact dyadic_cancel_pow2 k hk

/-- Рефлексивность: любая вершина достижима из себя при непустом множестве генераторов. -/
theorem dyadic_reach_refl {m : Nat} {Gen : Mat m → Prop}
    (hne : ∃ G : Mat m, Gen G) (u : Fin m) :
    DyadicSkewReach Gen u u := by
  refine ⟨0, ?_⟩
  obtain ⟨G, hG⟩ := hne
  have h0 : matSmul (Int.ofNat (2 ^ 0)) (elemSkew u u) = matAdd G (matSmul (-1) G) := by
    funext i j; dsimp only [matSmul, elemSkew, matAdd, matSub]
    change (1 : Int) * (elemE u u i j - elemE u u i j) = G i j + (-1) * G i j; omega
  rw [h0]
  exact DyadicLieSpan.add (DyadicLieSpan.of_gen hG) (DyadicLieSpan.smul (-1) (DyadicLieSpan.of_gen hG))

/-- Симметричность: если есть ребро `u ~ v`, то есть и обратное ребро `v ~ u`. -/
theorem dyadic_reach_symm {m : Nat} {Gen : Mat m → Prop} {u v : Fin m}
    (h : DyadicSkewReach Gen u v) : DyadicSkewReach Gen v u := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hflip : matSmul (-1) (matSmul (Int.ofNat (2 ^ k)) (elemSkew u v)) =
      matSmul (Int.ofNat (2 ^ k)) (elemSkew v u) := by
    funext i j; dsimp only [matSmul, elemSkew, matSub]
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega
  rw [← hflip]
  exact DyadicLieSpan.smul (-1) hk

/-- Транзитивность (склейка любого пути в графе вращений):
    из `u ~ v` и `v ~ w` следует `u ~ w` без привязки к одной корневой вершине. -/
theorem dyadic_reach_trans {m : Nat} {Gen : Mat m → Prop}
    (hne : ∃ G : Mat m, Gen G) {u v w : Fin m}
    (huv : DyadicSkewReach Gen u v) (hvw : DyadicSkewReach Gen v w) :
    DyadicSkewReach Gen u w := by
  by_cases heq_uw : u = w
  · rw [heq_uw]; exact dyadic_reach_refl hne w
  by_cases heq_uv : u = v
  · rw [heq_uv]; exact hvw
  by_cases heq_vw : v = w
  · rw [← heq_vw]; exact huv
  obtain ⟨k1, hk1⟩ := huv
  obtain ⟨k2, hk2⟩ := hvw
  refine ⟨k1 + k2, ?_⟩
  have hc := DyadicLieSpan.comm hk1 hk2
  rw [matComm_smul_both, comm_elemSkew_chain u v w heq_uv heq_uw heq_vw] at hc
  have hpow : matSmul (Int.ofNat (2 ^ k1) * Int.ofNat (2 ^ k2)) (elemSkew u w) =
      matSmul (Int.ofNat (2 ^ (k1 + k2))) (elemSkew u w) := by
    funext i j; dsimp only [matSmul]
    rw [Nat.pow_add]; rfl
  rw [hpow] at hc
  exact hc

-- === [TRANSPORT-BLOCK 2 END] ===

-- === [TRANSPORT-BLOCK 3-4 START: Сжатые операторы Клиффорда и лемма crossComm4_123_val] ===

abbrev CubeIdx (n : Nat) := Fin (2 ^ n)
def workDim (n : Nat) : Nat := 2 ^ n - 2
abbrev WorkIdx (n : Nat) := Fin (workDim n)
abbrev Cochain2 (n : Nat) := CubeIdx n → CubeIdx n → Int

/-- Элементарная граница `1 <<< a < 2 ^ n` для `a < n` без внешних импортов. -/
private theorem one_shiftLeft_lt_two_pow {a n : Nat} (ha : a < n) : 1 <<< a < 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by omega) ha

/-- Базисный вектор инверсии `2^a` на `n`-битном кубе. -/
def basisVec (n : Nat) (a : Fin n) : CubeIdx n :=
  ⟨1 <<< a.val, one_shiftLeft_lt_two_pow a.isLt⟩

/-- Сжатый оператор левого сдвига `L_a^{(F)}` на пространстве `W_n` с поглощением на полюсах `{0, ω}`. -/
def compressedL {n : Nat} (F : Cochain2 n) (a : Fin n) : Mat (workDim n) :=
  fun i j =>
    let x := i.val + 1
    let y := j.val + 1
    let ea := 1 <<< a.val
    if (ea ^^^ y) == x then
      F ⟨ea, one_shiftLeft_lt_two_pow a.isLt⟩
        ⟨y, by have hj := j.isLt; dsimp only [workDim] at hj; omega⟩
    else 0

/-- Сжатый оператор правого сдвига `R_b^{(F)}` на пространстве `W_n` с поглощением на полюсах `{0, ω}`. -/
def compressedR {n : Nat} (F : Cochain2 n) (b : Fin n) : Mat (workDim n) :=
  fun i j =>
    let x := i.val + 1
    let y := j.val + 1
    let eb := 1 <<< b.val
    if (y ^^^ eb) == x then
      F ⟨y, by have hj := j.isLt; dsimp only [workDim] at hj; omega⟩
        ⟨eb, one_shiftLeft_lt_two_pow b.isLt⟩
    else 0

/-- Множество базовых генераторов сжатой скрученной алгебры Клиффорда `{L_a^{(F)}, R_b^{(F)}}`. -/
inductive CompressedGen {n : Nat} (F : Cochain2 n) : Mat (workDim n) → Prop where
  | left (a : Fin n) : CompressedGen F (compressedL F a)
  | right (b : Fin n) : CompressedGen F (compressedR F b)

/-- Кубическая 2-коцепь `D_{0,1,2}(x, y) = (-1)^{x_0 y_1 y_2}` (источник когомологического пробоя). -/
def cubicCochain {n : Nat} (_h4 : 4 ≤ n) : Cochain2 n :=
  fun x y =>
    let bit := (x.val &&& 1) &&& ((y.val >>> 1) &&& 1) &&& ((y.val >>> 2) &&& 1)
    if bit == 1 then -1 else 1

/-- Мост вычислительной рефлексии (`decide`). -/
theorem eq_matSmul_elemSkew_of_forall {m : Nat} (c : Int) (u v : Fin m) (M : Mat m)
    (h : ∀ i j : Fin m, M i j = c * elemSkew u v i j) :
    M = matSmul c (elemSkew u v) := by
  funext i j; exact h i j

/-- Сертификат диадического ребра `u ~ v` веса `2^k` из конкретного элемента `M ∈ DyadicLieSpan Gen`. -/
theorem dyadic_reach_of_cert {m : Nat} {Gen : Mat m → Prop} (k : Nat) (u v : Fin m) (M : Mat m)
    (hM : DyadicLieSpan Gen M)
    (heq : ∀ i j : Fin m, M i j = Int.ofNat (2 ^ k) * elemSkew u v i j) :
    DyadicSkewReach Gen u v := by
  refine ⟨k, ?_⟩
  rw [← eq_matSmul_elemSkew_of_forall (Int.ofNat (2 ^ k)) u v M heq]
  exact hM

abbrev Gen4 := CompressedGen (@cubicCochain 4 (by decide))

def L4 (a : Fin 4) : Mat (workDim 4) :=
  compressedL (@cubicCochain 4 (by decide)) a

def R4 (b : Fin 4) : Mat (workDim 4) :=
  compressedR (@cubicCochain 4 (by decide)) b

theorem L4_in_span (a : Fin 4) : DyadicLieSpan Gen4 (L4 a) :=
  DyadicLieSpan.of_gen (CompressedGen.left a)

theorem R4_in_span (b : Fin 4) : DyadicLieSpan Gen4 (R4 b) :=
  DyadicLieSpan.of_gen (CompressedGen.right b)

/-- Измеритель асимметрии `Q₀ = L₄(0) - R₄(0) ∈ DyadicLieSpan`. -/
def Q4_0 : Mat (workDim 4) :=
  matSub (L4 0) (R4 0)

theorem Q4_0_in_span : DyadicLieSpan Gen4 Q4_0 := by
  have hq : Q4_0 = matAdd (L4 0) (matSmul (-1) (R4 0)) := by
    funext i j; dsimp only [Q4_0, matSub, matAdd, matSmul]; omega
  rw [hq]
  exact DyadicLieSpan.add (L4_in_span 0) (DyadicLieSpan.smul (-1) (R4_in_span 0))

/-- Двойной коммутатор `[[L4 a, L4 b], [L4 b, L4 c]]` — пересечение двух граничных пар рёбер. -/
def crossComm4 (a b c : Fin 4) : Mat (workDim 4) :=
  matComm (matComm (L4 a) (L4 b)) (matComm (L4 b) (L4 c))

theorem crossComm4_in_span (a b c : Fin 4) : DyadicLieSpan Gen4 (crossComm4 a b c) :=
  DyadicLieSpan.comm
    (DyadicLieSpan.comm (L4_in_span a) (L4_in_span b))
    (DyadicLieSpan.comm (L4_in_span b) (L4_in_span c))

/-- Единственная проверочная лемма: `crossComm4 1 2 3 = elemSkew 1 7 + elemSkew 12 6`. -/
private theorem crossComm4_123_val :
    crossComm4 1 2 3 =
      matAdd (elemSkew ⟨1, by dsimp only [workDim]; omega⟩ ⟨7, by dsimp only [workDim]; omega⟩)
             (elemSkew ⟨12, by dsimp only [workDim]; omega⟩ ⟨6, by dsimp only [workDim]; omega⟩) := by
  funext i j; revert i j; decide

-- === [TRANSPORT-BLOCK 3-4 END] ===

/-- Симметрический блок `elemSym u v = elemE u v + elemE v u` (сектор Картана `p`). -/
def elemSym {m : Nat} (u v : Fin m) : Mat m := matAdd (elemE u v) (elemE v u)

/-- Шаг 2: `[Q₀, elemSkew 1 7 + elemSkew 12 6] = 2 • elemSym 12 5`
    (переход в симметрический сектор Картана). -/
private theorem q4_sym_step2 :
    matComm Q4_0
      (matAdd (elemSkew ⟨1, by dsimp only [workDim]; omega⟩ ⟨7, by dsimp only [workDim]; omega⟩)
             (elemSkew ⟨12, by dsimp only [workDim]; omega⟩ ⟨6, by dsimp only [workDim]; omega⟩)) =
      matSmul 2 (elemSym ⟨12, by dsimp only [workDim]; omega⟩ ⟨5, by dsimp only [workDim]; omega⟩) := by
  funext i j; revert i j; decide

-- === [TRANSPORT-BLOCK 3-4 END] ===

-- === [TRANSPORT-BLOCK 5A START: Склейка сектора Картана elemSym и вращений elemSkew] ===

theorem foldl_add_elem (m : Nat) (f g : Fin m → Int) :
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

theorem matMul_add_sub_bilin {m : Nat} (A B C D : Mat m) (i j : Fin m) :
    matMul (matAdd A B) (matSub C D) i j =
      (matMul A C i j - matMul A D i j) + (matMul B C i j - matMul B D i j) := by
  dsimp only [matMul, matAdd, matSub]
  have h1 : (fun acc k => acc + (A i k + B i k) * (C k j - D k j)) =
      (fun acc k => acc + ((A i k * C k j - A i k * D k j) + (B i k * C k j - B i k * D k j))) := by
    funext acc k
    have hr : (A i k + B i k) * (C k j - D k j) =
        (A i k * C k j - A i k * D k j) + (B i k * C k j - B i k * D k j) := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
    rw [hr]
  rw [h1, foldl_add_elem, foldl_sub_elem, foldl_sub_elem]

theorem matMul_sub_add_bilin {m : Nat} (A B C D : Mat m) (i j : Fin m) :
    matMul (matSub A B) (matAdd C D) i j =
      (matMul A C i j + matMul A D i j) - (matMul B C i j + matMul B D i j) := by
  dsimp only [matMul, matAdd, matSub]
  have h1 : (fun acc k => acc + (A i k - B i k) * (C k j + D k j)) =
      (fun acc k => acc + ((A i k * C k j + A i k * D k j) - (B i k * C k j + B i k * D k j))) := by
    funext acc k
    have hr : (A i k - B i k) * (C k j + D k j) =
        (A i k * C k j + A i k * D k j) - (B i k * C k j + B i k * D k j) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    rw [hr]
  rw [h1, foldl_sub_elem, foldl_add_elem, foldl_add_elem]

/-- Склейка симметрического и кососимметрического рёбер:
    `[elemSym a b, elemSkew b c] = elemSym a c` для попарно различных `a, b, c`. -/
theorem comm_elemSym_elemSkew {m : Nat} (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    matComm (elemSym a b) (elemSkew b c) = elemSym a c := by
  have hba := hab.symm; have hca := hac.symm; have hcb := hbc.symm
  funext i j
  change matMul (matAdd (elemE a b) (elemE b a)) (matSub (elemE b c) (elemE c b)) i j -
         matMul (matSub (elemE b c) (elemE c b)) (matAdd (elemE a b) (elemE b a)) i j =
         elemE a c i j + elemE c a i j
  rw [matMul_add_sub_bilin, matMul_sub_add_bilin,
      matMul_elemE_eq a b c i j, matMul_elemE_ne a b c b i j hbc,
      matMul_elemE_ne b a b c i j hab, matMul_elemE_ne b a c b i j hac,
      matMul_elemE_ne b c a b i j hca, matMul_elemE_ne b c b a i j hcb,
      matMul_elemE_ne c b a b i j hba, matMul_elemE_eq c b a i j]
  omega

-- === [TRANSPORT-BLOCK 5B START: Диагональный тор Картана elemDiag] ===

/-- Диагональный корневой элемент Шевалле `H_{u,v} = E_{u,u} - E_{v,v}`. -/
def elemDiag {m : Nat} (u v : Fin m) : Mat m := matSub (elemE u u) (elemE v v)

/-- Выход в диагональный тор Картана из одной пары `(u, v)`:
    `[elemSym u v, elemSkew u v] = -2 • elemDiag u v` при `u ≠ v`. -/
theorem comm_elemSym_elemSkew_diag {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemSym u v) (elemSkew u v) = matSmul (-2) (elemDiag u v) := by
  have hvu := huv.symm
  funext i j
  change matMul (matAdd (elemE u v) (elemE v u)) (matSub (elemE u v) (elemE v u)) i j -
         matMul (matSub (elemE u v) (elemE v u)) (matAdd (elemE u v) (elemE v u)) i j =
         (-2) * (elemE u u i j - elemE v v i j)
  rw [matMul_add_sub_bilin, matMul_sub_add_bilin,
      matMul_elemE_eq u v u i j,
      matMul_elemE_ne u v u v i j hvu,
      matMul_elemE_eq v u v i j,
      matMul_elemE_ne v u v u i j huv]
  omega

-- === [TRANSPORT-BLOCK 5B END] ===

-- === [TRANSPORT-BLOCK 5C START: Полное замыкание сектора Картана, тора и матричных единиц] ===

theorem elemSym_symm {m : Nat} (u v : Fin m) : elemSym u v = elemSym v u := by
  funext i j; dsimp only [elemSym, matAdd]; omega

/-- Если граф вращений `DyadicSkewReach` связен и есть одно ребро `elemSym u₀ v₀`,
    то в `DyadicLieSpan` порождаются ВСЕ матричные единицы `elemE u v` (`u ≠ v`),
    симметрические блоки `elemSym u v` и весь диагональный тор `elemDiag u v`. -/
theorem cartan_full_expansion {m : Nat} {Gen : Mat m → Prop}
    (hconn : ∀ u v : Fin m, DyadicSkewReach Gen u v)
    (u₀ v₀ : Fin m) (hne₀ : u₀ ≠ v₀)
    (hsym₀ : DyadicLieSpan Gen (elemSym u₀ v₀)) :
    (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemSym u v)) ∧
    (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemDiag u v)) ∧
    (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemE u v)) := by
  have hstep1 : ∀ w : Fin m, w ≠ u₀ → DyadicLieSpan Gen (elemSym u₀ w) := by
    intro w hwu₀
    by_cases hwv₀ : w = v₀
    · rw [hwv₀]; exact hsym₀
    · have hc := DyadicLieSpan.comm hsym₀ (dyadic_reach_implies_unit (hconn v₀ w))
      rw [comm_elemSym_elemSkew u₀ v₀ w hne₀ (Ne.symm hwu₀) (Ne.symm hwv₀)] at hc
      exact hc
  have hsym_all : ∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemSym u v) := by
    intro u v huv
    by_cases huu₀ : u = u₀
    · rw [huu₀] at huv ⊢; exact hstep1 v (Ne.symm huv)
    · have h1 : DyadicLieSpan Gen (elemSym u u₀) := by
        rw [elemSym_symm]; exact hstep1 u huu₀
      by_cases hvu₀ : v = u₀
      · rw [hvu₀]; exact h1
      · have hc := DyadicLieSpan.comm h1 (dyadic_reach_implies_unit (hconn u₀ v))
        rw [comm_elemSym_elemSkew u u₀ v huu₀ huv (Ne.symm hvu₀)] at hc
        exact hc
  have hdiag_all : ∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemDiag u v) := by
    intro u v huv
    have hc := DyadicLieSpan.comm (hsym_all u v huv) (dyadic_reach_implies_unit (hconn u v))
    rw [comm_elemSym_elemSkew_diag u v huv] at hc
    have hpos : matSmul (-1) (matSmul (-2) (elemDiag u v)) = matSmul 2 (elemDiag u v) := by
      funext i j; dsimp only [matSmul]; omega
    have hc2 := DyadicLieSpan.smul (-1) hc
    rw [hpos] at hc2
    exact DyadicLieSpan.div2 hc2
  refine ⟨hsym_all, hdiag_all, fun u v huv => ?_⟩
  have hsum := DyadicLieSpan.add (hsym_all u v huv) (dyadic_reach_implies_unit (hconn u v))
  have h2e : matAdd (elemSym u v) (elemSkew u v) = matSmul 2 (elemE u v) := by
    funext i j; dsimp only [matAdd, elemSym, elemSkew, matSub, matSmul]; omega
  rw [h2e] at hsum
  exact DyadicLieSpan.div2 hsum

-- === [TRANSPORT-BLOCK 6A START: Извлечение симметрического генератора базы n = 4] ===

/-- Вспомогательный индекс рабочей решётки `WorkIdx 4` (`Fin 14`). -/
abbrev wIdx4 (k : Nat) (hk : k < workDim 4 := by decide) : WorkIdx 4 := ⟨k, hk⟩

/-- Элемент `elemSym 12 5` принадлежит диадическому замыканию `DyadicLieSpan Gen4`. -/
theorem elemSym4_12_5_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 12) (wIdx4 5)) := by
  dsimp only [wIdx4]
  have h1 : DyadicLieSpan Gen4
      (matAdd (elemSkew ⟨1, by dsimp only [workDim]; omega⟩ ⟨7, by dsimp only [workDim]; omega⟩)
             (elemSkew ⟨12, by dsimp only [workDim]; omega⟩ ⟨6, by dsimp only [workDim]; omega⟩)) := by
    rw [← crossComm4_123_val]
    exact crossComm4_in_span 1 2 3
  have hc := DyadicLieSpan.comm Q4_0_in_span h1
  rw [q4_sym_step2] at hc
  exact DyadicLieSpan.div2 hc

/-- Непустота множества генераторов `Gen4` (нужна для рефлексивности `dyadic_reach_refl`). -/
theorem gen4_nonempty : ∃ G : Mat (workDim 4), Gen4 G :=
  ⟨L4 0, CompressedGen.left 0⟩


-- === [TRANSPORT-BLOCK 6B START: Фильтр Картана [p, p] -> k и выделение первых рёбер] ===

theorem matMul_add_add_bilin {m : Nat} (A B C D : Mat m) (i j : Fin m) :
    matMul (matAdd A B) (matAdd C D) i j =
      (matMul A C i j + matMul A D i j) + (matMul B C i j + matMul B D i j) := by
  dsimp only [matMul, matAdd]
  have h1 : (fun acc k => acc + (A i k + B i k) * (C k j + D k j)) =
      (fun acc k => acc + ((A i k * C k j + A i k * D k j) + (B i k * C k j + B i k * D k j))) := by
    funext acc k
    have hr : (A i k + B i k) * (C k j + D k j) =
        (A i k * C k j + A i k * D k j) + (B i k * C k j + B i k * D k j) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    rw [hr]
  rw [h1, foldl_add_elem, foldl_add_elem, foldl_add_elem]

/-- Коммутатор двух симметрических блоков `[elemSym a b, elemSym b c] = elemSkew a c`
    для попарно различных `a, b, c`. -/
theorem comm_elemSym_elemSym {m : Nat} (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    matComm (elemSym a b) (elemSym b c) = elemSkew a c := by
  have hba := hab.symm; have hca := hac.symm; have hcb := hbc.symm
  funext i j
  change matMul (matAdd (elemE a b) (elemE b a)) (matAdd (elemE b c) (elemE c b)) i j -
         matMul (matAdd (elemE b c) (elemE c b)) (matAdd (elemE a b) (elemE b a)) i j =
         elemE a c i j - elemE c a i j
  rw [matMul_add_add_bilin, matMul_add_add_bilin,
      matMul_elemE_eq a b c i j, matMul_elemE_ne a b c b i j hbc,
      matMul_elemE_ne b a b c i j hab, matMul_elemE_ne b a c b i j hac,
      matMul_elemE_ne b c a b i j hca, matMul_elemE_ne b c b a i j hcb,
      matMul_elemE_ne c b a b i j hba, matMul_elemE_eq c b a i j]
  omega

/-- Вспомогательная сумма `crossComm4 1 2 3 = elemSkew 1 7 + elemSkew 12 6` в `DyadicLieSpan Gen4`. -/
theorem sum_skew_1_7_and_12_6_in_span :
    DyadicLieSpan Gen4 (matAdd (elemSkew (wIdx4 1) (wIdx4 7)) (elemSkew (wIdx4 12) (wIdx4 6))) := by
  dsimp only [wIdx4]
  rw [← crossComm4_123_val]
  exact crossComm4_in_span 1 2 3

/-- Изолированное симметрическое ребро `elemSym 5 6 ∈ DyadicLieSpan Gen4`. -/
theorem elemSym4_5_6_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 5) (wIdx4 6)) := by
  have hc := DyadicLieSpan.comm elemSym4_12_5_in_span sum_skew_1_7_and_12_6_in_span
  have hval : matComm (elemSym (wIdx4 12) (wIdx4 5))
      (matAdd (elemSkew (wIdx4 1) (wIdx4 7)) (elemSkew (wIdx4 12) (wIdx4 6))) =
      elemSym (wIdx4 5) (wIdx4 6) := by
    funext i j; revert i j; decide
  rw [hval] at hc
  exact hc

/-- Первое чистое изолированное вращение `elemSkew 12 6 ∈ DyadicLieSpan Gen4` (и ребро `12 ~ 6`). -/
theorem reach4_12_6 : DyadicSkewReach Gen4 (wIdx4 12) (wIdx4 6) := by
  refine ⟨0, ?_⟩
  have hc := DyadicLieSpan.comm elemSym4_12_5_in_span elemSym4_5_6_in_span
  rw [comm_elemSym_elemSym (wIdx4 12) (wIdx4 5) (wIdx4 6) (by decide) (by decide) (by decide)] at hc
  have h1 : matSmul (Int.ofNat (2 ^ 0)) (elemSkew (wIdx4 12) (wIdx4 6)) =
      elemSkew (wIdx4 12) (wIdx4 6) := by
    funext i j; dsimp only [matSmul]; change (1 : Int) * _ = _; omega
  rw [h1]
  exact hc

/-- Второе чистое изолированное вращение `elemSkew 1 7 ∈ DyadicLieSpan Gen4` (вычитанием из суммы). -/
theorem reach4_1_7 : DyadicSkewReach Gen4 (wIdx4 1) (wIdx4 7) := by
  refine ⟨0, ?_⟩
  have hunit := dyadic_reach_implies_unit reach4_12_6
  have hsub := DyadicLieSpan.add sum_skew_1_7_and_12_6_in_span (DyadicLieSpan.smul (-1) hunit)
  have hclean : matAdd (matAdd (elemSkew (wIdx4 1) (wIdx4 7)) (elemSkew (wIdx4 12) (wIdx4 6)))
      (matSmul (-1) (elemSkew (wIdx4 12) (wIdx4 6))) =
      matSmul (Int.ofNat (2 ^ 0)) (elemSkew (wIdx4 1) (wIdx4 7)) := by
    funext i j; dsimp only [matAdd, matSmul]; change _ + (-1) * _ = (1 : Int) * _; omega
  rw [hclean] at hsub
  exact hsub

-- === [TRANSPORT-BLOCK 6B END] ===

-- === [TRANSPORT-BLOCK 6C START: Универсальный перенос рёбер коммутатором в DyadicLieSpan] ===

/-- Если оператор `G ∈ DyadicLieSpan Gen` при коммутировании с ребром `u ~ v`
    даёт одиночное ребро `c • elemSkew u' v'` с единичным коэффициентом `c ∈ {1, -1}`
    (например, при аннигиляции второго конца на поглощающем полюсе `{0, ω}`),
    то в графе вращений появляется ребро `u' ~ v'`. -/
theorem dyadic_reach_of_comm_unit {m : Nat} {Gen : Mat m → Prop}
    (G : Mat m) (hG : DyadicLieSpan Gen G)
    (u v u' v' : Fin m) (c : Int) (hc_unit : c = 1 ∨ c = -1)
    (hreach : DyadicSkewReach Gen u v)
    (hcomm : matComm G (elemSkew u v) = matSmul c (elemSkew u' v')) :
    DyadicSkewReach Gen u' v' := by
  refine ⟨0, ?_⟩
  have h1 := DyadicLieSpan.comm hG (dyadic_reach_implies_unit hreach)
  rw [hcomm] at h1
  have hunit : DyadicLieSpan Gen (elemSkew u' v') := by
    rcases hc_unit with rfl | rfl
    · have hpos : matSmul 1 (elemSkew u' v') = elemSkew u' v' := by
        funext i j; dsimp only [matSmul]; omega
      rw [hpos] at h1; exact h1
    · have hneg : matSmul (-1) (matSmul (-1) (elemSkew u' v')) = elemSkew u' v' := by
        funext i j; dsimp only [matSmul]; omega
      have h2 := DyadicLieSpan.smul (-1) h1
      rw [hneg] at h2; exact h2
  have hzero : matSmul (Int.ofNat (2 ^ 0)) (elemSkew u' v') = elemSkew u' v' := by
    funext i j; dsimp only [matSmul]; change (1 : Int) * _ = _; omega
  rw [hzero]
  exact hunit

-- === [TRANSPORT-BLOCK 6D START: Символьный закон действия compressedL для произвольного n] ===

/-- Вложение индекса рабочей решётки `WorkIdx n` во внутренность куба `CubeIdx n` (`u ↦ u + 1`). -/
def cubeIdxOfWork {n : Nat} (u : WorkIdx n) : CubeIdx n :=
  ⟨u.val + 1, by have hu := u.isLt; dsimp only [workDim] at hu; omega⟩

/-- Умножение слева сжатого оператора `compressedL F a` на матричную единицу `elemE u v`:
    сводится к проверке одного индекса без суммирования по `Fin (workDim n)`. -/
theorem matMul_compressedL_elemE {n : Nat} (F : Cochain2 n) (a : Fin n)
    (u v i j : WorkIdx n) :
    matMul (compressedL F a) (elemE u v) i j =
      if j = v ∧ ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1 then
        F (basisVec n a) (cubeIdxOfWork u)
      else 0 := by
  dsimp only [matMul, elemE, compressedL, basisVec, cubeIdxOfWork]
  by_cases hjv : j = v
  · rw [foldl_single_val (workDim n) _ u (fun k hku => by
      have hne : ¬(k = u ∧ j = v) := fun h => hku h.1
      rw [ite_eq_right hne, Int.mul_zero])]
    have huuv : u = u ∧ j = v := ⟨rfl, hjv⟩
    rw [ite_eq_left huuv, Int.mul_one]
    by_cases hcond : ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1
    · have hbeq : (((1 <<< a.val) ^^^ (u.val + 1)) == i.val + 1) = true := beq_iff_eq.mpr hcond
      have houter : j = v ∧ ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1 := ⟨hjv, hcond⟩
      rw [ite_eq_left hbeq, ite_eq_left houter]
    · have hbeq : (((1 <<< a.val) ^^^ (u.val + 1)) == i.val + 1) = false := beq_eq_false_iff_ne.mpr hcond
      have houter : ¬(j = v ∧ ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1) := fun h => hcond h.2
      rw [ite_eq_right (by rw [hbeq]; exact Bool.false_ne_true), ite_eq_right houter]
  · have houter : ¬(j = v ∧ ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1) := fun h => hjv h.1
    rw [ite_eq_right houter]
    apply foldl_zero_val; intro k
    have hne : ¬(k = u ∧ j = v) := fun h => hjv h.2
    rw [ite_eq_right hne, Int.mul_zero]

/-- Умножение справа матричной единицы `elemE u v` на сжатый оператор `compressedL F a`. -/
theorem matMul_elemE_compressedL {n : Nat} (F : Cochain2 n) (a : Fin n)
    (u v i j : WorkIdx n) :
    matMul (elemE u v) (compressedL F a) i j =
      if i = u ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = v.val + 1 then
        F (basisVec n a) (cubeIdxOfWork j)
      else 0 := by
  dsimp only [matMul, elemE, compressedL, basisVec, cubeIdxOfWork]
  by_cases hiu : i = u
  · rw [foldl_single_val (workDim n) _ v (fun k hkv => by
      have hne : ¬(i = u ∧ k = v) := fun h => hkv h.2
      rw [ite_eq_right hne, Int.zero_mul])]
    have hiuv : i = u ∧ v = v := ⟨hiu, rfl⟩
    rw [ite_eq_left hiuv, Int.one_mul]
    by_cases hcond : ((1 <<< a.val) ^^^ (j.val + 1)) = v.val + 1
    · have hbeq : (((1 <<< a.val) ^^^ (j.val + 1)) == v.val + 1) = true := beq_iff_eq.mpr hcond
      have houter : i = u ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = v.val + 1 := ⟨hiu, hcond⟩
      rw [ite_eq_left hbeq, ite_eq_left houter]
    · have hbeq : (((1 <<< a.val) ^^^ (j.val + 1)) == v.val + 1) = false := beq_eq_false_iff_ne.mpr hcond
      have houter : ¬(i = u ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = v.val + 1) := fun h => hcond h.2
      rw [ite_eq_right (by rw [hbeq]; exact Bool.false_ne_true), ite_eq_right houter]
  · have houter : ¬(i = u ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = v.val + 1) := fun h => hiu h.1
    rw [ite_eq_right houter]
    apply foldl_zero_val; intro k
    have hne : ¬(i = u ∧ k = v) := fun h => hiu h.1
    rw [ite_eq_right hne, Int.zero_mul]

-- === [TRANSPORT-BLOCK 6D END] ===

-- === [TRANSPORT-BLOCK 6E START: Символьный перенос граничного ребра на полюсе для любого n] ===

/-- Если вершина `v` при сдвиге на `2^a` уходит в поглощающий полюс `{0, 2^n - 1}`
    (ни для какой рабочей вершины `w` не выполнено `(1 <<< a) ^^^ (w + 1) = v + 1`),
    а вершина `u` переходит в `u'` с противоположным значением коцепи (`s` и `-s`),
    то `[compressedL F a, elemSkew u v] = s • elemSkew u' v`. -/
theorem comm_compressedL_elemSkew_pole {n : Nat} (F : Cochain2 n) (a : Fin n)
    (u v u' : WorkIdx n) (s : Int)
    (hu_step : ((1 <<< a.val) ^^^ (u.val + 1)) = u'.val + 1)
    (hv_pole : ∀ w : WorkIdx n, ((1 <<< a.val) ^^^ (w.val + 1)) ≠ v.val + 1)
    (hF_u : F (basisVec n a) (cubeIdxOfWork u) = s)
    (hF_u' : F (basisVec n a) (cubeIdxOfWork u') = -s) :
    matComm (compressedL F a) (elemSkew u v) = matSmul s (elemSkew u' v) := by
  have huv' : u' ≠ v := fun h => hv_pole u (by rw [hu_step, h])
  have hu'_step : ((1 <<< a.val) ^^^ (u'.val + 1)) = u.val + 1 := by
    rw [← hu_step, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  funext i j
  change matMul (compressedL F a) (matSub (elemE u v) (elemE v u)) i j -
         matMul (matSub (elemE u v) (elemE v u)) (compressedL F a) i j =
         s * (elemE u' v i j - elemE v u' i j)
  have hlinL : ∀ (X Y : Mat (workDim n)),
      matMul (compressedL F a) (matSub X Y) i j =
        matMul (compressedL F a) X i j - matMul (compressedL F a) Y i j := by
    intro X Y; dsimp only [matMul, matSub]
    have hs : (fun acc k => acc + compressedL F a i k * (X k j - Y k j)) =
        (fun acc k => acc + (compressedL F a i k * X k j - compressedL F a i k * Y k j)) := by
      funext acc k; rw [Int.mul_sub]
    rw [hs, foldl_sub_elem]
  have hlinR : ∀ (X Y : Mat (workDim n)),
      matMul (matSub X Y) (compressedL F a) i j =
        matMul X (compressedL F a) i j - matMul Y (compressedL F a) i j := by
    intro X Y; dsimp only [matMul, matSub]
    have hs : (fun acc k => acc + (X i k - Y i k) * compressedL F a k j) =
        (fun acc k => acc + (X i k * compressedL F a k j - Y i k * compressedL F a k j)) := by
      funext acc k; rw [Int.sub_mul]
    rw [hs, foldl_sub_elem]
  rw [hlinL, hlinR,
      matMul_compressedL_elemE F a u v i j,
      matMul_compressedL_elemE F a v u i j,
      matMul_elemE_compressedL F a u v i j,
      matMul_elemE_compressedL F a v u i j]
  have hzero2 : ¬(j = u ∧ ((1 <<< a.val) ^^^ (v.val + 1)) = i.val + 1) := by
    intro h
    have hinv : ((1 <<< a.val) ^^^ (i.val + 1)) = v.val + 1 := by
      rw [← h.2, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    exact hv_pole i hinv
  have hzero3 : ¬(i = u ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = v.val + 1) :=
    fun h => hv_pole j h.2
  rw [ite_eq_right hzero2, ite_eq_right hzero3]
  have heq1 : (j = v ∧ ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1) ↔ (i = u' ∧ j = v) := by
    constructor
    · rintro ⟨hjv, hstep⟩
      refine ⟨Fin.ext ?_, hjv⟩
      rw [hu_step] at hstep; omega
    · rintro ⟨hiu', hjv⟩
      refine ⟨hjv, ?_⟩
      rw [hu_step, hiu']
  have heq4 : (i = v ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1) ↔ (i = v ∧ j = u') := by
    constructor
    · rintro ⟨hiv, hstep⟩
      refine ⟨hiv, Fin.ext ?_⟩
      have hinv : ((1 <<< a.val) ^^^ (u.val + 1)) = j.val + 1 := by
        rw [← hstep, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [hu_step] at hinv; omega
    · rintro ⟨hiv, hju'⟩
      refine ⟨hiv, ?_⟩
      rw [hju', hu'_step]
  dsimp only [elemE]
  by_cases h1 : i = u' ∧ j = v
  · have h1' : j = v ∧ ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1 := heq1.mpr h1
    have h4 : ¬(i = v ∧ j = u') := fun h => huv' (h.1.symm.trans h1.1).symm
    have h4' : ¬(i = v ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1) := fun h => h4 (heq4.mp h)
    rw [ite_eq_left h1', ite_eq_right h4', ite_eq_left h1, ite_eq_right h4, hF_u]
    simp
  · have h1' : ¬(j = v ∧ ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1) := fun h => h1 (heq1.mp h)
    rw [ite_eq_right h1', ite_eq_right h1]
    by_cases h4 : i = v ∧ j = u'
    · have h4' : i = v ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1 := heq4.mpr h4
      have hcube : cubeIdxOfWork j = cubeIdxOfWork u' := congrArg cubeIdxOfWork h4.2
      rw [ite_eq_left h4', ite_eq_left h4, hcube, hF_u']
      simp
    · have h4' : ¬(i = v ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1) := fun h => h4 (heq4.mp h)
      rw [ite_eq_right h4', ite_eq_right h4]
      simp

/-- Готовый шаг распространения достижимости вдоль полюсной грани для любого `n`. -/
theorem dyadic_reach_pole_step {n : Nat} (F : Cochain2 n) (a : Fin n)
    (u v u' : WorkIdx n) (s : Int) (hs : s = 1 ∨ s = -1)
    (hreach : DyadicSkewReach (CompressedGen F) u v)
    (hu_step : ((1 <<< a.val) ^^^ (u.val + 1)) = u'.val + 1)
    (hv_pole : ∀ w : WorkIdx n, ((1 <<< a.val) ^^^ (w.val + 1)) ≠ v.val + 1)
    (hF_u : F (basisVec n a) (cubeIdxOfWork u) = s)
    (hF_u' : F (basisVec n a) (cubeIdxOfWork u') = -s) :
    DyadicSkewReach (CompressedGen F) u' v :=
  dyadic_reach_of_comm_unit (compressedL F a) (DyadicLieSpan.of_gen (CompressedGen.left a))
    u v u' v s hs hreach (comm_compressedL_elemSkew_pole F a u v u' s hu_step hv_pole hF_u hF_u')

-- === [TRANSPORT-BLOCK 6G-1 START: Универсальная формула [X, elemSym u v] и значение compressedQ] ===

/-- Асимметрический генератор `Q_a = compressedL F a - compressedR F a` (измеритель коцепи на оси `a`). -/
def compressedQ {n : Nat} (F : Cochain2 n) (a : Fin n) : Mat (workDim n) :=
  matSub (compressedL F a) (compressedR F a)

private theorem matMul_add_right_elem {m : Nat} (A B C : Mat m) (i j : Fin m) :
    matMul A (matAdd B C) i j = matMul A B i j + matMul A C i j := by
  dsimp only [matMul, matAdd]
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
          (B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j + C ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j)) 0 =
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ * B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j +
               A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ * C ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j)) 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), Int.mul_add]
  rw [gen m (Nat.le_refl m), foldl_add_elem]

private theorem matMul_add_left_elem {m : Nat} (A B C : Mat m) (i j : Fin m) :
    matMul (matAdd A B) C i j = matMul A C i j + matMul B C i j := by
  dsimp only [matMul, matAdd]
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ + B i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) *
          C ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 =
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ * C ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j +
               B i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ * C ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j)) 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), Int.add_mul]
  rw [gen m (Nat.le_refl m), foldl_add_elem]

private theorem matMul_elemE_right_elem {m : Nat} (A : Mat m) (u v i j : Fin m) :
    matMul A (elemE u v) i j = if j = v then A i u else 0 := by
  dsimp only [matMul, elemE]
  by_cases hjv : j = v
  · rw [ite_eq_left hjv]
    rw [foldl_single_val m _ u (fun k hku => by
      have hne : ¬(k = u ∧ j = v) := fun h => hku h.1
      rw [ite_eq_right hne, Int.mul_zero])]
    rw [ite_eq_left ⟨rfl, hjv⟩, Int.mul_one]
  · rw [ite_eq_right hjv]
    apply foldl_zero_val; intro k
    have hne : ¬(k = u ∧ j = v) := fun h => hjv h.2
    rw [ite_eq_right hne, Int.mul_zero]

private theorem matMul_elemE_left_elem {m : Nat} (u v : Fin m) (B : Mat m) (i j : Fin m) :
    matMul (elemE u v) B i j = if i = u then B v j else 0 := by
  dsimp only [matMul, elemE]
  by_cases hiu : i = u
  · rw [ite_eq_left hiu]
    rw [foldl_single_val m _ v (fun k hkv => by
      have hne : ¬(i = u ∧ k = v) := fun h => hkv h.2
      rw [ite_eq_right hne, Int.zero_mul])]
    rw [ite_eq_left ⟨hiu, rfl⟩, Int.one_mul]
  · rw [ite_eq_right hiu]
    apply foldl_zero_val; intro k
    have hne : ¬(i = u ∧ k = v) := fun h => hiu h.1
    rw [ite_eq_right hne, Int.zero_mul]

/-- Универсальная поэлементная формула коммутатора `[X, elemSym u v] i j`. -/
theorem matComm_elemSym_apply {m : Nat} (X : Mat m) (u v i j : Fin m) :
    matComm X (elemSym u v) i j =
      ((if j = v then X i u else 0) + (if j = u then X i v else 0)) -
      ((if i = u then X v j else 0) + (if i = v then X u j else 0)) := by
  dsimp only [matComm, matSub, elemSym]
  rw [matMul_add_right_elem, matMul_add_left_elem,
      matMul_elemE_right_elem, matMul_elemE_right_elem,
      matMul_elemE_left_elem, matMul_elemE_left_elem]

/-- Поэлементное значение `compressedQ F a i j`. -/
theorem compressedQ_apply {n : Nat} (F : Cochain2 n) (a : Fin n) (i j : WorkIdx n) :
    compressedQ F a i j =
      if ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1 then
        F (basisVec n a) (cubeIdxOfWork j) - F (cubeIdxOfWork j) (basisVec n a)
      else 0 := by
  dsimp only [compressedQ, matSub, compressedL, compressedR, basisVec, cubeIdxOfWork]
  rw [Nat.xor_comm (j.val + 1) (1 <<< a.val)]
  cases hbeq : (((1 <<< a.val) ^^^ (j.val + 1)) == i.val + 1)
  · have hne : ((1 <<< a.val) ^^^ (j.val + 1)) ≠ i.val + 1 := Nat.ne_of_beq_eq_false hbeq
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
        ite_eq_right hne, Int.sub_self]
  · have heq : ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1 := Nat.eq_of_beq_eq_true hbeq
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left heq]

-- === [TRANSPORT-BLOCK 6G-1 END] ===

-- === [TRANSPORT-BLOCK 6G-2 START: Поэлементный обратный мост elemSym -> elemSkew и шаг достижимости] ===

/-- **Поэлементный обратный мост на полюсе (`elemSym -> elemSkew`):**
    Если вершина `v` при сдвиге на `2^a` уходит в поглощающий полюс `{0, 2^n - 1}`,
    а на паре `(u, u')` разность `F(2^a, ·) - F(·, 2^a)` равна `c`,
    то `[compressedQ F a, elemSym u v] i j = (c • elemSkew u' v) i j`. -/
theorem comm_compressedQ_elemSym_pole_entry {n : Nat} (F : Cochain2 n) (a : Fin n)
    (u v u' : WorkIdx n) (c : Int)
    (hu_step : ((1 <<< a.val) ^^^ (u.val + 1)) = u'.val + 1)
    (hv_pole : ∀ w : WorkIdx n, ((1 <<< a.val) ^^^ (w.val + 1)) ≠ v.val + 1)
    (hQ_u : F (basisVec n a) (cubeIdxOfWork u) - F (cubeIdxOfWork u) (basisVec n a) = c)
    (hQ_u' : F (basisVec n a) (cubeIdxOfWork u') - F (cubeIdxOfWork u') (basisVec n a) = c)
    (i j : WorkIdx n) :
    matComm (compressedQ F a) (elemSym u v) i j = matSmul c (elemSkew u' v) i j := by
  have huv' : u' ≠ v := fun h => hv_pole u (by rw [hu_step, h])
  have hu'_step : ((1 <<< a.val) ^^^ (u'.val + 1)) = u.val + 1 := by
    rw [← hu_step, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hvp_i : ((1 <<< a.val) ^^^ (v.val + 1)) ≠ i.val + 1 := by
    intro h
    have hinv : ((1 <<< a.val) ^^^ (i.val + 1)) = v.val + 1 := by
      rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    exact hv_pole i hinv
  have hQ_iv : compressedQ F a i v = 0 := by
    rw [compressedQ_apply, ite_eq_right hvp_i]
  have hQ_vj : compressedQ F a v j = 0 := by
    rw [compressedQ_apply, ite_eq_right (hv_pole j)]
  rw [matComm_elemSym_apply, hQ_iv, hQ_vj]
  have hstep1_of : i = u' → ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1 := by
    intro hiu'; rw [hu_step, hiu']
  have hstep1_to : ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1 → i = u' := by
    intro hstep; refine Fin.ext ?_; rw [hu_step] at hstep; omega
  have hstep4_of : j = u' → ((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1 := by
    intro hju'; rw [hju', hu'_step]
  have hstep4_to : ((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1 → j = u' := by
    intro hstep; refine Fin.ext ?_
    have hinv : ((1 <<< a.val) ^^^ (u.val + 1)) = j.val + 1 := by
      rw [← hstep, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hu_step] at hinv; omega
  have hterm_ju : (if j = u then (0 : Int) else 0) = 0 := by
    by_cases h : j = u
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
  have hterm_iu : (if i = u then (0 : Int) else 0) = 0 := by
    by_cases h : i = u
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
  rw [hterm_ju, hterm_iu]
  dsimp only [matSmul, elemSkew, matSub, elemE]
  by_cases hjv : j = v
  · by_cases hiu' : i = u'
    · have hiv : i ≠ v := fun h => huv' (hiu'.symm.trans h)
      have hl1 : (if j = v then compressedQ F a i u else 0) = c := by
        rw [ite_eq_left hjv, compressedQ_apply, ite_eq_left (hstep1_of hiu'), hQ_u]
      have hl4 : (if i = v then compressedQ F a u j else 0) = 0 := ite_eq_right hiv
      have hr1 : (if i = u' ∧ j = v then (1 : Int) else 0) = 1 := ite_eq_left ⟨hiu', hjv⟩
      have hr2 : (if i = v ∧ j = u' then (1 : Int) else 0) = 0 := ite_eq_right (fun h => hiv h.1)
      rw [hl1, hl4, hr1, hr2]
      omega
    · have hnot1 : ¬(((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1) := fun h => hiu' (hstep1_to h)
      have hju' : j ≠ u' := fun h => huv' (hjv.symm.trans h).symm
      have hl1 : (if j = v then compressedQ F a i u else 0) = 0 := by
        rw [ite_eq_left hjv, compressedQ_apply, ite_eq_right hnot1]
      have hl4 : (if i = v then compressedQ F a u j else 0) = 0 := by
        by_cases hiv : i = v
        · rw [ite_eq_left hiv, compressedQ_apply, ite_eq_right (fun h => hju' (hstep4_to h))]
        · exact ite_eq_right hiv
      have hr1 : (if i = u' ∧ j = v then (1 : Int) else 0) = 0 := ite_eq_right (fun h => hiu' h.1)
      have hr2 : (if i = v ∧ j = u' then (1 : Int) else 0) = 0 := ite_eq_right (fun h => hju' h.2)
      rw [hl1, hl4, hr1, hr2]
      omega
  · by_cases hiv : i = v
    · by_cases hju' : j = u'
      · have hcube : cubeIdxOfWork j = cubeIdxOfWork u' := congrArg cubeIdxOfWork hju'
        have hl1 : (if j = v then compressedQ F a i u else 0) = 0 := ite_eq_right hjv
        have hl4 : (if i = v then compressedQ F a u j else 0) = c := by
          rw [ite_eq_left hiv, compressedQ_apply, ite_eq_left (hstep4_of hju'), hcube, hQ_u']
        have hr1 : (if i = u' ∧ j = v then (1 : Int) else 0) = 0 := ite_eq_right (fun h => hjv h.2)
        have hr2 : (if i = v ∧ j = u' then (1 : Int) else 0) = 1 := ite_eq_left ⟨hiv, hju'⟩
        rw [hl1, hl4, hr1, hr2]
        omega
      · have hnot4 : ¬(((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1) := fun h => hju' (hstep4_to h)
        have hl1 : (if j = v then compressedQ F a i u else 0) = 0 := ite_eq_right hjv
        have hl4 : (if i = v then compressedQ F a u j else 0) = 0 := by
          rw [ite_eq_left hiv, compressedQ_apply, ite_eq_right hnot4]
        have hr1 : (if i = u' ∧ j = v then (1 : Int) else 0) = 0 := ite_eq_right (fun h => hjv h.2)
        have hr2 : (if i = v ∧ j = u' then (1 : Int) else 0) = 0 := ite_eq_right (fun h => hju' h.2)
        rw [hl1, hl4, hr1, hr2]
        omega
    · have hl1 : (if j = v then compressedQ F a i u else 0) = 0 := ite_eq_right hjv
      have hl4 : (if i = v then compressedQ F a u j else 0) = 0 := ite_eq_right hiv
      have hr1 : (if i = u' ∧ j = v then (1 : Int) else 0) = 0 := ite_eq_right (fun h => hjv h.2)
      have hr2 : (if i = v ∧ j = u' then (1 : Int) else 0) = 0 := ite_eq_right (fun h => hiv h.1)
      rw [hl1, hl4, hr1, hr2]
      omega

/-- Готовый шаг конвертации `elemSym u v -> DyadicSkewReach u' v` при коэффициенте `c ∈ {2, -2}`:
    сбрасывает симметрический блок обратно в граф вращений через асимметрию `compressedQ F a`. -/
theorem dyadic_reach_of_sym_pole_step_two {n : Nat} (F : Cochain2 n) (a : Fin n)
    (u v u' : WorkIdx n) (c : Int) (hc : c = 2 ∨ c = -2)
    (hsym : DyadicLieSpan (CompressedGen F) (elemSym u v))
    (hu_step : ((1 <<< a.val) ^^^ (u.val + 1)) = u'.val + 1)
    (hv_pole : ∀ w : WorkIdx n, ((1 <<< a.val) ^^^ (w.val + 1)) ≠ v.val + 1)
    (hQ_u : F (basisVec n a) (cubeIdxOfWork u) - F (cubeIdxOfWork u) (basisVec n a) = c)
    (hQ_u' : F (basisVec n a) (cubeIdxOfWork u') - F (cubeIdxOfWork u') (basisVec n a) = c) :
    DyadicSkewReach (CompressedGen F) u' v := by
  refine ⟨0, ?_⟩
  have hq : DyadicLieSpan (CompressedGen F) (compressedQ F a) := by
    have heq : compressedQ F a =
        matAdd (compressedL F a) (matSmul (-1) (compressedR F a)) := by
      funext p q; dsimp only [compressedQ, matSub, matAdd, matSmul]; omega
    rw [heq]
    exact DyadicLieSpan.add
      (DyadicLieSpan.of_gen (CompressedGen.left a))
      (DyadicLieSpan.smul (-1) (DyadicLieSpan.of_gen (CompressedGen.right a)))
  have hcomm := DyadicLieSpan.comm hq hsym
  have heq_comm : matComm (compressedQ F a) (elemSym u v) = matSmul c (elemSkew u' v) := by
    funext p q
    exact comm_compressedQ_elemSym_pole_entry F a u v u' c hu_step hv_pole hQ_u hQ_u' p q
  rw [heq_comm] at hcomm
  have hunit : DyadicLieSpan (CompressedGen F) (elemSkew u' v) := by
    rcases hc with rfl | rfl
    · exact DyadicLieSpan.div2 hcomm
    · have hpos : matSmul (-1) (matSmul (-2) (elemSkew u' v)) = matSmul 2 (elemSkew u' v) := by
        funext p q; dsimp only [matSmul]; omega
      have h2 := DyadicLieSpan.smul (-1) hcomm
      rw [hpos] at h2
      exact DyadicLieSpan.div2 h2
  have hzero : matSmul (Int.ofNat (2 ^ 0)) (elemSkew u' v) = elemSkew u' v := by
    funext p q; dsimp only [matSmul]; change (1 : Int) * _ = _; omega
  rw [hzero]
  exact hunit

-- === [TRANSPORT-BLOCK 6G-2 END] ===

-- === [TRANSPORT-BLOCK 6G-2 END] ===

-- === [TRANSPORT-BLOCK 6H START: Перенос граничного ребра в сектор Картана при одинаковом знаке] ===

/-- Перенос граничного ребра вдоль полюса при сохранении знака коцепи `s` (`F(2^a, u+1) = s`, `F(2^a, u'+1) = s`):
    `[compressedL F a, elemSkew u v] = s • elemSym u' v`. -/
theorem comm_compressedL_elemSkew_pole_to_sym {n : Nat} (F : Cochain2 n) (a : Fin n)
    (u v u' : WorkIdx n) (s : Int)
    (hu_step : ((1 <<< a.val) ^^^ (u.val + 1)) = u'.val + 1)
    (hv_pole : ∀ w : WorkIdx n, ((1 <<< a.val) ^^^ (w.val + 1)) ≠ v.val + 1)
    (hF_u : F (basisVec n a) (cubeIdxOfWork u) = s)
    (hF_u' : F (basisVec n a) (cubeIdxOfWork u') = s) :
    matComm (compressedL F a) (elemSkew u v) = matSmul s (elemSym u' v) := by
  have huv' : u' ≠ v := fun h => hv_pole u (by rw [hu_step, h])
  have hu'_step : ((1 <<< a.val) ^^^ (u'.val + 1)) = u.val + 1 := by
    rw [← hu_step, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  funext i j
  change matMul (compressedL F a) (matSub (elemE u v) (elemE v u)) i j -
         matMul (matSub (elemE u v) (elemE v u)) (compressedL F a) i j =
         s * (elemE u' v i j + elemE v u' i j)
  have hlinL : ∀ (X Y : Mat (workDim n)),
      matMul (compressedL F a) (matSub X Y) i j =
        matMul (compressedL F a) X i j - matMul (compressedL F a) Y i j := by
    intro X Y; dsimp only [matMul, matSub]
    have hs : (fun acc k => acc + compressedL F a i k * (X k j - Y k j)) =
        (fun acc k => acc + (compressedL F a i k * X k j - compressedL F a i k * Y k j)) := by
      funext acc k; rw [Int.mul_sub]
    rw [hs, foldl_sub_elem]
  have hlinR : ∀ (X Y : Mat (workDim n)),
      matMul (matSub X Y) (compressedL F a) i j =
        matMul X (compressedL F a) i j - matMul Y (compressedL F a) i j := by
    intro X Y; dsimp only [matMul, matSub]
    have hs : (fun acc k => acc + (X i k - Y i k) * compressedL F a k j) =
        (fun acc k => acc + (X i k * compressedL F a k j - Y i k * compressedL F a k j)) := by
      funext acc k; rw [Int.sub_mul]
    rw [hs, foldl_sub_elem]
  rw [hlinL, hlinR,
      matMul_compressedL_elemE F a u v i j,
      matMul_compressedL_elemE F a v u i j,
      matMul_elemE_compressedL F a u v i j,
      matMul_elemE_compressedL F a v u i j]
  have hzero2 : ¬(j = u ∧ ((1 <<< a.val) ^^^ (v.val + 1)) = i.val + 1) := by
    intro h
    have hinv : ((1 <<< a.val) ^^^ (i.val + 1)) = v.val + 1 := by
      rw [← h.2, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    exact hv_pole i hinv
  have hzero3 : ¬(i = u ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = v.val + 1) :=
    fun h => hv_pole j h.2
  rw [ite_eq_right hzero2, ite_eq_right hzero3]
  have heq1 : (j = v ∧ ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1) ↔ (i = u' ∧ j = v) := by
    constructor
    · rintro ⟨hjv, hstep⟩
      refine ⟨Fin.ext ?_, hjv⟩
      rw [hu_step] at hstep; omega
    · rintro ⟨hiu', hjv⟩
      refine ⟨hjv, ?_⟩
      rw [hu_step, hiu']
  have heq4 : (i = v ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1) ↔ (i = v ∧ j = u') := by
    constructor
    · rintro ⟨hiv, hstep⟩
      refine ⟨hiv, Fin.ext ?_⟩
      have hinv : ((1 <<< a.val) ^^^ (u.val + 1)) = j.val + 1 := by
        rw [← hstep, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [hu_step] at hinv; omega
    · rintro ⟨hiv, hju'⟩
      refine ⟨hiv, ?_⟩
      rw [hju', hu'_step]
  dsimp only [elemE]
  by_cases h1 : i = u' ∧ j = v
  · have h1' : j = v ∧ ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1 := heq1.mpr h1
    have h4 : ¬(i = v ∧ j = u') := fun h => huv' (h.1.symm.trans h1.1).symm
    have h4' : ¬(i = v ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1) := fun h => h4 (heq4.mp h)
    rw [ite_eq_left h1', ite_eq_right h4', ite_eq_left h1, ite_eq_right h4, hF_u]
    simp
  · have h1' : ¬(j = v ∧ ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1) := fun h => h1 (heq1.mp h)
    rw [ite_eq_right h1', ite_eq_right h1]
    by_cases h4 : i = v ∧ j = u'
    · have h4' : i = v ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1 := heq4.mpr h4
      have hcube : cubeIdxOfWork j = cubeIdxOfWork u' := congrArg cubeIdxOfWork h4.2
      rw [ite_eq_left h4', ite_eq_left h4, hcube, hF_u']
      simp
    · have h4' : ¬(i = v ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1) := fun h => h4 (heq4.mp h)
      rw [ite_eq_right h4', ite_eq_right h4]
      simp

/-- Если есть ребро вращения `u ~ v` и при сдвиге вдоль полюса `v` коцепь равна `1` на обоих концах,
    то в замыкании `DyadicLieSpan` появляется симметрическое ребро `elemSym u' v`. -/
theorem dyadic_sym_of_reach_pole_one {n : Nat} (F : Cochain2 n) (a : Fin n)
    (u v u' : WorkIdx n)
    (hreach : DyadicSkewReach (CompressedGen F) u v)
    (hu_step : ((1 <<< a.val) ^^^ (u.val + 1)) = u'.val + 1)
    (hv_pole : ∀ w : WorkIdx n, ((1 <<< a.val) ^^^ (w.val + 1)) ≠ v.val + 1)
    (hF_u : F (basisVec n a) (cubeIdxOfWork u) = 1)
    (hF_u' : F (basisVec n a) (cubeIdxOfWork u') = 1) :
    DyadicLieSpan (CompressedGen F) (elemSym u' v) := by
  have hc := DyadicLieSpan.comm
    (DyadicLieSpan.of_gen (CompressedGen.left a))
    (dyadic_reach_implies_unit hreach)
  rw [comm_compressedL_elemSkew_pole_to_sym F a u v u' 1 hu_step hv_pole hF_u hF_u'] at hc
  have hpos : matSmul 1 (elemSym u' v) = elemSym u' v := by
    funext i j; dsimp only [matSmul]; omega
  rw [hpos] at hc
  exact hc

-- === [TRANSPORT-BLOCK 6H END] ===

-- === [TRANSPORT-BLOCK 6H END] ===

-- === [TRANSPORT-BLOCK 6I-1 START: Двухшаговый транспорт и мосты связности n = 4] ===

/-- Если в `DyadicLieSpan Gen` есть два смежных симметрических ребра `elemSym a b` и `elemSym b c`
    (`a, b, c` попарно различны), то в графе вращений возникает ребро `a ~ c`. -/
theorem dyadic_reach_of_two_sym {m : Nat} {Gen : Mat m → Prop}
    {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsym1 : DyadicLieSpan Gen (elemSym a b))
    (hsym2 : DyadicLieSpan Gen (elemSym b c)) :
    DyadicSkewReach Gen a c := by
  refine ⟨0, ?_⟩
  have hc := DyadicLieSpan.comm hsym1 hsym2
  rw [comm_elemSym_elemSym a b c hab hac hbc] at hc
  have hzero : matSmul (Int.ofNat (2 ^ 0)) (elemSkew a c) = elemSkew a c := by
    funext i j; dsimp only [matSmul]; change (1 : Int) * _ = _; omega
  rw [hzero]
  exact hc

/-- **Перенос симметрического ребра вдоль графа вращений:**
    если есть симметрический блок `elemSym a b` и вращение `b ~ c` (`a, b, c` различны),
    то в `DyadicLieSpan Gen` появляется `elemSym a c`. -/
theorem dyadic_sym_transport {m : Nat} {Gen : Mat m → Prop}
    {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsym : DyadicLieSpan Gen (elemSym a b))
    (hreach : DyadicSkewReach Gen b c) :
    DyadicLieSpan Gen (elemSym a c) := by
  have hc := DyadicLieSpan.comm hsym (dyadic_reach_implies_unit hreach)
  rw [comm_elemSym_elemSkew a b c hab hac hbc] at hc
  exact hc

/-- Вспомогательный шаг полюсного сдвига в сектор Картана для базы `n = 4`. -/
private theorem sym4_pole_step (a : Fin 4) (u v u' : WorkIdx 4)
    (hreach : DyadicSkewReach Gen4 u v)
    (hu_step : ((1 <<< a.val) ^^^ (u.val + 1)) = u'.val + 1 := by decide)
    (hv_pole : ∀ w : WorkIdx 4, ((1 <<< a.val) ^^^ (w.val + 1)) ≠ v.val + 1 := by decide)
    (hF_u : (@cubicCochain 4 (by decide)) (basisVec 4 a) (cubeIdxOfWork u) = 1 := by decide)
    (hF_u' : (@cubicCochain 4 (by decide)) (basisVec 4 a) (cubeIdxOfWork u') = 1 := by decide) :
    DyadicLieSpan Gen4 (elemSym u' v) :=
  dyadic_sym_of_reach_pole_one (@cubicCochain 4 (by decide)) a u v u' hreach hu_step hv_pole hF_u hF_u'

-- 1. Выход на полюс `3` (x = 4, полюс по a = 2) через `[L4 1, elemSym 12 5] = elemSkew 3 12`:
private theorem reach4_3_12 : DyadicSkewReach Gen4 (wIdx4 3) (wIdx4 12) := by
  refine ⟨0, ?_⟩
  have hc := DyadicLieSpan.comm (L4_in_span 1) elemSym4_12_5_in_span
  have hval : matComm (L4 1) (elemSym (wIdx4 12) (wIdx4 5)) =
      elemSkew (wIdx4 3) (wIdx4 12) := by
    funext i j; revert i j; decide
  rw [hval] at hc
  have hzero : matSmul (Int.ofNat (2 ^ 0)) (elemSkew (wIdx4 3) (wIdx4 12)) =
      elemSkew (wIdx4 3) (wIdx4 12) := by
    funext i j; dsimp only [matSmul]; change (1 : Int) * _ = _; omega
  rw [hzero]
  exact hc

-- 2. От `3 ~ 12` (a = 1, полюс v = 12): u = 3 -> u' = 5: получаем `elemSym 5 12`:
private theorem elemSym4_5_12_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 5) (wIdx4 12)) :=
  sym4_pole_step 1 (wIdx4 3) (wIdx4 12) (wIdx4 5) reach4_3_12

-- 3. Перенос `elemSym 5 12` по ребру `12 ~ 3` даёт `elemSym 5 3` (и `elemSym 3 5`):
private theorem elemSym4_3_5_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 3) (wIdx4 5)) := by
  have h53 := dyadic_sym_transport (by decide) (by decide) (by decide)
    elemSym4_5_12_in_span (dyadic_reach_symm reach4_3_12)
  rw [elemSym_symm]; exact h53

-- 4. Склейка `elemSym 3 5` и `elemSym 5 6` даёт ребро вращения `3 ~ 6`:
private theorem reach4_3_6 : DyadicSkewReach Gen4 (wIdx4 3) (wIdx4 6) :=
  dyadic_reach_of_two_sym (by decide) (by decide) (by decide)
    elemSym4_3_5_in_span elemSym4_5_6_in_span

-- === [TRANSPORT-BLOCK 6I-0A START: Абстрактная геометрия переноса и треугольного замыкания] ===

/-- Левосторонний перенос симметрического ребра вдоль графа вращений:
    если есть симметрический блок `elemSym a b` и вращение `a ~ c` (`a, b, c` попарно различны),
    то в `DyadicLieSpan Gen` появляется `elemSym c b`. -/
theorem dyadic_sym_transport_left {m : Nat} {Gen : Mat m → Prop}
    {a b c : Fin m} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c)
    (hsym : DyadicLieSpan Gen (elemSym a b))
    (hreach : DyadicSkewReach Gen a c) :
    DyadicLieSpan Gen (elemSym c b) := by
  have hba : DyadicLieSpan Gen (elemSym b a) := by
    rw [elemSym_symm]; exact hsym
  have hbc : DyadicLieSpan Gen (elemSym b c) :=
    dyadic_sym_transport hab.symm hcb.symm hac hba hreach
  rw [elemSym_symm]; exact hbc

/-- **Треугольное замыкание по смежному ребру `b ~ c`:**
    из двух смежных симметрических блоков `elemSym a b`, `elemSym b c`
    и ребра вращения `b ~ c` выводятся все недостающие связи треугольника:
    `a ~ c`, `a ~ b` и `elemSym a c` (без требования непустоты `Gen`). -/
theorem dyadic_triangle_closure_of_two_sym_and_reach {m : Nat} {Gen : Mat m → Prop}
    {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsym_ab : DyadicLieSpan Gen (elemSym a b))
    (hsym_bc : DyadicLieSpan Gen (elemSym b c))
    (hreach_bc : DyadicSkewReach Gen b c) :
    DyadicSkewReach Gen a c ∧
    DyadicSkewReach Gen a b ∧
    DyadicLieSpan Gen (elemSym a c) := by
  have hreach_ac : DyadicSkewReach Gen a c :=
    dyadic_reach_of_two_sym hab hac hbc hsym_ab hsym_bc
  have hsym_ac : DyadicLieSpan Gen (elemSym a c) :=
    dyadic_sym_transport hab hac hbc hsym_ab hreach_bc
  have hreach_ab : DyadicSkewReach Gen a b :=
    dyadic_reach_of_two_sym hac hab hbc.symm hsym_ac
      (by rw [elemSym_symm]; exact hsym_bc)
  exact ⟨hreach_ac, hreach_ab, hsym_ac⟩

/-- **Двойственное треугольное замыкание по корневому ребру `a ~ b`:**
    из двух смежных симметрических блоков `elemSym a b`, `elemSym b c`
    и корневого ребра вращения `a ~ b` выводятся все недостающие связи треугольника:
    `a ~ c`, `b ~ c` и `elemSym a c` (без требования непустоты `Gen`). -/
theorem dyadic_triangle_closure_of_two_sym_and_reach_ab {m : Nat} {Gen : Mat m → Prop}
    {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsym_ab : DyadicLieSpan Gen (elemSym a b))
    (hsym_bc : DyadicLieSpan Gen (elemSym b c))
    (hreach_ab : DyadicSkewReach Gen a b) :
    DyadicSkewReach Gen a c ∧
    DyadicSkewReach Gen b c ∧
    DyadicLieSpan Gen (elemSym a c) := by
  have hsym_cb : DyadicLieSpan Gen (elemSym c b) := by
    rw [elemSym_symm]; exact hsym_bc
  have hsym_ba : DyadicLieSpan Gen (elemSym b a) := by
    rw [elemSym_symm]; exact hsym_ab
  have hreach_ba : DyadicSkewReach Gen b a := dyadic_reach_symm hreach_ab
  have hcl := dyadic_triangle_closure_of_two_sym_and_reach
    hbc.symm hac.symm hab.symm hsym_cb hsym_ba hreach_ba
  refine ⟨dyadic_reach_symm hcl.1, dyadic_reach_symm hcl.2.1, ?_⟩
  rw [elemSym_symm]; exact hcl.2.2

-- === [TRANSPORT-BLOCK 6I-0A END] ===
-- === [TRANSPORT-BLOCK 6I-0B START: Символьный полюсный выход из сектора Картана в граф вращений] ===

/-- Перенос симметрического блока вдоль полюса при одинаковом знаке коцепи `s` (`F(2^a, u+1) = s`, `F(2^a, u'+1) = s`):
    `[compressedL F a, elemSym u v] = s • elemSkew u' v`. -/
theorem comm_compressedL_elemSym_pole_same {n : Nat} (F : Cochain2 n) (a : Fin n)
    (u v u' : WorkIdx n) (s : Int)
    (hu_step : ((1 <<< a.val) ^^^ (u.val + 1)) = u'.val + 1)
    (hv_pole : ∀ w : WorkIdx n, ((1 <<< a.val) ^^^ (w.val + 1)) ≠ v.val + 1)
    (hF_u : F (basisVec n a) (cubeIdxOfWork u) = s)
    (hF_u' : F (basisVec n a) (cubeIdxOfWork u') = s) :
    matComm (compressedL F a) (elemSym u v) = matSmul s (elemSkew u' v) := by
  have huv' : u' ≠ v := fun h => hv_pole u (by rw [hu_step, h])
  have hu'_step : ((1 <<< a.val) ^^^ (u'.val + 1)) = u.val + 1 := by
    rw [← hu_step, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  funext i j
  change matMul (compressedL F a) (matAdd (elemE u v) (elemE v u)) i j -
         matMul (matAdd (elemE u v) (elemE v u)) (compressedL F a) i j =
         s * (elemE u' v i j - elemE v u' i j)
  have hlinL : ∀ (X Y : Mat (workDim n)),
      matMul (compressedL F a) (matAdd X Y) i j =
        matMul (compressedL F a) X i j + matMul (compressedL F a) Y i j := by
    intro X Y; dsimp only [matMul, matAdd]
    have hs : (fun acc k => acc + compressedL F a i k * (X k j + Y k j)) =
        (fun acc k => acc + (compressedL F a i k * X k j + compressedL F a i k * Y k j)) := by
      funext acc k; rw [Int.mul_add]
    rw [hs, foldl_add_elem]
  have hlinR : ∀ (X Y : Mat (workDim n)),
      matMul (matAdd X Y) (compressedL F a) i j =
        matMul X (compressedL F a) i j + matMul Y (compressedL F a) i j := by
    intro X Y; dsimp only [matMul, matAdd]
    have hs : (fun acc k => acc + (X i k + Y i k) * compressedL F a k j) =
        (fun acc k => acc + (X i k * compressedL F a k j + Y i k * compressedL F a k j)) := by
      funext acc k; rw [Int.add_mul]
    rw [hs, foldl_add_elem]
  rw [hlinL, hlinR,
      matMul_compressedL_elemE F a u v i j,
      matMul_compressedL_elemE F a v u i j,
      matMul_elemE_compressedL F a u v i j,
      matMul_elemE_compressedL F a v u i j]
  have hzero2 : ¬(j = u ∧ ((1 <<< a.val) ^^^ (v.val + 1)) = i.val + 1) := by
    intro h
    have hinv : ((1 <<< a.val) ^^^ (i.val + 1)) = v.val + 1 := by
      rw [← h.2, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    exact hv_pole i hinv
  have hzero3 : ¬(i = u ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = v.val + 1) :=
    fun h => hv_pole j h.2
  rw [ite_eq_right hzero2, ite_eq_right hzero3]
  have heq1 : (j = v ∧ ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1) ↔ (i = u' ∧ j = v) := by
    constructor
    · rintro ⟨hjv, hstep⟩
      refine ⟨Fin.ext ?_, hjv⟩
      rw [hu_step] at hstep; omega
    · rintro ⟨hiu', hjv⟩
      refine ⟨hjv, ?_⟩
      rw [hu_step, hiu']
  have heq4 : (i = v ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1) ↔ (i = v ∧ j = u') := by
    constructor
    · rintro ⟨hiv, hstep⟩
      refine ⟨hiv, Fin.ext ?_⟩
      have hinv : ((1 <<< a.val) ^^^ (u.val + 1)) = j.val + 1 := by
        rw [← hstep, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [hu_step] at hinv; omega
    · rintro ⟨hiv, hju'⟩
      refine ⟨hiv, ?_⟩
      rw [hju', hu'_step]
  dsimp only [elemE]
  by_cases h1 : i = u' ∧ j = v
  · have h1' : j = v ∧ ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1 := heq1.mpr h1
    have h4 : ¬(i = v ∧ j = u') := fun h => huv' (h.1.symm.trans h1.1).symm
    have h4' : ¬(i = v ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1) := fun h => h4 (heq4.mp h)
    rw [ite_eq_left h1', ite_eq_right h4', ite_eq_left h1, ite_eq_right h4, hF_u]
    simp only [Int.add_zero, Int.sub_zero, Int.mul_one]
  · have h1' : ¬(j = v ∧ ((1 <<< a.val) ^^^ (u.val + 1)) = i.val + 1) := fun h => h1 (heq1.mp h)
    rw [ite_eq_right h1', ite_eq_right h1]
    by_cases h4 : i = v ∧ j = u'
    · have h4' : i = v ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1 := heq4.mpr h4
      have hcube : cubeIdxOfWork j = cubeIdxOfWork u' := congrArg cubeIdxOfWork h4.2
      rw [ite_eq_left h4', ite_eq_left h4, hcube, hF_u']
      simp only [Int.zero_add, Int.zero_sub, Int.mul_neg, Int.mul_one]
    · have h4' : ¬(i = v ∧ ((1 <<< a.val) ^^^ (j.val + 1)) = u.val + 1) := fun h => h4 (heq4.mp h)
      rw [ite_eq_right h4', ite_eq_right h4]
      omega

/-- **Символьный полюсный выход из сектора Картана (`elemSym u v -> DyadicSkewReach u' v`):**
    если в `DyadicLieSpan` есть симметрический блок `elemSym u v`, вершина `v` уходит в полюс по оси `a`,
    а коцепь на `(u, u')` сохраняет знак (`s` и `s` при `s ∈ {1, -1}`), то возникает ребро `u' ~ v`. -/
theorem dyadic_reach_of_sym_L_pole_same {n : Nat} (F : Cochain2 n) (a : Fin n)
    (u v u' : WorkIdx n) (s : Int) (hs : s = 1 ∨ s = -1)
    (hsym : DyadicLieSpan (CompressedGen F) (elemSym u v))
    (hu_step : ((1 <<< a.val) ^^^ (u.val + 1)) = u'.val + 1)
    (hv_pole : ∀ w : WorkIdx n, ((1 <<< a.val) ^^^ (w.val + 1)) ≠ v.val + 1)
    (hF_u : F (basisVec n a) (cubeIdxOfWork u) = s)
    (hF_u' : F (basisVec n a) (cubeIdxOfWork u') = s) :
    DyadicSkewReach (CompressedGen F) u' v := by
  refine ⟨0, ?_⟩
  have hc := DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.left a)) hsym
  rw [comm_compressedL_elemSym_pole_same F a u v u' s hu_step hv_pole hF_u hF_u'] at hc
  have hunit : DyadicLieSpan (CompressedGen F) (elemSkew u' v) := by
    rcases hs with rfl | rfl
    · have hpos : matSmul 1 (elemSkew u' v) = elemSkew u' v := by
        funext p q; dsimp only [matSmul]; omega
      rw [hpos] at hc; exact hc
    · have hneg : matSmul (-1) (matSmul (-1) (elemSkew u' v)) = elemSkew u' v := by
        funext p q; dsimp only [matSmul]; omega
      have h2 := DyadicLieSpan.smul (-1) hc
      rw [hneg] at h2; exact h2
  have hzero : matSmul (Int.ofNat (2 ^ 0)) (elemSkew u' v) = elemSkew u' v := by
    funext p q; dsimp only [matSmul]; change (1 : Int) * _ = _; omega
  rw [hzero]
  exact hunit

-- === [TRANSPORT-BLOCK 6I-2B START: Мост {1, 7} и выход на вершины 13 и 11 базы n = 4] ===

-- 1. Прямой мост 1 ~ 3 из elemSym 3 5 по оси a = 2 (v = 3 -> 0, u = 5 -> u' = 1, F ≡ 1):
private theorem reach4_1_3 : DyadicSkewReach Gen4 (wIdx4 1) (wIdx4 3) := by
  have h5_3 : DyadicLieSpan Gen4 (elemSym (wIdx4 5) (wIdx4 3)) := by
    rw [elemSym_symm]; exact elemSym4_3_5_in_span
  exact dyadic_reach_of_sym_L_pole_same (@cubicCochain 4 (by decide)) 2
    (wIdx4 5) (wIdx4 3) (wIdx4 1) 1 (Or.inl rfl)
    h5_3 (by decide) (by decide) (by decide) (by decide)

-- 2. Склейка моста с кластером {3, 6, 12}: ребро 1 ~ 12 и ребро 7 ~ 12:
private theorem reach4_1_12 : DyadicSkewReach Gen4 (wIdx4 1) (wIdx4 12) :=
  dyadic_reach_trans gen4_nonempty reach4_1_3 reach4_3_12

private theorem reach4_7_12 : DyadicSkewReach Gen4 (wIdx4 7) (wIdx4 12) :=
  dyadic_reach_trans gen4_nonempty (dyadic_reach_symm reach4_1_7) reach4_1_12

-- 3. Выход на вершину 13 (y = 14) из elemSym 5 6 по оси a = 3 (v = 6 -> ω = 15, u = 5 -> u' = 13, F ≡ 1):
private theorem reach4_13_6 : DyadicSkewReach Gen4 (wIdx4 13) (wIdx4 6) :=
  dyadic_reach_of_sym_L_pole_same (@cubicCochain 4 (by decide)) 3
    (wIdx4 5) (wIdx4 6) (wIdx4 13) 1 (Or.inl rfl)
    elemSym4_5_6_in_span (by decide) (by decide) (by decide) (by decide)

private theorem reach4_13_12 : DyadicSkewReach Gen4 (wIdx4 13) (wIdx4 12) :=
  dyadic_reach_trans gen4_nonempty reach4_13_6 (dyadic_reach_symm reach4_12_6)

-- 4. Симметрические блоки на вершинах 11 и 9:
private theorem elemSym4_11_12_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 11) (wIdx4 12)) :=
  sym4_pole_step 1 (wIdx4 13) (wIdx4 12) (wIdx4 11) reach4_13_12

private theorem elemSym4_9_1_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 9) (wIdx4 1)) :=
  sym4_pole_step 1 (wIdx4 7) (wIdx4 1) (wIdx4 9) (dyadic_reach_symm reach4_1_7)

private theorem elemSym4_9_7_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 9) (wIdx4 7)) :=
  dyadic_sym_transport (a := wIdx4 9) (b := wIdx4 1) (c := wIdx4 7)
    (by decide) (by decide) (by decide) elemSym4_9_1_in_span reach4_1_7

-- === [TRANSPORT-BLOCK 6I-2B END] ===
 -- === [TRANSPORT-BLOCK 7.1 START: Вложение слоёв W_n -> W_{n+1}] ===

private theorem two_pow_lt_two_pow_succ (n : Nat) : 2 ^ n < 2 ^ (n + 1) := by
  rw [Nat.pow_succ]; have hp := Nat.two_pow_pos n; omega

/-- Вложение нижнего полукуба `W_n → W_{n+1}` (`u ↦ u`). -/
def embedLower {n : Nat} (u : WorkIdx n) : WorkIdx (n + 1) :=
  ⟨u.val, by
    have hu := u.isLt; dsimp only [workDim] at hu ⊢
    have hp := two_pow_lt_two_pow_succ n; omega⟩

/-- Вложение верхнего полукуба `W_n → W_{n+1}` (`u ↦ u + 2^n`). -/
def embedUpper {n : Nat} (u : WorkIdx n) : WorkIdx (n + 1) :=
  ⟨u.val + 2 ^ n, by
    have hu := u.isLt; dsimp only [workDim] at hu ⊢
    have hp := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩

/-- Экваториальная вершина `x = 2^n - 1` (`index = 2^n - 2`) в `W_{n+1}` при `0 < n`. -/
def eqLowIdx (n : Nat) (hn : 0 < n) : WorkIdx (n + 1) :=
  ⟨2 ^ n - 2, by
    have hp : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    dsimp only [workDim]; rw [Nat.pow_succ]; omega⟩

/-- Экваториальная вершина `x = 2^n` (`index = 2^n - 1`) в `W_{n+1}` при `0 < n`. -/
def eqHighIdx (n : Nat) (hn : 0 < n) : WorkIdx (n + 1) :=
  ⟨2 ^ n - 1, by
    have hp : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    dsimp only [workDim]; rw [Nat.pow_succ]; omega⟩

theorem embedLower_ne_embedUpper {n : Nat} (u v : WorkIdx n) :
    embedLower u ≠ embedUpper v := by
  intro h; have hv := congrArg Fin.val h
  dsimp only [embedLower, embedUpper] at hv
  have hu := u.isLt; dsimp only [workDim] at hu; omega

-- === [TRANSPORT-BLOCK 7.1 END] ===
 
-- === [TRANSPORT-BLOCK 7.2 START: Побитовая локализация полукубов и редукция коцепи] ===

/-- Кубическая 2-коцепь `D_{0,1,2}` на произвольной размерности `n ≥ 4`. -/
def cubicCochainGe4 (n : Nat) : Cochain2 n :=
  fun x y =>
    let bit := (x.val &&& 1) &&& ((y.val >>> 1) &&& 1) &&& ((y.val >>> 2) &&& 1)
    if bit == 1 then -1 else 1

private theorem shiftLeft_lt_two_pow_of_lt {a n : Nat} (ha : a < n) : 1 <<< a < 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) ha

private theorem two_pow_add_of_lt {k n : Nat} (hkn : k < n) :
    ∃ d : Nat, 2 ^ n = 2 ^ k * (2 * 2 ^ d) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hkn
  refine ⟨d, ?_⟩
  rw [hd, Nat.add_assoc, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ d) 2]

/-- Разложение `y + 2^n = y ^^^ 2^n` при `y < 2^n`. -/
private theorem add_two_pow_eq_xor {n y : Nat} (hy : y < 2 ^ n) :
    y + 2 ^ n = y ^^^ 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  by_cases hkn : k < n
  · obtain ⟨d, hmul⟩ := two_pow_add_of_lt hkn
    have h2 : (2 ^ n).testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hmul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k),
          Nat.mul_mod_right]
      rfl
    have hdiv : (y + 2 ^ n) / 2 ^ k = 2 * 2 ^ d + y / 2 ^ k := by
      rw [Nat.add_comm, hmul, Nat.mul_add_div (Nat.two_pow_pos k)]
    have hmod : ((y + 2 ^ n) / 2 ^ k) % 2 = (y / 2 ^ k) % 2 := by
      rw [hdiv, Nat.mul_add_mod_self_left]
    rw [h2, Bool.xor_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hmod]
  · have hge : n ≤ k := by omega
    have hpow_le : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
    have hyk : y.testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]
      rfl
    rw [hyk, Bool.false_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.eq_or_lt_of_le hge with rfl | hlt
    · rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_self (Nat.two_pow_pos n),
          Nat.div_eq_of_lt hy, Nat.zero_add]
    · obtain ⟨d, hmul⟩ := two_pow_add_of_lt hlt
      have h2n_le : 2 ^ n + 2 ^ n ≤ 2 ^ k := by
        rw [← Nat.mul_two, hmul, ← Nat.mul_assoc]
        exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos d)
      have hpow_lt : 2 ^ n < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
      rw [Nat.div_eq_of_lt (by omega : y + 2 ^ n < 2 ^ k), Nat.div_eq_of_lt hpow_lt]

/-- При `a < n` и `y < 2^n` старший бит `2^n` коммутирует со сдвигом `2^a`. -/
theorem xor_add_two_pow_of_lt {a n y : Nat} (ha : a < n) (hy : y < 2 ^ n) :
    (1 <<< a) ^^^ (y + 2 ^ n) = ((1 <<< a) ^^^ y) + 2 ^ n := by
  have hea : 1 <<< a < 2 ^ n := shiftLeft_lt_two_pow_of_lt ha
  have hxor_lt : (1 <<< a) ^^^ y < 2 ^ n := Nat.xor_lt_two_pow hea hy
  rw [add_two_pow_eq_xor hy, add_two_pow_eq_xor hxor_lt, Nat.xor_assoc]

-- === [TRANSPORT-BLOCK 7.2 END] ===
-- === [TRANSPORT-BLOCK 7.3A START: Редукция коцепи D_{0,1,2} на полукубы] ===

private theorem shiftRight_add_two_pow_of_lt {s n : Nat} (hs : s < n) (y : Nat) :
    (y + 2 ^ n) >>> s = (y >>> s) + 2 ^ (n - s) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hs
  have hsub : n - s = d + 1 := by omega
  have hmul : 2 ^ n = 2 ^ s * 2 ^ (d + 1) := by
    rw [hd, Nat.add_assoc, Nat.pow_add]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hsub, Nat.add_comm y (2 ^ n),
      hmul, Nat.mul_add_div (Nat.two_pow_pos s), Nat.add_comm]

private theorem and_one_add_two_pow_succ (z d : Nat) :
    (z + 2 ^ (d + 1)) &&& 1 = z &&& 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_and]
  cases k with
  | zero =>
    rw [Nat.testBit_zero, Nat.testBit_zero]
    have h1 : decide ((1 : Nat) % 2 = 1) = true := by decide
    rw [h1, Bool.and_true, Bool.and_true]
    rw [Nat.add_comm z _, Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_add_mod_self_left,
        Nat.testBit_zero]
  | succ m =>
    have hlt : 1 < 2 ^ (m + 1) :=
      Nat.lt_of_lt_of_le (by decide : 1 < 2)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ m + 1))
    have h1 : (1 : Nat).testBit (m + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
      rfl
    rw [h1, Bool.and_false, Bool.and_false]

/-- Прямая редукция `cubicCochainGe4 (n + 1)` на верхнем полукубе к уровню `n` (`n ≥ 4`). -/
theorem cubicCochainGe4_upper_to_n {n : Nat} (hn : 4 ≤ n) (x y : Nat)
    (hx : x < 2 ^ n) (_hy : y < 2 ^ n) :
    cubicCochainGe4 (n + 1) ⟨x, Nat.lt_trans hx (two_pow_lt_two_pow_succ n)⟩
      ⟨y + 2 ^ n, by rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega⟩ =
    cubicCochainGe4 n ⟨x, hx⟩ ⟨y, _hy⟩ := by
  dsimp only [cubicCochainGe4]
  have hn1 : 1 < n := by omega
  have hn2 : 2 < n := by omega
  have hb1 : ((y + 2 ^ n) >>> 1) &&& 1 = (y >>> 1) &&& 1 := by
    rw [shiftRight_add_two_pow_of_lt hn1 y]
    have hsub1 : n - 1 = (n - 2) + 1 := by omega
    rw [hsub1]; exact and_one_add_two_pow_succ (y >>> 1) (n - 2)
  have hb2 : ((y + 2 ^ n) >>> 2) &&& 1 = (y >>> 2) &&& 1 := by
    rw [shiftRight_add_two_pow_of_lt hn2 y]
    have hsub2 : n - 2 = (n - 3) + 1 := by omega
    rw [hsub2]; exact and_one_add_two_pow_succ (y >>> 2) (n - 3)
  rw [hb1, hb2]

-- === [TRANSPORT-BLOCK 7.3A END] ===
-- === [TRANSPORT-BLOCK 7.3B START: Блочная редукция L_a, R_b на полукубах] ===

theorem compressedL_lower_eq {n : Nat} (a : Fin n) (i j : WorkIdx n) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (cubicCochainGe4 (n + 1)) a' (embedLower i) (embedLower j) =
      compressedL (cubicCochainGe4 n) a i j := by
  dsimp only [compressedL, embedLower, cubicCochainGe4]

theorem compressedR_lower_eq {n : Nat} (b : Fin n) (i j : WorkIdx n) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (cubicCochainGe4 (n + 1)) b' (embedLower i) (embedLower j) =
      compressedR (cubicCochainGe4 n) b i j := by
  dsimp only [compressedR, embedLower, cubicCochainGe4]

private theorem cubicCochainGe4_first_upper {n : Nat} (hn : 1 ≤ n) (x y : Nat)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    cubicCochainGe4 (n + 1)
      ⟨x + 2 ^ n, by rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega⟩
      ⟨y, Nat.lt_trans hy (two_pow_lt_two_pow_succ n)⟩ =
    cubicCochainGe4 n ⟨x, hx⟩ ⟨y, hy⟩ := by
  dsimp only [cubicCochainGe4]
  have hsub : n = (n - 1) + 1 := by omega
  have hb0 : (x + 2 ^ n) &&& 1 = x &&& 1 := by
    rw [hsub]; exact and_one_add_two_pow_succ x (n - 1)
  rw [hb0]

theorem compressedL_upper_eq {n : Nat} (hn : 4 ≤ n) (a : Fin n) (i j : WorkIdx n) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (cubicCochainGe4 (n + 1)) a' (embedUpper i) (embedUpper j) =
      compressedL (cubicCochainGe4 n) a i j := by
  intro a'
  dsimp only [compressedL, embedUpper]
  have hj : j.val + 1 < 2 ^ n := by have h := j.isLt; dsimp only [workDim] at h; omega
  have hea : 1 <<< a.val < 2 ^ n := shiftLeft_lt_two_pow_of_lt a.isLt
  have hadd : j.val + 2 ^ n + 1 = (j.val + 1) + 2 ^ n := by omega
  have hxor : (1 <<< a.val) ^^^ (j.val + 2 ^ n + 1) =
      ((1 <<< a.val) ^^^ (j.val + 1)) + 2 ^ n := by
    rw [hadd]; exact xor_add_two_pow_of_lt a.isLt hj
  by_cases hcond : ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1
  · have hcond' : ((1 <<< a'.val) ^^^ (j.val + 2 ^ n + 1)) = i.val + 2 ^ n + 1 := by
      dsimp only [a']; rw [hxor, hcond]; omega
    rw [ite_eq_left (beq_iff_eq.mpr hcond'), ite_eq_left (beq_iff_eq.mpr hcond)]
    have hidx : (⟨j.val + 2 ^ n + 1, by
        have h := j.isLt; dsimp only [workDim] at h
        have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ : CubeIdx (n + 1)) =
      ⟨(j.val + 1) + 2 ^ n, by rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega⟩ :=
      Fin.ext hadd
    rw [hidx]
    exact cubicCochainGe4_upper_to_n hn (1 <<< a.val) (j.val + 1) hea hj
  · have hcond' : ((1 <<< a'.val) ^^^ (j.val + 2 ^ n + 1)) ≠ i.val + 2 ^ n + 1 := by
      dsimp only [a']; rw [hxor]; omega
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hcond'),
        ite_eq_right (by rw [beq_iff_eq]; exact hcond)]

theorem compressedR_upper_eq {n : Nat} (hn : 4 ≤ n) (b : Fin n) (i j : WorkIdx n) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (cubicCochainGe4 (n + 1)) b' (embedUpper i) (embedUpper j) =
      compressedR (cubicCochainGe4 n) b i j := by
  intro b'
  dsimp only [compressedR, embedUpper]
  have hj : j.val + 1 < 2 ^ n := by have h := j.isLt; dsimp only [workDim] at h; omega
  have heb : 1 <<< b.val < 2 ^ n := shiftLeft_lt_two_pow_of_lt b.isLt
  have hadd : j.val + 2 ^ n + 1 = (j.val + 1) + 2 ^ n := by omega
  have hxor : (j.val + 2 ^ n + 1) ^^^ (1 <<< b.val) =
      ((j.val + 1) ^^^ (1 <<< b.val)) + 2 ^ n := by
    rw [Nat.xor_comm, hadd, xor_add_two_pow_of_lt b.isLt hj, Nat.xor_comm]
  by_cases hcond : ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1
  · have hcond' : ((j.val + 2 ^ n + 1) ^^^ (1 <<< b'.val)) = i.val + 2 ^ n + 1 := by
      dsimp only [b']; rw [hxor, hcond]; omega
    rw [ite_eq_left (beq_iff_eq.mpr hcond'), ite_eq_left (beq_iff_eq.mpr hcond)]
    have hidx : (⟨j.val + 2 ^ n + 1, by
        have h := j.isLt; dsimp only [workDim] at h
        have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ : CubeIdx (n + 1)) =
      ⟨(j.val + 1) + 2 ^ n, by rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega⟩ :=
      Fin.ext hadd
    rw [hidx]
    exact cubicCochainGe4_first_upper (by omega) (j.val + 1) (1 <<< b.val) hj heb
  · have hcond' : ((j.val + 2 ^ n + 1) ^^^ (1 <<< b'.val)) ≠ i.val + 2 ^ n + 1 := by
      dsimp only [b']; rw [hxor]; omega
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hcond'),
        ite_eq_right (by rw [beq_iff_eq]; exact hcond)]

-- === [TRANSPORT-BLOCK 7.3B END] ===
-- === [TRANSPORT-BLOCK 7.3C START: Изоляция нижнего полукуба от верхней половины] ===

private theorem xor_lt_two_pow_of_lt {a y n : Nat} (ha : a < n) (hy : y < 2 ^ n) :
    (1 <<< a) ^^^ y < 2 ^ n :=
  Nat.xor_lt_two_pow (shiftLeft_lt_two_pow_of_lt ha) hy

/-- Генераторы `L_a` (`a < n`) обнуляют переходы между `embedLower` и верхней половиной `q.val ≥ 2^n - 1`. -/
theorem compressedL_lower_upperHalf_zero {n : Nat} (a : Fin n) (i : WorkIdx n)
    (q : WorkIdx (n + 1)) (hq : 2 ^ n - 1 ≤ q.val) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (cubicCochainGe4 (n + 1)) a' (embedLower i) q = 0 ∧
    compressedL (cubicCochainGe4 (n + 1)) a' q (embedLower i) = 0 := by
  intro a'
  have hi := i.isLt; dsimp only [workDim] at hi
  refine ⟨?_, ?_⟩
  · dsimp only [compressedL, embedLower, a']
    apply ite_eq_right
    intro hbeq
    have heq := beq_iff_eq.mp hbeq
    have hxor_eq : q.val + 1 = (1 <<< a.val) ^^^ (i.val + 1) := by
      rw [← heq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have hlt := xor_lt_two_pow_of_lt a.isLt (by omega : i.val + 1 < 2 ^ n)
    omega
  · dsimp only [compressedL, embedLower, a']
    apply ite_eq_right
    intro hbeq
    have heq := beq_iff_eq.mp hbeq
    have hlt := xor_lt_two_pow_of_lt a.isLt (by omega : i.val + 1 < 2 ^ n)
    omega

/-- Генераторы `R_b` (`b < n`) обнуляют переходы между `embedLower` и верхней половиной `q.val ≥ 2^n - 1`. -/
theorem compressedR_lower_upperHalf_zero {n : Nat} (b : Fin n) (i : WorkIdx n)
    (q : WorkIdx (n + 1)) (hq : 2 ^ n - 1 ≤ q.val) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (cubicCochainGe4 (n + 1)) b' (embedLower i) q = 0 ∧
    compressedR (cubicCochainGe4 (n + 1)) b' q (embedLower i) = 0 := by
  intro b'
  have hi := i.isLt; dsimp only [workDim] at hi
  refine ⟨?_, ?_⟩
  · dsimp only [compressedR, embedLower, b']
    apply ite_eq_right
    intro hbeq
    have heq := beq_iff_eq.mp hbeq
    rw [Nat.xor_comm] at heq
    have hxor_eq : q.val + 1 = (1 <<< b.val) ^^^ (i.val + 1) := by
      rw [← heq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have hlt := xor_lt_two_pow_of_lt b.isLt (by omega : i.val + 1 < 2 ^ n)
    omega
  · dsimp only [compressedR, embedLower, b']
    apply ite_eq_right
    intro hbeq
    have heq := beq_iff_eq.mp hbeq
    rw [Nat.xor_comm] at heq
    have hlt := xor_lt_two_pow_of_lt b.isLt (by omega : i.val + 1 < 2 ^ n)
    omega

-- === [TRANSPORT-BLOCK 7.3C END] ===
-- === [TRANSPORT-BLOCK 7.3D START: Изоляция верхнего полукуба от нижней половины] ===

/-- Генераторы `L_a` (`a < n`) обнуляют переходы между `embedUpper` и нижней половиной `q.val ≤ 2^n - 2`. -/
theorem compressedL_upper_lowerHalf_zero {n : Nat} (a : Fin n) (i : WorkIdx n)
    (q : WorkIdx (n + 1)) (hq : q.val ≤ 2 ^ n - 2) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (cubicCochainGe4 (n + 1)) a' (embedUpper i) q = 0 ∧
    compressedL (cubicCochainGe4 (n + 1)) a' q (embedUpper i) = 0 := by
  intro a'
  have hi := i.isLt; dsimp only [workDim] at hi
  have hp : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by have := a.isLt; omega : 1 ≤ n)
  have hi_lt : i.val + 1 < 2 ^ n := by omega
  refine ⟨?_, ?_⟩
  · dsimp only [compressedL, embedUpper, a']
    apply ite_eq_right
    intro hbeq
    have heq := beq_iff_eq.mp hbeq
    have hlt := xor_lt_two_pow_of_lt a.isLt (by omega : q.val + 1 < 2 ^ n)
    omega
  · dsimp only [compressedL, embedUpper, a']
    apply ite_eq_right
    intro hbeq
    have heq := beq_iff_eq.mp hbeq
    have hadd : i.val + 2 ^ n + 1 = (i.val + 1) + 2 ^ n := by omega
    have hxor : (1 <<< a.val) ^^^ (i.val + 2 ^ n + 1) =
        ((1 <<< a.val) ^^^ (i.val + 1)) + 2 ^ n := by
      rw [hadd]; exact xor_add_two_pow_of_lt a.isLt hi_lt
    omega

/-- Генераторы `R_b` (`b < n`) обнуляют переходы между `embedUpper` и нижней половиной `q.val ≤ 2^n - 2`. -/
theorem compressedR_upper_lowerHalf_zero {n : Nat} (b : Fin n) (i : WorkIdx n)
    (q : WorkIdx (n + 1)) (hq : q.val ≤ 2 ^ n - 2) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (cubicCochainGe4 (n + 1)) b' (embedUpper i) q = 0 ∧
    compressedR (cubicCochainGe4 (n + 1)) b' q (embedUpper i) = 0 := by
  intro b'
  have hi := i.isLt; dsimp only [workDim] at hi
  have hp : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by have := b.isLt; omega : 1 ≤ n)
  have hi_lt : i.val + 1 < 2 ^ n := by omega
  refine ⟨?_, ?_⟩
  · dsimp only [compressedR, embedUpper, b']
    apply ite_eq_right
    intro hbeq
    have heq := beq_iff_eq.mp hbeq
    rw [Nat.xor_comm] at heq
    have hlt := xor_lt_two_pow_of_lt b.isLt (by omega : q.val + 1 < 2 ^ n)
    omega
  · dsimp only [compressedR, embedUpper, b']
    apply ite_eq_right
    intro hbeq
    have heq := beq_iff_eq.mp hbeq
    rw [Nat.xor_comm] at heq
    have hadd : i.val + 2 ^ n + 1 = (i.val + 1) + 2 ^ n := by omega
    have hxor : (1 <<< b.val) ^^^ (i.val + 2 ^ n + 1) =
        ((1 <<< b.val) ^^^ (i.val + 1)) + 2 ^ n := by
      rw [hadd]; exact xor_add_two_pow_of_lt b.isLt hi_lt
    omega

-- === [TRANSPORT-BLOCK 7.3D END] ===
-- === [TRANSPORT-BLOCK 7.4A START: Прямое блочное вложение матриц liftLower и liftUpper] ===

/-- Вложение матрицы уровня `n` в нижний полукуб `W_{n+1}` (`0 ≤ p, q < 2^n - 2`). -/
def liftLower {n : Nat} (M : Mat (workDim n)) : Mat (workDim (n + 1)) :=
  fun p q =>
    if hp : p.val < workDim n then
      if hq : q.val < workDim n then
        M ⟨p.val, hp⟩ ⟨q.val, hq⟩
      else 0
    else 0

/-- Вложение матрицы уровня `n` в верхний полукуб `W_{n+1}` (`2^n ≤ p, q < 2^{n+1} - 2`). -/
def liftUpper {n : Nat} (M : Mat (workDim n)) : Mat (workDim (n + 1)) :=
  fun p q =>
    if hp : 2 ^ n ≤ p.val then
      if hq : 2 ^ n ≤ q.val then
        M ⟨p.val - 2 ^ n, by
            have h := p.isLt; dsimp only [workDim] at h ⊢
            have hdim : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
            omega⟩
          ⟨q.val - 2 ^ n, by
            have h := q.isLt; dsimp only [workDim] at h ⊢
            have hdim : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
            omega⟩
      else 0
    else 0

theorem liftLower_elemSkew {n : Nat} (u v : WorkIdx n) :
    liftLower (elemSkew u v) = elemSkew (embedLower u) (embedLower v) := by
  funext p q
  dsimp only [liftLower, elemSkew, matSub, elemE, embedLower]
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · rw [dite_eq_left hp, dite_eq_left hq]
      simp only [Fin.ext_iff]
    · rw [dite_eq_left hp, dite_eq_right hq]
      have hqu : q ≠ embedLower u := fun h => hq (by rw [h]; exact u.isLt)
      have hqv : q ≠ embedLower v := fun h => hq (by rw [h]; exact v.isLt)
      dsimp only [embedLower] at hqu hqv
      rw [ite_eq_right (fun h => hqv h.2), ite_eq_right (fun h => hqu h.2), Int.sub_self]
  · rw [dite_eq_right hp]
    have hpu : p ≠ embedLower u := fun h => hp (by rw [h]; exact u.isLt)
    have hpv : p ≠ embedLower v := fun h => hp (by rw [h]; exact v.isLt)
    dsimp only [embedLower] at hpu hpv
    rw [ite_eq_right (fun h => hpu h.1), ite_eq_right (fun h => hpv h.1), Int.sub_self]

theorem liftUpper_elemSkew {n : Nat} (u v : WorkIdx n) :
    liftUpper (elemSkew u v) = elemSkew (embedUpper u) (embedUpper v) := by
  funext p q
  dsimp only [liftUpper, elemSkew, matSub, elemE, embedUpper]
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · rw [dite_eq_left hp, dite_eq_left hq]
      have h1 : (p.val - 2 ^ n = u.val ∧ q.val - 2 ^ n = v.val) ↔
          (p.val = u.val + 2 ^ n ∧ q.val = v.val + 2 ^ n) := by omega
      have h2 : (p.val - 2 ^ n = v.val ∧ q.val - 2 ^ n = u.val) ↔
          (p.val = v.val + 2 ^ n ∧ q.val = u.val + 2 ^ n) := by omega
      simp only [Fin.ext_iff, h1, h2]
    · rw [dite_eq_left hp, dite_eq_right hq]
      have hqu : q ≠ embedUpper u := fun h =>
        hq (by have hv := congrArg Fin.val h; dsimp [embedUpper] at hv; omega)
      have hqv : q ≠ embedUpper v := fun h =>
        hq (by have hv := congrArg Fin.val h; dsimp [embedUpper] at hv; omega)
      dsimp only [embedUpper] at hqu hqv
      rw [ite_eq_right (fun h => hqv h.2), ite_eq_right (fun h => hqu h.2), Int.sub_self]
  · rw [dite_eq_right hp]
    have hpu : p ≠ embedUpper u := fun h =>
      hp (by have hv := congrArg Fin.val h; dsimp [embedUpper] at hv; omega)
    have hpv : p ≠ embedUpper v := fun h =>
      hp (by have hv := congrArg Fin.val h; dsimp [embedUpper] at hv; omega)
    dsimp only [embedUpper] at hpu hpv
    rw [ite_eq_right (fun h => hpu h.1), ite_eq_right (fun h => hpv h.1), Int.sub_self]

-- === [TRANSPORT-BLOCK 7.4A END] ===

-- === [TRANSPORT-BLOCK 7.4B START: Линейность и редукция свёрток для liftLower и liftUpper] ===

theorem liftLower_add {n : Nat} (A B : Mat (workDim n)) :
    liftLower (matAdd A B) = matAdd (liftLower A) (liftLower B) := by
  funext p q
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · dsimp only [liftLower, matAdd]
      rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp,
          dite_eq_left hq, dite_eq_left hq, dite_eq_left hq]
    · dsimp only [liftLower, matAdd]
      rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp,
          dite_eq_right hq, dite_eq_right hq, dite_eq_right hq, Int.add_zero]
  · dsimp only [liftLower, matAdd]
    rw [dite_eq_right hp, dite_eq_right hp, dite_eq_right hp, Int.add_zero]

theorem liftLower_smul {n : Nat} (c : Int) (A : Mat (workDim n)) :
    liftLower (matSmul c A) = matSmul c (liftLower A) := by
  funext p q
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · dsimp only [liftLower, matSmul]
      rw [dite_eq_left hp, dite_eq_left hp,
          dite_eq_left hq, dite_eq_left hq]
    · dsimp only [liftLower, matSmul]
      rw [dite_eq_left hp, dite_eq_left hp,
          dite_eq_right hq, dite_eq_right hq, Int.mul_zero]
  · dsimp only [liftLower, matSmul]
    rw [dite_eq_right hp, dite_eq_right hp, Int.mul_zero]

theorem liftUpper_add {n : Nat} (A B : Mat (workDim n)) :
    liftUpper (matAdd A B) = matAdd (liftUpper A) (liftUpper B) := by
  funext p q
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · dsimp only [liftUpper, matAdd]
      rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp,
          dite_eq_left hq, dite_eq_left hq, dite_eq_left hq]
    · dsimp only [liftUpper, matAdd]
      rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp,
          dite_eq_right hq, dite_eq_right hq, dite_eq_right hq, Int.add_zero]
  · dsimp only [liftUpper, matAdd]
    rw [dite_eq_right hp, dite_eq_right hp, dite_eq_right hp, Int.add_zero]

theorem liftUpper_smul {n : Nat} (c : Int) (A : Mat (workDim n)) :
    liftUpper (matSmul c A) = matSmul c (liftUpper A) := by
  funext p q
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · dsimp only [liftUpper, matSmul]
      rw [dite_eq_left hp, dite_eq_left hp,
          dite_eq_left hq, dite_eq_left hq]
    · dsimp only [liftUpper, matSmul]
      rw [dite_eq_left hp, dite_eq_left hp,
          dite_eq_right hq, dite_eq_right hq, Int.mul_zero]
  · dsimp only [liftUpper, matSmul]
    rw [dite_eq_right hp, dite_eq_right hp, Int.mul_zero]

private theorem foldl_trunc_lower (n : Nat) (hn : 2 ≤ n) (g : WorkIdx (n + 1) → Int)
    (hz : ∀ k : WorkIdx (n + 1), ¬(k.val < workDim n) → g k = 0) :
    Fin.foldl (workDim (n + 1)) (fun acc k => acc + g k) 0 =
    Fin.foldl (workDim n) (fun acc k => acc + g (embedLower k)) 0 := by
  have hp4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hlt : workDim n < workDim (n + 1) := by
    dsimp only [workDim]; rw [Nat.pow_succ, Nat.mul_two]; omega
  have gen : ∀ (lim : Nat) (hl : lim ≤ workDim (n + 1)),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      if h : lim ≤ workDim n then
        Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + g (embedLower ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩)) 0
      else
        Fin.foldl (workDim n) (fun acc k => acc + g (embedLower k)) 0 := by
    intro lim; induction lim with
    | zero => intro _; rw [dite_eq_left (Nat.zero_le _)]; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      by_cases hsd : d + 1 ≤ workDim n
      · rw [dite_eq_left (Nat.le_of_succ_le hsd), dite_eq_left hsd, Fin.foldl_succ_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]; rfl
      · rw [dite_eq_right hsd, hz ⟨d, hl⟩ (by dsimp only; omega), Int.add_zero]
        by_cases hd : d ≤ workDim n
        · rw [dite_eq_left hd]
          have heq : d = workDim n := by omega
          have hfin : ∀ (m : Nat) (hm : m = workDim n),
              Fin.foldl m (fun acc (k : Fin m) => acc + g (embedLower ⟨k.val, hm ▸ k.isLt⟩)) 0 =
              Fin.foldl (workDim n) (fun acc k => acc + g (embedLower k)) 0 := by
            intro m hm; subst hm; rfl
          exact hfin d heq
        · rw [dite_eq_right hd]
  have h0 := gen (workDim (n + 1)) (Nat.le_refl _)
  rw [dite_eq_right (by omega : ¬(workDim (n + 1) ≤ workDim n))] at h0
  exact h0

-- === [TRANSPORT-BLOCK 7.4B END] ===
-- === [TRANSPORT-BLOCK 7.4C START: Свёртка верхнего полукуба и гомоморфизмы умножения] ===

private theorem foldl_shift_upper (n : Nat) (hn : 2 ≤ n) (g : WorkIdx (n + 1) → Int)
    (hz : ∀ k : WorkIdx (n + 1), ¬(2 ^ n ≤ k.val) → g k = 0) :
    Fin.foldl (workDim (n + 1)) (fun acc k => acc + g k) 0 =
    Fin.foldl (workDim n) (fun acc k => acc + g (embedUpper k)) 0 := by
  have hp4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hdim : workDim (n + 1) = 2 ^ n + workDim n := by
    dsimp only [workDim]; rw [Nat.pow_succ, Nat.mul_two]; omega
  have gen : ∀ (lim : Nat) (hl : lim ≤ workDim (n + 1)),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      if h : lim ≤ 2 ^ n then 0
      else
        Fin.foldl (lim - 2 ^ n) (fun acc (k : Fin (lim - 2 ^ n)) =>
          acc + g (embedUpper ⟨k.val, by omega⟩)) 0 := by
    intro lim; induction lim with
    | zero => intro _; rw [dite_eq_left (Nat.zero_le _)]; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      by_cases hsd : d + 1 ≤ 2 ^ n
      · rw [dite_eq_left (Nat.le_of_succ_le hsd), dite_eq_left hsd,
            hz ⟨d, hl⟩ (by dsimp only; omega), Int.zero_add]
      · rw [dite_eq_right hsd]
        by_cases hd : d ≤ 2 ^ n
        · rw [dite_eq_left hd, Int.zero_add]
          have heq1 : d + 1 - 2 ^ n = 1 := by omega
          have h1 : ∀ (m : Nat) (hm : m = 1) (hm2 : 2 ^ n + m ≤ workDim (n + 1)),
              Fin.foldl m (fun acc (k : Fin m) =>
                acc + g (embedUpper ⟨k.val, by omega⟩)) 0 = g ⟨d, hl⟩ := by
            intro m hm _; subst hm
            rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
            have hz0 : Fin.foldl 0 (fun acc (k : Fin 0) =>
                acc + g (embedUpper ⟨k.val, by omega⟩)) 0 = 0 := rfl
            have hidx : embedUpper ⟨0, by omega⟩ = ⟨d, hl⟩ := by
              apply Fin.ext; dsimp only [embedUpper]; omega
            rw [hz0, hidx, Int.zero_add]
          exact (h1 (d + 1 - 2 ^ n) heq1 (by omega)).symm
        · rw [dite_eq_right hd]
          have hsub : d + 1 - 2 ^ n = (d - 2 ^ n) + 1 := by omega
          have hstep : ∀ (m : Nat) (hm : m = (d - 2 ^ n) + 1) (hm2 : 2 ^ n + m ≤ workDim (n + 1)),
              Fin.foldl m (fun acc (k : Fin m) =>
                acc + g (embedUpper ⟨k.val, by omega⟩)) 0 =
              Fin.foldl (d - 2 ^ n) (fun acc (k : Fin (d - 2 ^ n)) =>
                acc + g (embedUpper ⟨k.val, by omega⟩)) 0 + g ⟨d, hl⟩ := by
            intro m hm _; subst hm
            rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
            have hidx : embedUpper ⟨d - 2 ^ n, by omega⟩ = ⟨d, hl⟩ := by
              apply Fin.ext; dsimp only [embedUpper]; omega
            rw [hidx]
          exact (hstep (d + 1 - 2 ^ n) hsub (by omega)).symm
  have h0 := gen (workDim (n + 1)) (Nat.le_refl _)
  have hnot : ¬(workDim (n + 1) ≤ 2 ^ n) := by
    dsimp only [workDim] at hdim ⊢; omega
  rw [dite_eq_right hnot] at h0
  have hfin : ∀ (m : Nat) (hm : m = workDim n),
      Fin.foldl m (fun acc (k : Fin m) =>
        acc + g (embedUpper ⟨k.val, hm ▸ k.isLt⟩)) 0 =
      Fin.foldl (workDim n) (fun acc k => acc + g (embedUpper k)) 0 := by
    intro m hm; subst hm; rfl
  exact h0.trans (hfin (workDim (n + 1) - 2 ^ n) (by dsimp only [workDim] at hdim ⊢; omega))

-- === [TRANSPORT-BLOCK 7.4C END] ===

  
-- === [TRANSPORT-BLOCK 7.4D START: Гомоморфизмы скобки Ли для liftLower и liftUpper] ===

private theorem foldl_add_zero (m : Nat) (g : Fin m → Int) (hz : ∀ k : Fin m, g k = 0) :
    Fin.foldl m (fun acc k => acc + g k) 0 = 0 := by
  induction m with
  | zero => rfl
  | succ d ih =>
    rw [Fin.foldl_succ_last, hz (Fin.last d), Int.add_zero]
    exact ih (fun k => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
             (fun k => hz ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)

theorem liftLower_sub {n : Nat} (A B : Mat (workDim n)) :
    liftLower (matSub A B) = matSub (liftLower A) (liftLower B) := by
  funext p q
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · dsimp only [liftLower, matSub]
      rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp,
          dite_eq_left hq, dite_eq_left hq, dite_eq_left hq]
    · dsimp only [liftLower, matSub]
      rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp,
          dite_eq_right hq, dite_eq_right hq, dite_eq_right hq, Int.sub_self]
  · dsimp only [liftLower, matSub]
    rw [dite_eq_right hp, dite_eq_right hp, dite_eq_right hp, Int.sub_self]

theorem liftUpper_sub {n : Nat} (A B : Mat (workDim n)) :
    liftUpper (matSub A B) = matSub (liftUpper A) (liftUpper B) := by
  funext p q
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · dsimp only [liftUpper, matSub]
      rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp,
          dite_eq_left hq, dite_eq_left hq, dite_eq_left hq]
    · dsimp only [liftUpper, matSub]
      rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp,
          dite_eq_right hq, dite_eq_right hq, dite_eq_right hq, Int.sub_self]
  · dsimp only [liftUpper, matSub]
    rw [dite_eq_right hp, dite_eq_right hp, dite_eq_right hp, Int.sub_self]

theorem liftLower_mul {n : Nat} (hn : 2 ≤ n) (A B : Mat (workDim n)) :
    liftLower (matMul A B) = matMul (liftLower A) (liftLower B) := by
  funext p q
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · dsimp only [liftLower, matMul]; rw [dite_eq_left hp, dite_eq_left hq]
      rw [foldl_trunc_lower n hn _ (fun k hk => by
        rw [dite_eq_right hk, Int.mul_zero])]
      congr 1; funext acc k
      have hk : (embedLower k).val < workDim n := k.isLt
      rw [dite_eq_left hp, dite_eq_left hk, dite_eq_left hk, dite_eq_left hq]
      dsimp only [embedLower]
    · dsimp only [liftLower, matMul]; rw [dite_eq_left hp, dite_eq_right hq]
      symm; exact foldl_add_zero (workDim (n + 1)) _ (fun k => by
        by_cases hk : k.val < workDim n
        · rw [dite_eq_left hk, dite_eq_right hq, Int.mul_zero]
        · rw [dite_eq_right hk, Int.mul_zero])
  · dsimp only [liftLower, matMul]; rw [dite_eq_right hp]
    symm; exact foldl_add_zero (workDim (n + 1)) _ (fun _ => by
      rw [dite_eq_right hp, Int.zero_mul])

theorem liftLower_comm {n : Nat} (hn : 2 ≤ n) (A B : Mat (workDim n)) :
    liftLower (matComm A B) = matComm (liftLower A) (liftLower B) := by
  dsimp only [matComm]
  rw [liftLower_sub, liftLower_mul hn A B, liftLower_mul hn B A]

theorem liftUpper_mul {n : Nat} (hn : 2 ≤ n) (A B : Mat (workDim n)) :
    liftUpper (matMul A B) = matMul (liftUpper A) (liftUpper B) := by
  funext p q
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · dsimp only [liftUpper, matMul]; rw [dite_eq_left hp, dite_eq_left hq]
      rw [foldl_shift_upper n hn _ (fun k hk => by
        rw [dite_eq_right hk, Int.mul_zero])]
      congr 1; funext acc k
      have hk : 2 ^ n ≤ (embedUpper k).val := Nat.le_add_left _ _
      rw [dite_eq_left hp, dite_eq_left hk, dite_eq_left hk, dite_eq_left hq]
      dsimp only [embedUpper]
      have hsub : (⟨k.val + 2 ^ n - 2 ^ n, by
          have := k.isLt; dsimp only [workDim] at *; omega⟩ : WorkIdx n) = k :=
        Fin.ext (Nat.add_sub_cancel k.val (2 ^ n))
      rw [hsub]
    · dsimp only [liftUpper, matMul]; rw [dite_eq_left hp, dite_eq_right hq]
      symm; exact foldl_add_zero (workDim (n + 1)) _ (fun k => by
        by_cases hk : 2 ^ n ≤ k.val
        · rw [dite_eq_left hk, dite_eq_right hq, Int.mul_zero]
        · rw [dite_eq_right hk, Int.mul_zero])
  · dsimp only [liftUpper, matMul]; rw [dite_eq_right hp]
    symm; exact foldl_add_zero (workDim (n + 1)) _ (fun _ => by
      rw [dite_eq_right hp, Int.zero_mul])

theorem liftUpper_comm {n : Nat} (hn : 2 ≤ n) (A B : Mat (workDim n)) :
    liftUpper (matComm A B) = matComm (liftUpper A) (liftUpper B) := by
  dsimp only [matComm]
  rw [liftUpper_sub, liftUpper_mul hn A B, liftUpper_mul hn B A]

-- === [TRANSPORT-BLOCK 7.4D END] ===
namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.7A START: Блочно-диагональная изоляция половин для L_{a'}, R_{b'}] ===

private theorem xor_shift_ne_of_half {a n p q : Nat} (ha : a < n)
    (hp : p ≤ 2 ^ n - 2) (hq : 2 ^ n - 1 ≤ q) :
    ((1 <<< a) ^^^ (q + 1)) ≠ p + 1 ∧ ((1 <<< a) ^^^ (p + 1)) ≠ q + 1 := by
  have ha1 : 1 ≤ n := by omega
  have hpow : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha1
  have hlt := xor_lt_two_pow_of_lt ha (by omega : p + 1 < 2 ^ n)
  refine ⟨fun heq => ?_, fun heq => by omega⟩
  have hinv : q + 1 = (1 <<< a) ^^^ (p + 1) := by
    rw [← heq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  omega

/-- При `a < n` генератор `L_{a'}` в `W_{n+1}` обнуляет переходы между нижней
    (`p.val ≤ 2^n - 2`) и верхней (`q.val ≥ 2^n - 1`) половинами. -/
theorem compressedL_half_isolated {n : Nat} (a : Fin n) (p q : WorkIdx (n + 1))
    (hp : p.val ≤ 2 ^ n - 2) (hq : 2 ^ n - 1 ≤ q.val) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (cubicCochainGe4 (n + 1)) a' p q = 0 ∧
    compressedL (cubicCochainGe4 (n + 1)) a' q p = 0 := by
  intro a'
  obtain ⟨hne1, hne2⟩ := xor_shift_ne_of_half a.isLt hp hq
  dsimp only [compressedL, a']
  exact ⟨ite_eq_right (fun h => hne1 (beq_iff_eq.mp h)),
         ite_eq_right (fun h => hne2 (beq_iff_eq.mp h))⟩

/-- При `b < n` генератор `R_{b'}` в `W_{n+1}` обнуляет переходы между нижней
    (`p.val ≤ 2^n - 2`) и верхней (`q.val ≥ 2^n - 1`) половинами. -/
theorem compressedR_half_isolated {n : Nat} (b : Fin n) (p q : WorkIdx (n + 1))
    (hp : p.val ≤ 2 ^ n - 2) (hq : 2 ^ n - 1 ≤ q.val) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (cubicCochainGe4 (n + 1)) b' p q = 0 ∧
    compressedR (cubicCochainGe4 (n + 1)) b' q p = 0 := by
  intro b'
  obtain ⟨hne1, hne2⟩ := xor_shift_ne_of_half b.isLt hp hq
  dsimp only [compressedR, b']
  exact ⟨ite_eq_right (fun h => hne1 ((Nat.xor_comm (1 <<< b.val) _).trans (beq_iff_eq.mp h))),
         ite_eq_right (fun h => hne2 ((Nat.xor_comm (1 <<< b.val) _).trans (beq_iff_eq.mp h)))⟩

-- === [TRANSPORT-BLOCK 7.7A END] ===

namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.7B START: Значение и сдвиг старшего генератора L_n] ===

private theorem cubicCochainGe4_top_bit_one {n : Nat} {hn : 1 ≤ n} (y : CubeIdx (n + 1)) :
    cubicCochainGe4 (n + 1) (basisVec (n + 1) ⟨n, Nat.lt_succ_self n⟩) y = 1 := by
  dsimp only [cubicCochainGe4, basisVec]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (by omega : 0 < n)
  have h1 : (1 <<< n) &&& 1 = 0 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, hd, Nat.add_comm 0]
    have h0 : 2 ^ (d + 1) = 0 + 2 ^ (d + 1) := (Nat.zero_add _).symm
    rw [h0, and_one_add_two_pow_succ 0 d]
    rfl
  have hzero : ((1 <<< n) &&& 1) &&& ((y.val >>> 1) &&& 1) &&& ((y.val >>> 2) &&& 1) = 0 := by
    rw [h1, Nat.zero_and, Nat.zero_and]
  rw [hzero]; rfl

/-- Поэлементное значение генератора `L_n` в размерности `n + 1` (`n ≥ 1`). -/
theorem compressedL_top_apply {n : Nat} {hn : 1 ≤ n} (p q : WorkIdx (n + 1)) :
    compressedL (cubicCochainGe4 (n + 1)) ⟨n, Nat.lt_succ_self n⟩ p q =
      if ((1 <<< n) ^^^ (q.val + 1)) = p.val + 1 then 1 else 0 := by
  dsimp only [compressedL]
  cases hbeq : (((1 <<< n) ^^^ (q.val + 1)) == p.val + 1)
  · have hne : ((1 <<< n) ^^^ (q.val + 1)) ≠ p.val + 1 := Nat.ne_of_beq_eq_false hbeq
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right hne]
  · have heq : ((1 <<< n) ^^^ (q.val + 1)) = p.val + 1 := Nat.eq_of_beq_eq_true hbeq
    rw [ite_eq_left (rfl : true = true), ite_eq_left heq]
    exact @cubicCochainGe4_top_bit_one n hn _

/-- Для любой вершины нижнего полукуба `u : WorkIdx n` сдвиг `L_n` переводит `embedLower u`
    ровно в `embedUpper u` (и обратно), не затрагивая экватор. -/
theorem top_xor_embedLower_eq_embedUpper {n : Nat} (u : WorkIdx n) :
    ((1 <<< n) ^^^ ((embedLower u).val + 1)) = (embedUpper u).val + 1 := by
  dsimp only [embedLower, embedUpper]
  have hu : u.val + 1 < 2 ^ n := by have h := u.isLt; dsimp only [workDim] at h; omega
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.xor_comm, ← add_two_pow_eq_xor hu]
  omega

-- === [TRANSPORT-BLOCK 7.7B END] ===

namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.7C START: Перекрёстный мост L_n между полукубами] ===

private theorem matMul_sub_right_elem {m : Nat} (A B C : Mat m) (i j : Fin m) :
    matMul A (matSub B C) i j = matMul A B i j - matMul A C i j := by
  dsimp only [matMul, matSub]
  have hs : (fun acc k => acc + A i k * (B k j - C k j)) =
      (fun acc k => acc + (A i k * B k j - A i k * C k j)) := by
    funext acc k; rw [Int.mul_sub]
  rw [hs, foldl_sub_elem]

private theorem matMul_sub_left_elem {m : Nat} (A B C : Mat m) (i j : Fin m) :
    matMul (matSub A B) C i j = matMul A C i j - matMul B C i j := by
  dsimp only [matMul, matSub]
  have hs : (fun acc k => acc + (A i k - B i k) * C k j) =
      (fun acc k => acc + (A i k * C k j - B i k * C k j)) := by
    funext acc k; rw [Int.sub_mul]
  rw [hs, foldl_sub_elem]

/-- Универсальная поэлементная формула коммутатора `[X, elemSkew u v] i j`. -/
theorem matComm_elemSkew_apply {m : Nat} (X : Mat m) (u v i j : Fin m) :
    matComm X (elemSkew u v) i j =
      ((if j = v then X i u else 0) - (if j = u then X i v else 0)) -
      ((if i = u then X v j else 0) - (if i = v then X u j else 0)) := by
  dsimp only [matComm, matSub, elemSkew]
  rw [matMul_sub_right_elem, matMul_sub_left_elem,
      matMul_elemE_right_elem, matMul_elemE_right_elem,
      matMul_elemE_left_elem, matMul_elemE_left_elem]

private theorem top_xor_eq_embedUpper_iff {n : Nat} (u : WorkIdx n) (q : WorkIdx (n + 1)) :
    ((1 <<< n) ^^^ (q.val + 1)) = (embedLower u).val + 1 ↔ q = embedUpper u := by
  have hsu := top_xor_embedLower_eq_embedUpper u
  constructor
  · intro h
    have hinv : q.val + 1 = (1 <<< n) ^^^ ((embedLower u).val + 1) := by
      rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hsu] at hinv
    exact Fin.ext (by omega)
  · intro h
    rw [h, ← hsu, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem topL_apply_embedLower_right {n : Nat} {hn : 1 ≤ n}
    (p : WorkIdx (n + 1)) (u : WorkIdx n) :
    compressedL (cubicCochainGe4 (n + 1)) ⟨n, Nat.lt_succ_self n⟩ p (embedLower u) =
      if p = embedUpper u then 1 else 0 := by
  rw [@compressedL_top_apply n hn, top_xor_embedLower_eq_embedUpper u]
  by_cases hp : p = embedUpper u
  · rw [ite_eq_left (by rw [hp]), ite_eq_left hp]
  · rw [ite_eq_right (fun hx => hp (Fin.ext (by omega))), ite_eq_right hp]

private theorem topL_apply_embedLower_left {n : Nat} {hn : 1 ≤ n}
    (u : WorkIdx n) (q : WorkIdx (n + 1)) :
    compressedL (cubicCochainGe4 (n + 1)) ⟨n, Nat.lt_succ_self n⟩ (embedLower u) q =
      if q = embedUpper u then 1 else 0 := by
  rw [@compressedL_top_apply n hn]
  by_cases hq : q = embedUpper u
  · rw [ite_eq_left ((top_xor_eq_embedUpper_iff u q).mpr hq), ite_eq_left hq]
  · rw [ite_eq_right (fun hx => hq ((top_xor_eq_embedUpper_iff u q).mp hx)), ite_eq_right hq]

private theorem ite_eq_and_elemE {m : Nat} (x y a b : Fin m) :
    (if y = b then (if x = a then (1 : Int) else 0) else 0) = elemE a b x y := by
  dsimp only [elemE]
  by_cases hy : y = b
  · rw [ite_eq_left hy]
    by_cases hx : x = a
    · rw [ite_eq_left hx, ite_eq_left ⟨hx, hy⟩]
    · rw [ite_eq_right hx, ite_eq_right (fun h : x = a ∧ y = b => hx h.1)]
  · rw [ite_eq_right hy, ite_eq_right (fun h : x = a ∧ y = b => hy h.2)]

private theorem elemE_transpose {m : Nat} (a b x y : Fin m) :
    elemE a b y x = elemE b a x y := by
  dsimp only [elemE]
  by_cases h : y = a ∧ x = b
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' : x = b ∧ y = a => h ⟨h'.2, h'.1⟩)]

/-- Точный коммутатор `[L_n, elemSkew (Low u) (Low v)]`:
    даёт разность симметрических перекрёстных мостов `elemSym (High u) (Low v) - elemSym (Low u) (High v)`. -/
theorem comm_topL_elemSkew_lower {n : Nat} {hn : 1 ≤ n} (u v : WorkIdx n) :
    matComm (compressedL (cubicCochainGe4 (n + 1)) ⟨n, Nat.lt_succ_self n⟩)
      (elemSkew (embedLower u) (embedLower v)) =
    matSub (elemSym (embedUpper u) (embedLower v))
           (elemSym (embedLower u) (embedUpper v)) := by
  funext p q
  rw [matComm_elemSkew_apply,
      @topL_apply_embedLower_right n hn p u,
      @topL_apply_embedLower_right n hn p v,
      @topL_apply_embedLower_left n hn v q,
      @topL_apply_embedLower_left n hn u q,
      ite_eq_and_elemE p q (embedUpper u) (embedLower v),
      ite_eq_and_elemE p q (embedUpper v) (embedLower u),
      ite_eq_and_elemE q p (embedUpper v) (embedLower u),
      ite_eq_and_elemE q p (embedUpper u) (embedLower v),
      elemE_transpose (embedUpper v) (embedLower u) p q,
      elemE_transpose (embedUpper u) (embedLower v) p q]
  dsimp only [elemSym, matAdd, matSub]
  omega

-- === [TRANSPORT-BLOCK 7.7C END] ===

namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.7D START: Выделение чистого ребра вращения Low ↔ High] ===

private theorem matMul_add_right_elem {m : Nat} (A B C : Mat m) (i j : Fin m) :
    matMul A (matAdd B C) i j = matMul A B i j + matMul A C i j := by
  dsimp only [matMul, matAdd]
  have hs : (fun acc k => acc + A i k * (B k j + C k j)) =
      (fun acc k => acc + (A i k * B k j + A i k * C k j)) := by
    funext acc k; rw [Int.mul_add]
  rw [hs, foldl_add_elem]

private theorem matMul_add_left_elem {m : Nat} (A B C : Mat m) (i j : Fin m) :
    matMul (matAdd A B) C i j = matMul A C i j + matMul B C i j := by
  dsimp only [matMul, matAdd]
  have hs : (fun acc k => acc + (A i k + B i k) * C k j) =
      (fun acc k => acc + (A i k * C k j + B i k * C k j)) := by
    funext acc k; rw [Int.add_mul]
  rw [hs, foldl_add_elem]

private theorem matComm_sub_right_elem {m : Nat} (A B C : Mat m) (i j : Fin m) :
    matComm A (matSub B C) i j = matComm A B i j - matComm A C i j := by
  dsimp only [matComm, matSub]
  rw [matMul_sub_right_elem, matMul_sub_left_elem]
  omega

/-- Поэлементная формула коммутатора `[elemSym a b, elemE c c] p q`. -/
theorem matComm_elemSym_diag_apply {m : Nat} (a b c p q : Fin m) :
    matComm (elemSym a b) (elemE c c) p q =
      (if q = c then (if p = a ∧ c = b then (1 : Int) else 0) +
                     (if p = b ∧ c = a then 1 else 0) else 0) -
      (if p = c then (if c = a ∧ q = b then (1 : Int) else 0) +
                     (if c = b ∧ q = a then 1 else 0) else 0) := by
  dsimp only [matComm, matSub, elemSym, matAdd]
  rw [matMul_add_left_elem, matMul_add_right_elem,
      matMul_elemE_right_elem, matMul_elemE_right_elem,
      matMul_elemE_left_elem, matMul_elemE_left_elem]
  dsimp only [elemE]
  omega

/-- Если `c ≠ a` и `c ≠ b`, то `[elemSym a b, elemE c c] p q = 0`. -/
theorem matComm_elemSym_diag_zero {m : Nat} (a b c p q : Fin m)
    (hca : c ≠ a) (hcb : c ≠ b) :
    matComm (elemSym a b) (elemE c c) p q = 0 := by
  rw [matComm_elemSym_diag_apply]
  have hz1 : (if q = c then (if p = a ∧ c = b then (1 : Int) else 0) +
                            (if p = b ∧ c = a then 1 else 0) else 0) = 0 := by
    by_cases hq : q = c
    · rw [ite_eq_left hq,
          ite_eq_right (fun h : p = a ∧ c = b => hcb h.2),
          ite_eq_right (fun h : p = b ∧ c = a => hca h.2)]
      omega
    · rw [ite_eq_right hq]
  have hz2 : (if p = c then (if c = a ∧ q = b then (1 : Int) else 0) +
                            (if c = b ∧ q = a then 1 else 0) else 0) = 0 := by
    by_cases hp : p = c
    · rw [ite_eq_left hp,
          ite_eq_right (fun h : c = a ∧ q = b => hca h.1),
          ite_eq_right (fun h : c = b ∧ q = a => hcb h.1)]
      omega
    · rw [ite_eq_right hp]
  rw [hz1, hz2]; omega

/-- Если `x`, `b`, `c` попарно различны, то `[elemSym x b, elemDiag b c] = elemSkew x b`. -/
theorem matComm_elemSym_elemDiag_single {m : Nat} (x b c : Fin m)
    (hxb : x ≠ b) (hxc : x ≠ c) (hbc : b ≠ c) :
    matComm (elemSym x b) (elemDiag b c) = elemSkew x b := by
  dsimp only [elemDiag]
  funext p q
  rw [matComm_sub_right_elem,
      matComm_elemSym_diag_zero x b c p q (Ne.symm hxc) (Ne.symm hbc),
      matComm_elemSym_diag_apply]
  have h1 : (if q = b then (if p = x ∧ b = b then (1 : Int) else 0) +
                           (if p = b ∧ b = x then 1 else 0) else 0) = elemE x b p q := by
    dsimp only [elemE]
    by_cases hq : q = b
    · rw [ite_eq_left hq, ite_eq_right (fun h : p = b ∧ b = x => hxb h.2.symm)]
      by_cases hp : p = x
      · have h1a : (if p = x ∧ b = b then (1 : Int) else 0) = 1 :=
          ite_eq_left (And.intro hp (rfl : b = b))
        have h1b : (if p = x ∧ q = b then (1 : Int) else 0) = 1 :=
          ite_eq_left (And.intro hp hq)
        rw [h1a, h1b]; omega
      · rw [ite_eq_right (fun h : p = x ∧ b = b => hp h.1),
            ite_eq_right (fun h : p = x ∧ q = b => hp h.1)]; omega
    · rw [ite_eq_right hq, ite_eq_right (fun h : p = x ∧ q = b => hq h.2)]
  have h2 : (if p = b then (if b = x ∧ q = b then (1 : Int) else 0) +
                           (if b = b ∧ q = x then 1 else 0) else 0) = elemE b x p q := by
    dsimp only [elemE]
    by_cases hp : p = b
    · rw [ite_eq_left hp, ite_eq_right (fun h : b = x ∧ q = b => hxb h.1.symm)]
      by_cases hq : q = x
      · have h2a : (if b = b ∧ q = x then (1 : Int) else 0) = 1 :=
          ite_eq_left (And.intro (rfl : b = b) hq)
        have h2b : (if p = b ∧ q = x then (1 : Int) else 0) = 1 :=
          ite_eq_left (And.intro hp hq)
        rw [h2a, h2b]; omega
      · rw [ite_eq_right (fun h : b = b ∧ q = x => hq h.2),
            ite_eq_right (fun h : p = b ∧ q = x => hq h.2)]; omega
    · rw [ite_eq_right hp, ite_eq_right (fun h : p = b ∧ q = x => hp h.1)]
  rw [h1, h2]
  dsimp only [elemSkew, matSub]
  omega

/-- Если `a`, `x`, `b`, `c` попарно различны, то `[elemSym a x, elemDiag b c] = 0`. -/
theorem matComm_elemSym_elemDiag_disjoint {m : Nat} (a x b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hxb : x ≠ b) (hxc : x ≠ c) :
    matComm (elemSym a x) (elemDiag b c) = fun _ _ => 0 := by
  dsimp only [elemDiag]
  funext p q
  rw [matComm_sub_right_elem,
      matComm_elemSym_diag_zero a x b p q (Ne.symm hab) (Ne.symm hxb),
      matComm_elemSym_diag_zero a x c p q (Ne.symm hac) (Ne.symm hxc)]
  omega

-- === [TRANSPORT-BLOCK 7.7D END] ===

namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.7E START: Чистое ребро вращения Low ↔ High] ===

private theorem matComm_sub_left {m : Nat} (A B C : Mat m) :
    matComm (matSub A B) C = matSub (matComm A C) (matComm B C) := by
  funext p q
  dsimp only [matComm, matSub]
  rw [matMul_sub_left_elem, matMul_sub_right_elem]
  omega

private theorem matSub_zero_right {m : Nat} (A : Mat m) :
    matSub A (fun _ _ => 0) = A := by
  funext p q
  dsimp only [matSub]
  omega

theorem embedLower_ne_embedUpper {n : Nat} (u v : WorkIdx n) :
    embedLower u ≠ embedUpper v := by
  intro h
  have hv : (embedLower u).val = (embedUpper v).val := congrArg Fin.val h
  dsimp only [embedLower, embedUpper] at hv
  have hu := u.isLt
  dsimp only [workDim] at hu
  omega

theorem embedLower_inj {n : Nat} {u v : WorkIdx n}
    (h : embedLower u = embedLower v) : u = v := by
  have hv : (embedLower u).val = (embedLower v).val := congrArg Fin.val h
  dsimp only [embedLower] at hv
  exact Fin.ext hv

/-- Если для трёх попарно различных вершин `u, v, w : WorkIdx n` нижнего полукуба
    в оболочке `DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1)))` лежат
    `elemSkew (Low u) (Low v)` и `elemDiag (Low v) (Low w)`, то порождается чистое
    перекрёстное ребро `elemSkew (High u) (Low v)`. -/
theorem bridge_skew_upper_lower {n : Nat} {hn : 4 ≤ n} (u v w : WorkIdx n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hskew_uv : DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1)))
      (elemSkew (embedLower u) (embedLower v)))
    (hdiag_vw : DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1)))
      (elemDiag (embedLower v) (embedLower w))) :
    DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1)))
      (elemSkew (embedUpper u) (embedLower v)) := by
  have hn1 : 1 ≤ n := by omega
  have htop : DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1)))
      (compressedL (cubicCochainGe4 (n + 1)) ⟨n, Nat.lt_succ_self n⟩) :=
    DyadicLieSpan.of_gen (CompressedGen.left ⟨n, Nat.lt_succ_self n⟩)
  have hbridge := DyadicLieSpan.comm htop hskew_uv
  rw [@comm_topL_elemSkew_lower n hn1 u v] at hbridge
  have hres := DyadicLieSpan.comm hbridge hdiag_vw
  rw [matComm_sub_left,
      matComm_elemSym_elemDiag_single
        (embedUpper u) (embedLower v) (embedLower w)
        (Ne.symm (embedLower_ne_embedUpper v u))
        (Ne.symm (embedLower_ne_embedUpper w u))
        (fun h => hvw (embedLower_inj h)),
      matComm_elemSym_elemDiag_disjoint
        (embedLower u) (embedUpper v) (embedLower v) (embedLower w)
        (fun h => huv (embedLower_inj h))
        (fun h => huw (embedLower_inj h))
        (Ne.symm (embedLower_ne_embedUpper v v))
        (Ne.symm (embedLower_ne_embedUpper w v)),
      matSub_zero_right] at hres
  exact hres

-- === [TRANSPORT-BLOCK 7.7E END] ===

namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.8A START: Экваториальные переходы генератора L_0] ===

private theorem two_mul_add_one_div_pow_succ (x m : Nat) :
    (2 * x + 1) / 2 ^ (m + 1) = (2 * x) / 2 ^ (m + 1) := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [Nat.pow_succ, Nat.mul_comm]
  generalize hB : 2 ^ m = B
  rw [hB] at hp
  generalize hM : 2 ^ (m + 1) = M
  rw [hM] at hp
  have hpos : 0 < M := by rw [← hM]; exact Nat.two_pow_pos (m + 1)
  have hdiv_eq := Nat.div_add_mod (2 * x) M
  have hlt := Nat.mod_lt (2 * x) hpos
  generalize hr : (2 * x) % M = r at hdiv_eq hlt ⊢
  generalize hq : (2 * x) / M = q at hdiv_eq ⊢
  have hmod_even : r % 2 = 0 := by
    have h1 := hdiv_eq
    rw [hp, Nat.mul_assoc] at h1
    omega
  have hmod_lt : r + 1 < M := by
    omega
  have hsum : 2 * x + 1 = (r + 1) + M * q := by
    omega
  rw [hsum, Nat.add_mul_div_left (r + 1) q hpos, Nat.div_eq_of_lt hmod_lt, Nat.zero_add]

/-- Сдвиг на `1` (`a = 0`) переводит `2^n - 1` (`eqLowIdx`) в `2^n - 2` (`lastLowIdx`). -/
theorem one_xor_two_pow_sub_one {n : Nat} (hn : 2 ≤ n) :
    (1 <<< 0) ^^^ (2 ^ n - 1) = 2 ^ n - 2 := by
  have hpow : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hsum : (2 ^ n - 2) ^^^ 1 = (2 ^ n - 2) + 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_xor]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (by omega : 1 < n)
    have hev : 2 ^ n - 2 = 2 * (2 ^ (d + 1) - 1) := by
      rw [hd, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm (2 ^ (d + 1)) 2]
      have hd_pos : 1 ≤ 2 ^ (d + 1) := Nat.two_pow_pos (d + 1)
      omega
    cases k with
    | zero =>
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero,
          Nat.div_one, Nat.div_one, Nat.div_one, hev]
      have hm0 : (2 * (2 ^ (d + 1) - 1)) % 2 = 0 := Nat.mul_mod_right 2 _
      have hm1 : (2 * (2 ^ (d + 1) - 1) + 1) % 2 = 1 := by omega
      have h1 : (1 : Nat) % 2 = 1 := rfl
      rw [decide_eq_false (by omega : ¬((2 * (2 ^ (d + 1) - 1)) % 2 = 1)),
          decide_eq_true h1, decide_eq_true hm1]
      rfl
    | succ m =>
      have hlt : 1 < 2 ^ (m + 1) :=
        Nat.lt_of_lt_of_le (by decide : 1 < 2)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ m + 1))
      have h1m : (1 : Nat).testBit (m + 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
      rw [h1m, Bool.xor_false, hev,
          Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          two_mul_add_one_div_pow_succ]
  rw [Nat.shiftLeft_zero]
  have h1 : (2 ^ n - 2) + 1 = 2 ^ n - 1 := by omega
  rw [← h1, ← hsum, Nat.xor_comm (2 ^ n - 2) 1, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Сдвиг на `1` (`a = 0`) переводит `2^n` (`eqHighIdx`) в `2^n + 1` (`firstHighIdx`). -/
theorem one_xor_two_pow {n : Nat} (hn : 2 ≤ n) :
    (1 <<< 0) ^^^ (2 ^ n) = 2 ^ n + 1 := by
  have hpow : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  rw [Nat.shiftLeft_zero,
      ← add_two_pow_eq_xor (n := n) (y := 1) (by omega : 1 < 2 ^ n)]
  omega

/-- Значение кубической коцепи на генераторе `L_0` всегда равно `+1` или `-1` (`c * c = 1`). -/
theorem cubicCochainGe4_zero_sq_one {n : Nat} (y : CubeIdx (n + 1)) :
    cubicCochainGe4 (n + 1) (basisVec (n + 1) ⟨0, Nat.zero_lt_succ n⟩) y *
    cubicCochainGe4 (n + 1) (basisVec (n + 1) ⟨0, Nat.zero_lt_succ n⟩) y = 1 := by
  dsimp only [cubicCochainGe4]
  cases hb : (((basisVec (n + 1) ⟨0, Nat.zero_lt_succ n⟩).val &&& 1) &&&
      ((y.val >>> 1) &&& 1) &&& ((y.val >>> 2) &&& 1)) == 1
  · rfl
  · rfl

-- === [TRANSPORT-BLOCK 7.8A END] ===

namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.8B START: Локализация L_0 на экваторе] ===

/-- Индекс `lastLowIdx` (`2^n - 3`) в нижнем полукубе `WorkIdx n` (`n ≥ 2`). -/
def lastLowWorkIdx (n : Nat) (hn : 2 ≤ n) : WorkIdx n :=
  ⟨2 ^ n - 3, by
    dsimp only [workDim]
    have hpow : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    omega⟩

/-- Индекс `firstHighWorkIdx` (`0`) для верхнего полукуба `WorkIdx n` (`n ≥ 2`). -/
def firstHighWorkIdx (n : Nat) (hn : 2 ≤ n) : WorkIdx n :=
  ⟨0, by
    dsimp only [workDim]
    have hpow : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    omega⟩

private theorem div_four_eq_of_div_two_eq {a b : Nat} (h : a / 2 = b / 2) :
    a / 4 = b / 4 := by
  have ha2 := Nat.div_add_mod a 2
  have hb2 := Nat.div_add_mod b 2
  have ha4 := Nat.div_add_mod a 4
  have hb4 := Nat.div_add_mod b 4
  have hma := Nat.mod_lt a (by decide : 0 < 2)
  have hmb := Nat.mod_lt b (by decide : 0 < 2)
  have hma4 := Nat.mod_lt a (by decide : 0 < 4)
  have hmb4 := Nat.mod_lt b (by decide : 0 < 4)
  omega

private theorem cubicCochainGe4_zero_of_div2_eq {n : Nat} (y₁ y₂ : CubeIdx (n + 1))
    (hdiv : y₁.val / 2 = y₂.val / 2) :
    cubicCochainGe4 (n + 1) (basisVec (n + 1) ⟨0, Nat.zero_lt_succ n⟩) y₁ =
    cubicCochainGe4 (n + 1) (basisVec (n + 1) ⟨0, Nat.zero_lt_succ n⟩) y₂ := by
  dsimp only [cubicCochainGe4]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.pow_one]
  have hp2 : 2 ^ 2 = 4 := rfl
  rw [hp2, div_four_eq_of_div_two_eq hdiv, hdiv]

/-- На экваториальной вершине `eqLowIdx n` генератор `L_0` связывает её **только**
    с `embedLower (lastLowWorkIdx n hn)` с симметричным весом `c` (`c * c = 1`). -/
theorem compressedL_zero_eqLow_iff {n : Nat} (hn : 2 ≤ n) (q : WorkIdx (n + 1)) :
    let eqL := eqLowIdx n (by omega : 0 < n)
    (q ≠ embedLower (lastLowWorkIdx n hn) →
      compressedL (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ eqL q = 0 ∧
      compressedL (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ q eqL = 0) ∧
    (∃ c : Int, c * c = 1 ∧
      compressedL (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩
        eqL (embedLower (lastLowWorkIdx n hn)) = c ∧
      compressedL (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩
        (embedLower (lastLowWorkIdx n hn)) eqL = c) := by
  intro eqL
  have hpow : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hxor := one_xor_two_pow_sub_one hn
  have hlow_val : eqL.val + 1 = 2 ^ n - 1 := by
    dsimp only [eqL, eqLowIdx]; omega
  have hlast_val : (embedLower (lastLowWorkIdx n hn)).val + 1 = 2 ^ n - 2 := by
    dsimp only [embedLower, lastLowWorkIdx]; omega
  have hxor_rev : (1 <<< 0) ^^^ (2 ^ n - 2) = 2 ^ n - 1 := by
    rw [← hxor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  refine ⟨fun hne => ⟨?_, ?_⟩, ⟨cubicCochainGe4 (n + 1)
      (basisVec (n + 1) ⟨0, Nat.zero_lt_succ n⟩)
      ⟨(embedLower (lastLowWorkIdx n hn)).val + 1, by
        have hlt := (embedLower (lastLowWorkIdx n hn)).isLt
        dsimp only [workDim] at hlt; omega⟩,
    cubicCochainGe4_zero_sq_one _, ?_, ?_⟩⟩
  · dsimp only [compressedL]
    apply ite_eq_right; intro hbeq
    have heq := beq_iff_eq.mp hbeq
    rw [hlow_val] at heq
    have hinv : q.val + 1 = (1 <<< 0) ^^^ (2 ^ n - 1) := by
      rw [← heq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hxor] at hinv
    exact hne (Fin.ext (by dsimp only [embedLower, lastLowWorkIdx]; omega))
  · dsimp only [compressedL]
    apply ite_eq_right; intro hbeq
    have heq := beq_iff_eq.mp hbeq
    rw [hlow_val, hxor] at heq
    exact hne (Fin.ext (by dsimp only [embedLower, lastLowWorkIdx]; omega))
  · dsimp only [compressedL]
    have hbeq : (((1 <<< 0) ^^^ ((embedLower (lastLowWorkIdx n hn)).val + 1)) ==
        eqL.val + 1) = true := by
      rw [hlast_val, hlow_val, hxor_rev]
      exact beq_self_eq_true _
    rw [ite_eq_left hbeq]; rfl
  · dsimp only [compressedL]
    have hbeq : (((1 <<< 0) ^^^ (eqL.val + 1)) ==
        (embedLower (lastLowWorkIdx n hn)).val + 1) = true := by
      rw [hlow_val, hlast_val, hxor]
      exact beq_self_eq_true _
    rw [ite_eq_left hbeq]
    exact cubicCochainGe4_zero_of_div2_eq _ _ (by
      change (eqL.val + 1) / 2 = ((embedLower (lastLowWorkIdx n hn)).val + 1) / 2
      rw [hlow_val, hlast_val]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (by omega : 1 < n)
      have hd_pos : 1 ≤ 2 ^ (d + 1) := Nat.two_pow_pos (d + 1)
      rw [hd, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm (2 ^ (d + 1)) 2]
      generalize 2 ^ (d + 1) = D at hd_pos ⊢
      omega)

-- === [TRANSPORT-BLOCK 7.8B END] ===

namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.8C START: Локализация L_0 на верхней экваториальной точке] ===

/-- На верхней экваториальной вершине `eqHighIdx n` генератор `L_0` обнуляется на всех `q`,
    отличных от `embedUpper (firstHighWorkIdx n hn)`. -/
theorem compressedL_zero_eqHigh_off {n : Nat} (hn : 2 ≤ n) (q : WorkIdx (n + 1))
    (hq : q ≠ embedUpper (firstHighWorkIdx n hn)) :
    let eqH := eqHighIdx n (by omega : 0 < n)
    compressedL (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ eqH q = 0 ∧
    compressedL (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ q eqH = 0 := by
  intro eqH
  have hpow : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hxor := one_xor_two_pow hn
  have hhigh_val : eqH.val + 1 = 2 ^ n := by
    dsimp only [eqH, eqHighIdx]; omega
  refine ⟨?_, ?_⟩
  · dsimp only [compressedL]
    apply ite_eq_right; intro hbeq
    have heq := beq_iff_eq.mp hbeq
    rw [hhigh_val] at heq
    have hinv : q.val + 1 = (1 <<< 0) ^^^ (2 ^ n) := by
      rw [← heq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hxor] at hinv
    exact hq (Fin.ext (by dsimp only [embedUpper, firstHighWorkIdx]; omega))
  · dsimp only [compressedL]
    apply ite_eq_right; intro hbeq
    have heq := beq_iff_eq.mp hbeq
    rw [hhigh_val, hxor] at heq
    exact hq (Fin.ext (by dsimp only [embedUpper, firstHighWorkIdx]; omega))

/-- На паре `(eqHighIdx n, embedUpper (firstHighWorkIdx n hn))` генератор `L_0` имеет
    симметричный вес `c` (`c * c = 1`). -/
theorem compressedL_zero_eqHigh_diag {n : Nat} (hn : 2 ≤ n) :
    let eqH := eqHighIdx n (by omega : 0 < n)
    ∃ c : Int, c * c = 1 ∧
      compressedL (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩
        eqH (embedUpper (firstHighWorkIdx n hn)) = c ∧
      compressedL (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩
        (embedUpper (firstHighWorkIdx n hn)) eqH = c := by
  intro eqH
  have hpow : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hxor := one_xor_two_pow hn
  have hhigh_val : eqH.val + 1 = 2 ^ n := by
    dsimp only [eqH, eqHighIdx]; omega
  have hfirst_val : (embedUpper (firstHighWorkIdx n hn)).val + 1 = 2 ^ n + 1 := by
    dsimp only [embedUpper, firstHighWorkIdx]; omega
  have hxor_rev : (1 <<< 0) ^^^ (2 ^ n + 1) = 2 ^ n := by
    rw [← hxor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  refine ⟨cubicCochainGe4 (n + 1)
      (basisVec (n + 1) ⟨0, Nat.zero_lt_succ n⟩)
      ⟨(embedUpper (firstHighWorkIdx n hn)).val + 1, by
        have hlt := (embedUpper (firstHighWorkIdx n hn)).isLt
        dsimp only [workDim] at hlt; omega⟩,
    cubicCochainGe4_zero_sq_one _, ?_, ?_⟩
  · dsimp only [compressedL]
    have hbeq : (((1 <<< 0) ^^^ ((embedUpper (firstHighWorkIdx n hn)).val + 1)) ==
        eqH.val + 1) = true := by
      rw [hfirst_val, hhigh_val, hxor_rev]
      exact beq_self_eq_true _
    rw [ite_eq_left hbeq]; rfl
  · dsimp only [compressedL]
    have hbeq : (((1 <<< 0) ^^^ (eqH.val + 1)) ==
        (embedUpper (firstHighWorkIdx n hn)).val + 1) = true := by
      rw [hhigh_val, hfirst_val, hxor]
      exact beq_self_eq_true _
    rw [ite_eq_left hbeq]
    exact cubicCochainGe4_zero_of_div2_eq _ _ (by
      change (eqH.val + 1) / 2 = ((embedUpper (firstHighWorkIdx n hn)).val + 1) / 2
      rw [hhigh_val, hfirst_val]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (by omega : 1 < n)
      have hd_pos : 1 ≤ 2 ^ (d + 1) := Nat.two_pow_pos (d + 1)
      rw [hd, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm (2 ^ (d + 1)) 2]
      generalize 2 ^ (d + 1) = D at hd_pos ⊢
      omega)

-- === [TRANSPORT-BLOCK 7.8C END] ===

namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.8D START: Универсальное вырезание изолированного ребра вращения] ===

/-- Поэлементная формула коммутатора `[X, elemDiag v w] p q`. -/
theorem matComm_elemDiag_apply {m : Nat} (X : Mat m) (v w p q : Fin m) :
    matComm X (elemDiag v w) p q =
      ((if q = v then X p v else 0) - (if q = w then X p w else 0)) -
      ((if p = v then X v q else 0) - (if p = w then X w q else 0)) := by
  dsimp only [matComm, matSub, elemDiag]
  rw [matMul_sub_right_elem, matMul_sub_left_elem,
      matMul_elemE_right_elem, matMul_elemE_right_elem,
      matMul_elemE_left_elem, matMul_elemE_left_elem]

private theorem mul_one_sub_zero (c : Int) : c * ((1 : Int) - 0) = c := by
  have h : (1 : Int) - 0 = 1 := by omega
  rw [h, Int.mul_one]

private theorem mul_zero_sub_one (c : Int) : c * ((0 : Int) - 1) = -c := by
  rw [Int.mul_sub, Int.mul_zero, Int.mul_one]
  omega

private theorem mul_zero_sub_zero (c : Int) : c * ((0 : Int) - 0) = 0 := by
  have h : (0 : Int) - 0 = 0 := by omega
  rw [h, Int.mul_zero]


private theorem mul_one_add_zero (c : Int) : (-c) * ((1 : Int) + 0) = -c := by
  have h : (1 : Int) + 0 = 1 := by omega
  rw [h, Int.mul_one]

private theorem mul_zero_add_one (c : Int) : (-c) * ((0 : Int) + 1) = -c := by
  have h : (0 : Int) + 1 = 1 := by omega
  rw [h, Int.mul_one]

private theorem mul_zero_add_zero (c : Int) : (-c) * ((0 : Int) + 0) = 0 := by
  have h : (0 : Int) + 0 = 0 := by omega
  rw [h, Int.mul_zero]

/-- Универсальное вырезание симметрического ребра `(e, v)` из произвольной матрицы `X`:
    если `e, v, w, u` попарно различны, `X e v = c`, `X v e = c`, а вспомогательные
    перекрёстные элементы равны нулю, то `[[X, elemDiag v w], elemDiag e u] p q = -c * elemSym e v p q`. -/
theorem double_comm_elemDiag_extract {m : Nat} (X : Mat m) (e v w u : Fin m) (c : Int)
    (hev : e ≠ v) (hew : e ≠ w) (heu : e ≠ u)
    (hvw : v ≠ w) (hvu : v ≠ u) (hwu : w ≠ u)
    (hX_ev : X e v = c) (hX_ve : X v e = c)
    (hX_we : X w e = 0) (hX_ew : X e w = 0)
    (hX_wu : X w u = 0) (hX_uw : X u w = 0)
    (hX_vu : X v u = 0) (hX_uv : X u v = 0) :
    matComm (matComm X (elemDiag v w)) (elemDiag e u) =
      fun p q => (-c) * elemSym e v p q := by
  funext p q
  rw [matComm_elemDiag_apply,
      matComm_elemDiag_apply X v w p e,
      matComm_elemDiag_apply X v w p u,
      matComm_elemDiag_apply X v w e q,
      matComm_elemDiag_apply X v w u q]
  rw [ite_eq_right hev, ite_eq_right hew,
      ite_eq_right hvu.symm, ite_eq_right hwu.symm,
      ite_eq_right hev, ite_eq_right hew,
      ite_eq_right hvu.symm, ite_eq_right hwu.symm]
  dsimp only [elemSym, matAdd, elemE]
  by_cases hqe : q = e
  · have hqu : q ≠ u := fun h => heu (hqe.symm.trans h)
    have hqv : q ≠ v := fun h => hev (hqe.symm.trans h)
    have hqw : q ≠ w := fun h => hew (hqe.symm.trans h)
    rw [ite_eq_left hqe, ite_eq_right hqu, ite_eq_right hqv, ite_eq_right hqw,
        ite_eq_right (fun h : p = e ∧ q = v => hqv h.2)]
    by_cases hpe : p = e
    · have hpu : p ≠ u := fun h => heu (hpe.symm.trans h)
      have hpv : p ≠ v := fun h => hev (hpe.symm.trans h)
      have hpw : p ≠ w := fun h => hew (hpe.symm.trans h)
      rw [ite_eq_left hpe, ite_eq_right hpu, ite_eq_right hpv, ite_eq_right hpw,
          ite_eq_right (fun h : p = v ∧ q = e => hpv h.1),
          mul_zero_add_zero]
      omega
    · rw [ite_eq_right hpe]
      by_cases hpv : p = v
      · have hpu : p ≠ u := fun h => hvu (hpv.symm.trans h)
        have hpw : p ≠ w := fun h => hvw (hpv.symm.trans h)
        rw [ite_eq_left hpv, ite_eq_right hpu, ite_eq_right hpw,
            ite_eq_left (And.intro hpv hqe),
            mul_zero_add_one, hX_ve]
        omega
      · rw [ite_eq_right hpv,
            ite_eq_right (fun h : p = v ∧ q = e => hpv h.1),
            mul_zero_add_zero]
        by_cases hpu : p = u
        · have hpw : p ≠ w := fun h => hwu.symm (hpu.symm.trans h)
          rw [ite_eq_left hpu, ite_eq_right hpw]; omega
        · rw [ite_eq_right hpu]
          by_cases hpw : p = w
          · rw [ite_eq_left hpw, hX_we]; omega
          · rw [ite_eq_right hpw]; omega
  · rw [ite_eq_right hqe, ite_eq_right (fun h : p = v ∧ q = e => hqe h.2)]
    by_cases hpe : p = e
    · have hpu : p ≠ u := fun h => heu (hpe.symm.trans h)
      have hpv : p ≠ v := fun h => hev (hpe.symm.trans h)
      have hpw : p ≠ w := fun h => hew (hpe.symm.trans h)
      rw [ite_eq_left hpe, ite_eq_right hpu, ite_eq_right hpv, ite_eq_right hpw]
      by_cases hqv : q = v
      · have hqu : q ≠ u := fun h => hvu (hqv.symm.trans h)
        have hqw : q ≠ w := fun h => hvw (hqv.symm.trans h)
        rw [ite_eq_left hqv, ite_eq_right hqu, ite_eq_right hqw,
            ite_eq_left (And.intro hpe hqv),
            mul_one_add_zero, hX_ev]
        omega
      · rw [ite_eq_right hqv,
            ite_eq_right (fun h : p = e ∧ q = v => hqv h.2),
            mul_zero_add_zero]
        by_cases hqu : q = u
        · have hqw : q ≠ w := fun h => hwu.symm (hqu.symm.trans h)
          rw [ite_eq_left hqu, ite_eq_right hqw]; omega
        · rw [ite_eq_right hqu]
          by_cases hqw : q = w
          · rw [ite_eq_left hqw, hX_ew]; omega
          · rw [ite_eq_right hqw]; omega
    · rw [ite_eq_right hpe, ite_eq_right (fun h : p = e ∧ q = v => hpe h.1),
          mul_zero_add_zero]
      by_cases hqu : q = u
      · rw [ite_eq_left hqu]
        by_cases hpu : p = u
        · rw [ite_eq_left hpu]; omega
        · rw [ite_eq_right hpu]
          by_cases hpv : p = v
          · have hpw : p ≠ w := fun h => hvw (hpv.symm.trans h)
            rw [ite_eq_left hpv, ite_eq_right hpw, hX_vu]; omega
          · rw [ite_eq_right hpv]
            by_cases hpw : p = w
            · rw [ite_eq_left hpw, hX_wu]; omega
            · rw [ite_eq_right hpw]; omega
      · rw [ite_eq_right hqu]
        by_cases hpu : p = u
        · rw [ite_eq_left hpu]
          by_cases hqv : q = v
          · have hqw : q ≠ w := fun h => hvw (hqv.symm.trans h)
            rw [ite_eq_left hqv, ite_eq_right hqw, hX_uv]; omega
          · rw [ite_eq_right hqv]
            by_cases hqw : q = w
            · rw [ite_eq_left hqw, hX_uw]; omega
            · rw [ite_eq_right hqw]; omega
        · rw [ite_eq_right hpu]; omega

-- === [TRANSPORT-BLOCK 7.8D END] ===

-- === [TRANSPORT-BLOCK 7.8E START: Вырезание симметрического моста с опорой в полукубе] ===

private theorem int_sq_eq_one_cases {c : Int} (hc : c * c = 1) : c = 1 ∨ c = -1 := by
  cases c with
  | ofNat k =>
    cases k with
    | zero => cases hc
    | succ m =>
      cases m with
      | zero => exact Or.inl rfl
      | succ r =>
        have hgt : 4 ≤ (r + 2) * (r + 2) :=
          Nat.mul_le_mul (by omega : 2 ≤ r + 2) (by omega : 2 ≤ r + 2)
        change ((r + 2) * (r + 2) : Int) = 1 at hc
        have hnat : (r + 2) * (r + 2) = 1 := Int.ofNat.inj hc
        omega
  | negSucc k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ r =>
      have hgt : 4 ≤ (r + 2) * (r + 2) :=
        Nat.mul_le_mul (by omega : 2 ≤ r + 2) (by omega : 2 ≤ r + 2)
      change ((r + 2) * (r + 2) : Int) = 1 at hc
      have hnat : (r + 2) * (r + 2) = 1 := Int.ofNat.inj hc
      omega

theorem dyadic_of_unit_smul {m : Nat} {G : Mat m → Prop} {M : Mat m} {c : Int}
    (hc : c * c = 1) (hM : DyadicLieSpan G (fun p q => c * M p q)) :
    DyadicLieSpan G M := by
  rcases int_sq_eq_one_cases hc with rfl | rfl
  · have hid : (fun p q => (1 : Int) * M p q) = M := by
      funext p q; rw [Int.one_mul]
    rw [hid] at hM
    exact hM
  · have hneg1 : (fun p q => (-1 : Int) * M p q) = matSmul (-1) M := rfl
    rw [hneg1] at hM
    have hsmul : DyadicLieSpan G (matSmul (-1) (matSmul (-1) M)) :=
      DyadicLieSpan.smul (-1) hM
    have hid2 : matSmul (-1) (matSmul (-1) M) = M := by
      funext p q
      dsimp only [matSmul]
      rw [Int.neg_mul, Int.one_mul, Int.neg_mul, Int.one_mul, Int.neg_neg]
    rw [hid2] at hsmul
    exact hsmul

/-- Вырезание симметрического моста `c * elemSym e v` с опорой только на диагонали
    `elemDiag v w` и `elemDiag v u` (все три вершины `v, w, u` лежат в полукубе!):
    если `e, v, w, u` попарно различны, `X e v = c`, `X v e = c`, а `v` не имеет других
    соседей в `X` кроме `e` и `X w u = 0`, `X u w = 0`,
    то `[[X, elemDiag v w], elemDiag v u] p q = c * elemSym e v p q`. -/
theorem double_comm_pivot_extract {m : Nat} (X : Mat m) (e v w u : Fin m) (c : Int)
    (hev : e ≠ v) (hew : e ≠ w) (heu : e ≠ u)
    (hvw : v ≠ w) (hvu : v ≠ u) (hwu : w ≠ u)
    (hX_ev : X e v = c) (hX_ve : X v e = c)
    (hX_col : ∀ z : Fin m, z ≠ e → X z v = 0)
    (hX_row : ∀ z : Fin m, z ≠ e → X v z = 0)
    (hX_wu : X w u = 0) (hX_uw : X u w = 0) :
    matComm (matComm X (elemDiag v w)) (elemDiag v u) =
      fun p q => c * elemSym e v p q := by
  funext p q
  rw [matComm_elemDiag_apply,
      matComm_elemDiag_apply X v w p v,
      matComm_elemDiag_apply X v w p u,
      matComm_elemDiag_apply X v w v q,
      matComm_elemDiag_apply X v w u q]
  rw [ite_eq_left (rfl : v = v), ite_eq_right hvw,
      ite_eq_right hvu.symm, ite_eq_right hwu.symm,
      ite_eq_left (rfl : v = v), ite_eq_right hvw,
      ite_eq_right hvu.symm, ite_eq_right hwu.symm]
  dsimp only [elemSym, matAdd, elemE]
  try rw [hX_col w hew.symm]
  try rw [hX_row w hew.symm]
  try rw [hX_col u heu.symm]
  try rw [hX_row u heu.symm]
  try rw [hX_col v hev.symm]
  try rw [hX_wu]
  try rw [hX_uw]
  by_cases hqv : q = v
  · rw [hqv]
    try rw [ite_eq_left (rfl : v = v)]
    try rw [ite_eq_right hvu]
    try rw [ite_eq_right hvu.symm]
    try rw [ite_eq_right hvw]
    try rw [ite_eq_right hvw.symm]
    try rw [ite_eq_right (fun h : p = v ∧ v = e => hev h.2.symm)]
    by_cases hpv : p = v
    · rw [hpv]
      try rw [ite_eq_left (rfl : v = v)]
      try rw [ite_eq_right hvu]
      try rw [ite_eq_right hvu.symm]
      try rw [ite_eq_right hvw]
      try rw [ite_eq_right hvw.symm]
      try rw [ite_eq_right (fun h : v = e ∧ v = v => hev h.1.symm)]
      try rw [hX_col v hev.symm]
      rw [Int.add_zero, Int.mul_zero]; omega
    · try rw [ite_eq_right hpv]
      try rw [ite_eq_right (Ne.symm hpv)]
      by_cases hpe : p = e
      · rw [hpe]
        try rw [ite_eq_right heu]
        try rw [ite_eq_right heu.symm]
        try rw [ite_eq_right hew]
        try rw [ite_eq_right hew.symm]
        try rw [ite_eq_right hvu]
        try rw [ite_eq_right hvw]
        try rw [ite_eq_left (And.intro (rfl : e = e) (rfl : v = v))]
        rw [hX_ev, Int.add_zero, Int.mul_one]; omega
      · try rw [ite_eq_right (fun h : p = e ∧ v = v => hpe h.1)]
        rw [hX_col p hpe, Int.add_zero, Int.mul_zero]
        by_cases hpu : p = u
        · rw [hpu]
          try rw [ite_eq_right hwu]
          try rw [ite_eq_right hwu.symm]
          try rw [ite_eq_right (fun h : u = e ∧ v = v => heu h.1.symm)]
          try rw [ite_eq_left (rfl : u = u)]
          try rw [ite_eq_left (rfl : u = u)]
          omega
        · try rw [ite_eq_right hpu]
          try rw [ite_eq_right (Ne.symm hpu)]
          by_cases hpw : p = w
          · rw [hpw]
            try rw [ite_eq_right (fun h : w = e ∧ v = v => hew h.1.symm)]
            try rw [ite_eq_left (rfl : w = w)]
            try rw [ite_eq_left (rfl : w = w)]
            omega
          · try rw [ite_eq_right hpw]
            try rw [ite_eq_right (Ne.symm hpw)]
            omega
  · try rw [ite_eq_right hqv]
    try rw [ite_eq_right (Ne.symm hqv)]
    try rw [ite_eq_right (fun h : p = e ∧ q = v => hqv h.2)]
    by_cases hpv : p = v
    · rw [hpv]
      try rw [ite_eq_left (rfl : v = v)]
      try rw [ite_eq_right hvu]
      try rw [ite_eq_right hvu.symm]
      try rw [ite_eq_right hvw]
      try rw [ite_eq_right hvw.symm]
      try rw [hX_col v hev.symm]
      by_cases hqe : q = e
      · rw [hqe]
        try rw [ite_eq_right heu]
        try rw [ite_eq_right heu.symm]
        try rw [ite_eq_right hew]
        try rw [ite_eq_right hew.symm]
        try rw [ite_eq_right hvu]
        try rw [ite_eq_right hvw]
        try rw [ite_eq_left (And.intro (rfl : v = v) (rfl : e = e))]
        rw [hX_ve, Int.zero_add, Int.mul_one]; omega
      · try rw [ite_eq_right (fun h : v = v ∧ q = e => hqe h.2)]
        rw [hX_row q hqe, Int.add_zero, Int.mul_zero]
        by_cases hqu : q = u
        · rw [hqu]
          try rw [ite_eq_right hwu]
          try rw [ite_eq_right hwu.symm]
          try rw [ite_eq_right (fun h : v = v ∧ u = e => heu h.2.symm)]
          try rw [ite_eq_left (rfl : u = u)]
          try rw [ite_eq_left (rfl : u = u)]
          omega
        · try rw [ite_eq_right hqu]
          try rw [ite_eq_right (Ne.symm hqu)]
          by_cases hqw : q = w
          · rw [hqw]
            try rw [ite_eq_right (fun h : v = v ∧ w = e => hew h.2.symm)]
            try rw [ite_eq_left (rfl : w = w)]
            try rw [ite_eq_left (rfl : w = w)]
            omega
          · try rw [ite_eq_right hqw]
            try rw [ite_eq_right (Ne.symm hqw)]
            omega
    · try rw [ite_eq_right hpv]
      try rw [ite_eq_right (Ne.symm hpv)]
      try rw [ite_eq_right (fun h : p = v ∧ q = e => hpv h.1)]
      rw [Int.add_zero, Int.mul_zero]
      by_cases hqu : q = u
      · rw [hqu]
        try rw [ite_eq_right hwu]
        try rw [ite_eq_right hwu.symm]
        by_cases hpu : p = u
        · rw [hpu]
          try rw [ite_eq_right hwu]
          try rw [ite_eq_right hwu.symm]
          try rw [ite_eq_left (rfl : u = u)]
          try rw [ite_eq_left (rfl : u = u)]
          omega
        · try rw [ite_eq_right hpu]
          try rw [ite_eq_right (Ne.symm hpu)]
          try rw [ite_eq_left (rfl : u = u)]
          try rw [ite_eq_left (rfl : u = u)]
          omega
      · try rw [ite_eq_right hqu]
        try rw [ite_eq_right (Ne.symm hqu)]
        by_cases hqw : q = w
        · rw [hqw]
          try rw [ite_eq_right hwu]
          try rw [ite_eq_right hwu.symm]
          by_cases hpu : p = u
          · rw [hpu]
            try rw [ite_eq_right hwu]
            try rw [ite_eq_right hwu.symm]
            try rw [ite_eq_left (rfl : u = u)]
            try rw [ite_eq_left (rfl : w = w)]
            omega
          · try rw [ite_eq_right hpu]
            try rw [ite_eq_right (Ne.symm hpu)]
            try rw [ite_eq_left (rfl : w = w)]
            omega
        · try rw [ite_eq_right hqw]
          try rw [ite_eq_right (Ne.symm hqw)]
          by_cases hpu : p = u
          · rw [hpu]
            try rw [ite_eq_right hwu]
            try rw [ite_eq_right hwu.symm]
            try rw [ite_eq_left (rfl : u = u)]
            omega
          · try rw [ite_eq_right hpu]
            try rw [ite_eq_right (Ne.symm hpu)]
            omega

namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.8F START: Присоединение экватора к полукубам] ===

private theorem compressedL_zero_eq_zero_of_xor_ne {n : Nat} (p q : WorkIdx (n + 1))
    (hne : ((1 <<< 0) ^^^ (q.val + 1)) ≠ p.val + 1) :
    compressedL (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ p q = 0 := by
  dsimp only [compressedL]
  exact ite_eq_right (fun h => hne (beq_iff_eq.mp h))

private def lowIdxOf (n : Nat) (k : Nat) (hk : k < workDim n) : WorkIdx n := ⟨k, hk⟩

/-- Присоединение нижней экваториальной точки `eqLowIdx n` к нижнему полукубу. -/
theorem equator_low_skew_edge {n : Nat} (hn : 4 ≤ n)
    (hdiag_low : ∀ a b : WorkIdx n, a ≠ b →
      DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1)))
        (elemDiag (embedLower a) (embedLower b))) :
    DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1)))
      (elemSkew (eqLowIdx n (by omega : 0 < n))
        (embedLower (lastLowWorkIdx n (by omega : 2 ≤ n)))) := by
  have hn2 : 2 ≤ n := by omega
  have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  let L0 := compressedL (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩
  let e := eqLowIdx n (by omega : 0 < n)
  let vW := lastLowWorkIdx n hn2
  let wW : WorkIdx n := lowIdxOf n 0 (by dsimp only [workDim]; omega)
  let uW : WorkIdx n := lowIdxOf n 2 (by dsimp only [workDim]; omega)
  let v := embedLower vW
  let w := embedLower wW
  let u := embedLower uW
  have he : e.val = 2 ^ n - 2 := rfl
  have hv : v.val = 2 ^ n - 3 := rfl
  have hw : w.val = 0 := rfl
  have hu : u.val = 2 := rfl
  have hev : e ≠ v := fun h => by have h1 := congrArg Fin.val h; rw [he, hv] at h1; omega
  have hew : e ≠ w := fun h => by have h1 := congrArg Fin.val h; rw [he, hw] at h1; omega
  have heu : e ≠ u := fun h => by have h1 := congrArg Fin.val h; rw [he, hu] at h1; omega
  have hvw : v ≠ w := fun h => by have h1 := congrArg Fin.val h; rw [hv, hw] at h1; omega
  have hvu : v ≠ u := fun h => by have h1 := congrArg Fin.val h; rw [hv, hu] at h1; omega
  have hwu : w ≠ u := fun h => by have h1 := congrArg Fin.val h; rw [hw, hu] at h1; omega
  obtain ⟨_, c, hc2, hL_ev, hL_ve⟩ := compressedL_zero_eqLow_iff hn2 v
  have hxor_v : ((1 <<< 0) ^^^ (v.val + 1)) = e.val + 1 := by
    have hx := one_xor_two_pow_sub_one hn2
    have hinv : (1 <<< 0) ^^^ (2 ^ n - 2) = 2 ^ n - 1 := by
      rw [← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hv, he]
    have hv1 : 2 ^ n - 3 + 1 = 2 ^ n - 2 := by omega
    have he1 : 2 ^ n - 2 + 1 = 2 ^ n - 1 := by omega
    rw [hv1, he1, hinv]
  have hcol_v : ∀ z : WorkIdx (n + 1), z ≠ e → L0 z v = 0 := fun z hz =>
    compressedL_zero_eq_zero_of_xor_ne z v (fun h => by
      rw [hxor_v] at h
      exact hz (Fin.ext (by omega)))
  have hrow_v : ∀ z : WorkIdx (n + 1), z ≠ e → L0 v z = 0 := fun z hz =>
    compressedL_zero_eq_zero_of_xor_ne v z (fun h => by
      have hinv : z.val + 1 = (1 <<< 0) ^^^ (v.val + 1) := by
        rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [hxor_v] at hinv
      exact hz (Fin.ext (by omega)))
  have hx0 : ((1 <<< 0) ^^^ 1) = 0 := rfl
  have hx2 : ((1 <<< 0) ^^^ 3) = 2 := rfl
  have hL_wu : L0 w u = 0 := compressedL_zero_eq_zero_of_xor_ne w u (fun h => by
    rw [hu, hw] at h
    change ((1 <<< 0) ^^^ 3) = 1 at h
    rw [hx2] at h; omega)
  have hL_uw : L0 u w = 0 := compressedL_zero_eq_zero_of_xor_ne u w (fun h => by
    rw [hw, hu] at h
    change ((1 <<< 0) ^^^ 1) = 3 at h
    rw [hx0] at h; omega)
  have hL0 : DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1))) L0 :=
    DyadicLieSpan.of_gen (CompressedGen.left ⟨0, Nat.zero_lt_succ n⟩)
  have hd_vw := hdiag_low vW wW (fun h => hvw (congrArg embedLower h))
  have hd_vu := hdiag_low vW uW (fun h => hvu (congrArg embedLower h))
  have hcomm := DyadicLieSpan.comm (DyadicLieSpan.comm hL0 hd_vw) hd_vu
  rw [double_comm_pivot_extract L0 e v w u c hev hew heu hvw hvu hwu
      hL_ev hL_ve hcol_v hrow_v hL_wu hL_uw] at hcomm
  have hsym : DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1))) (elemSym e v) :=
    dyadic_of_unit_smul hc2 hcomm
  have hskew := DyadicLieSpan.comm hsym hd_vu
  rw [matComm_elemSym_elemDiag_single e v u hev heu hvu] at hskew
  exact hskew

/-- Присоединение верхней экваториальной точки `eqHighIdx n` к верхнему полукубу. -/
theorem equator_high_skew_edge {n : Nat} (hn : 4 ≤ n)
    (hdiag_high : ∀ a b : WorkIdx n, a ≠ b →
      DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1)))
        (elemDiag (embedUpper a) (embedUpper b))) :
    DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1)))
      (elemSkew (eqHighIdx n (by omega : 0 < n))
        (embedUpper (firstHighWorkIdx n (by omega : 2 ≤ n)))) := by
  have hn2 : 2 ≤ n := by omega
  have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  let L0 := compressedL (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩
  let e := eqHighIdx n (by omega : 0 < n)
  let vW := firstHighWorkIdx n hn2
  let wW : WorkIdx n := lowIdxOf n 2 (by dsimp only [workDim]; omega)
  let uW : WorkIdx n := lowIdxOf n 4 (by dsimp only [workDim]; omega)
  let v := embedUpper vW
  let w := embedUpper wW
  let u := embedUpper uW
  have he : e.val = 2 ^ n - 1 := rfl
  have hv : v.val = 2 ^ n := by dsimp only [v, embedUpper, vW, firstHighWorkIdx]; omega
  have hw : w.val = 2 ^ n + 2 := by dsimp only [w, embedUpper, wW, lowIdxOf]; omega
  have hu : u.val = 2 ^ n + 4 := by dsimp only [u, embedUpper, uW, lowIdxOf]; omega
  have hev : e ≠ v := fun h => by have h1 := congrArg Fin.val h; rw [he, hv] at h1; omega
  have hew : e ≠ w := fun h => by have h1 := congrArg Fin.val h; rw [he, hw] at h1; omega
  have heu : e ≠ u := fun h => by have h1 := congrArg Fin.val h; rw [he, hu] at h1; omega
  have hvw : v ≠ w := fun h => by have h1 := congrArg Fin.val h; rw [hv, hw] at h1; omega
  have hvu : v ≠ u := fun h => by have h1 := congrArg Fin.val h; rw [hv, hu] at h1; omega
  have hwu : w ≠ u := fun h => by have h1 := congrArg Fin.val h; rw [hw, hu] at h1; omega
  obtain ⟨c, hc2, hL_ev, hL_ve⟩ := compressedL_zero_eqHigh_diag hn2
  have hxor_v : ((1 <<< 0) ^^^ (v.val + 1)) = e.val + 1 := by
    have hx := one_xor_two_pow hn2
    have hinv : (1 <<< 0) ^^^ (2 ^ n + 1) = 2 ^ n := by
      rw [← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hv, he]
    have he1 : 2 ^ n - 1 + 1 = 2 ^ n := by omega
    rw [he1, hinv]
  have hcol_v : ∀ z : WorkIdx (n + 1), z ≠ e → L0 z v = 0 := fun z hz =>
    compressedL_zero_eq_zero_of_xor_ne z v (fun h => by
      rw [hxor_v] at h
      exact hz (Fin.ext (by omega)))
  have hrow_v : ∀ z : WorkIdx (n + 1), z ≠ e → L0 v z = 0 := fun z hz =>
    compressedL_zero_eq_zero_of_xor_ne v z (fun h => by
      have hinv : z.val + 1 = (1 <<< 0) ^^^ (v.val + 1) := by
        rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [hxor_v] at hinv
      exact hz (Fin.ext (by omega)))
  have hxor_u : ((1 <<< 0) ^^^ (2 ^ n + 5)) = 2 ^ n + 4 := by
    have ha4 := add_two_pow_eq_xor (n := n) (y := 4) (by omega : 4 < 2 ^ n)
    have ha5 := add_two_pow_eq_xor (n := n) (y := 5) (by omega : 5 < 2 ^ n)
    have hx5 : ((1 <<< 0) ^^^ 5) = 4 := rfl
    have h45 : (1 <<< 0) ^^^ (5 ^^^ 2 ^ n) = 4 ^^^ 2 ^ n := by
      rw [← Nat.xor_assoc, hx5]
    rw [Nat.add_comm (2 ^ n) 5, Nat.add_comm (2 ^ n) 4, ha5, ha4, h45]
  have hxor_w : ((1 <<< 0) ^^^ (2 ^ n + 3)) = 2 ^ n + 2 := by
    have ha2 := add_two_pow_eq_xor (n := n) (y := 2) (by omega : 2 < 2 ^ n)
    have ha3 := add_two_pow_eq_xor (n := n) (y := 3) (by omega : 3 < 2 ^ n)
    have hx3 : ((1 <<< 0) ^^^ 3) = 2 := rfl
    have h23 : (1 <<< 0) ^^^ (3 ^^^ 2 ^ n) = 2 ^^^ 2 ^ n := by
      rw [← Nat.xor_assoc, hx3]
    rw [Nat.add_comm (2 ^ n) 3, Nat.add_comm (2 ^ n) 2, ha3, ha2, h23]
  have hL_wu : L0 w u = 0 := compressedL_zero_eq_zero_of_xor_ne w u (fun h => by
    rw [hu, hw] at h
    have hu1 : (2 ^ n + 4) + 1 = 2 ^ n + 5 := Nat.add_assoc _ _ _
    rw [hu1, hxor_u] at h; omega)
  have hL_uw : L0 u w = 0 := compressedL_zero_eq_zero_of_xor_ne u w (fun h => by
    rw [hw, hu] at h
    have hw1 : (2 ^ n + 2) + 1 = 2 ^ n + 3 := Nat.add_assoc _ _ _
    rw [hw1, hxor_w] at h; omega)
  have hL0 : DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1))) L0 :=
    DyadicLieSpan.of_gen (CompressedGen.left ⟨0, Nat.zero_lt_succ n⟩)
  have hd_vw := hdiag_high vW wW (fun h => hvw (congrArg embedUpper h))
  have hd_vu := hdiag_high vW uW (fun h => hvu (congrArg embedUpper h))
  have hcomm := DyadicLieSpan.comm (DyadicLieSpan.comm hL0 hd_vw) hd_vu
  rw [double_comm_pivot_extract L0 e v w u c hev hew heu hvw hvu hwu
      hL_ev hL_ve hcol_v hrow_v hL_wu hL_uw] at hcomm
  have hsym : DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1))) (elemSym e v) :=
    dyadic_of_unit_smul hc2 hcomm
  have hskew := DyadicLieSpan.comm hsym hd_vu
  rw [matComm_elemSym_elemDiag_single e v u hev heu hvu] at hskew
  exact hskew


namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.9A START: Редукция коммутатора с liftLower на носителе M] ===

/-- Если на носителе матрицы `M` (`M k i ≠ 0` / `M i k ≠ 0`) матрица `X` не выходит
    за пределы нижнего полукуба и совпадает на нём с `X₀`, то
    `[X, liftLower M] = liftLower [X₀, M]`. -/
theorem matComm_liftLower_of_supp_isolated {n : Nat} (hn : 2 ≤ n)
    (X : Mat (workDim (n + 1))) (X₀ : Mat (workDim n)) (M : Mat (workDim n))
    (hblock : ∀ i j : WorkIdx n, X (embedLower i) (embedLower j) = X₀ i j)
    (hsupp_row : ∀ (k i : WorkIdx n) (q : WorkIdx (n + 1)),
      M k i ≠ 0 → ¬(q.val < workDim n) → X (embedLower i) q = 0)
    (hsupp_col : ∀ (i k : WorkIdx n) (p : WorkIdx (n + 1)),
      M i k ≠ 0 → ¬(p.val < workDim n) → X p (embedLower i) = 0) :
    matComm X (liftLower M) = liftLower (matComm X₀ M) := by
  funext p q
  have hembed_val : ∀ x : WorkIdx n, (embedLower x).val = x.val := fun _ => rfl
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · dsimp only [liftLower, matComm, matSub]
      rw [dite_eq_left hp, dite_eq_left hq]
      dsimp only [matMul]
      have hmul1 :
          Fin.foldl (workDim (n + 1)) (fun acc k => acc + X p k * liftLower M k q) 0 =
          Fin.foldl (workDim n) (fun acc k => acc + X₀ ⟨p.val, hp⟩ k * M k ⟨q.val, hq⟩) 0 := by
        rw [foldl_trunc_lower n hn _ (fun k hk => by
          dsimp only [liftLower]; rw [dite_eq_right hk, Int.mul_zero])]
        congr 1; funext acc k
        have hk : (embedLower k).val < workDim n := by rw [hembed_val]; exact k.isLt
        dsimp only [liftLower]
        rw [dite_eq_left hk, dite_eq_left hq]
        have hp_eq : p = embedLower ⟨p.val, hp⟩ := Fin.ext (by rw [hembed_val])
        have hk_eq : (⟨(embedLower k).val, hk⟩ : WorkIdx n) = k := Fin.ext (hembed_val k)
        conv => lhs; rw [hp_eq]
        rw [hblock ⟨p.val, hp⟩ k, hk_eq]
      have hmul2 :
          Fin.foldl (workDim (n + 1)) (fun acc k => acc + liftLower M p k * X k q) 0 =
          Fin.foldl (workDim n) (fun acc k => acc + M ⟨p.val, hp⟩ k * X₀ k ⟨q.val, hq⟩) 0 := by
        rw [foldl_trunc_lower n hn _ (fun k hk => by
          dsimp only [liftLower]; rw [dite_eq_left hp, dite_eq_right hk, Int.zero_mul])]
        congr 1; funext acc k
        have hk : (embedLower k).val < workDim n := by rw [hembed_val]; exact k.isLt
        dsimp only [liftLower]
        rw [dite_eq_left hp, dite_eq_left hk]
        have hq_eq : q = embedLower ⟨q.val, hq⟩ := Fin.ext (by rw [hembed_val])
        have hk_eq : (⟨(embedLower k).val, hk⟩ : WorkIdx n) = k := Fin.ext (hembed_val k)
        conv => lhs; rw [hq_eq]
        rw [hblock k ⟨q.val, hq⟩, hk_eq]
      rw [hmul1, hmul2]
    · dsimp only [liftLower, matComm, matSub]
      rw [dite_eq_left hp, dite_eq_right hq]
      dsimp only [matMul]
      have hz1 : Fin.foldl (workDim (n + 1)) (fun acc k => acc + X p k * liftLower M k q) 0 = 0 := by
        apply foldl_add_zero; intro k
        by_cases hk : k.val < workDim n
        · dsimp only [liftLower]; rw [dite_eq_left hk, dite_eq_right hq, Int.mul_zero]
        · dsimp only [liftLower]; rw [dite_eq_right hk, Int.mul_zero]
      have hz2 : Fin.foldl (workDim (n + 1)) (fun acc k => acc + liftLower M p k * X k q) 0 = 0 := by
        apply foldl_add_zero; intro k
        by_cases hk : k.val < workDim n
        · dsimp only [liftLower]; rw [dite_eq_left hp, dite_eq_left hk]
          by_cases hM0 : M ⟨p.val, hp⟩ ⟨k.val, hk⟩ = 0
          · rw [hM0, Int.zero_mul]
          · have hk_eq : k = embedLower ⟨k.val, hk⟩ := Fin.ext (by rw [hembed_val])
            conv => lhs; arg 2; rw [hk_eq]
            rw [hsupp_row ⟨p.val, hp⟩ ⟨k.val, hk⟩ q hM0 hq, Int.mul_zero]
        · dsimp only [liftLower]; rw [dite_eq_left hp, dite_eq_right hk, Int.zero_mul]
      rw [hz1, hz2]; omega
  · dsimp only [liftLower, matComm, matSub]
    rw [dite_eq_right hp]
    dsimp only [matMul]
    have hz1 : Fin.foldl (workDim (n + 1)) (fun acc k => acc + X p k * liftLower M k q) 0 = 0 := by
      apply foldl_add_zero; intro k
      by_cases hk : k.val < workDim n
      · by_cases hq : q.val < workDim n
        · dsimp only [liftLower]; rw [dite_eq_left hk, dite_eq_left hq]
          by_cases hM0 : M ⟨k.val, hk⟩ ⟨q.val, hq⟩ = 0
          · rw [hM0, Int.mul_zero]
          · have hk_eq : k = embedLower ⟨k.val, hk⟩ := Fin.ext (by rw [hembed_val])
            conv => lhs; arg 1; rw [hk_eq]
            rw [hsupp_col ⟨k.val, hk⟩ ⟨q.val, hq⟩ p hM0 hp, Int.zero_mul]
        · dsimp only [liftLower]; rw [dite_eq_left hk, dite_eq_right hq, Int.mul_zero]
      · dsimp only [liftLower]; rw [dite_eq_right hk, Int.mul_zero]
    have hz2 : Fin.foldl (workDim (n + 1)) (fun acc k => acc + liftLower M p k * X k q) 0 = 0 := by
      apply foldl_add_zero; intro k
      dsimp only [liftLower]; rw [dite_eq_right hp, Int.zero_mul]
    rw [hz1, hz2]; omega


namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.9A-1 START: Редукция коммутатора с liftLower на носителе M] ===

/-- Если на носителе матрицы `M` (`M k i ≠ 0` / `M i k ≠ 0`) матрица `X` не выходит
    за пределы нижнего полукуба и совпадает на нём с `X₀`, то
    `[X, liftLower M] = liftLower [X₀, M]`. -/
theorem matComm_liftLower_of_supp_isolated {n : Nat} (hn : 2 ≤ n)
    (X : Mat (workDim (n + 1))) (X₀ : Mat (workDim n)) (M : Mat (workDim n))
    (hblock : ∀ i j : WorkIdx n, X (embedLower i) (embedLower j) = X₀ i j)
    (hsupp_row : ∀ (k i : WorkIdx n) (q : WorkIdx (n + 1)),
      M k i ≠ 0 → ¬(q.val < workDim n) → X (embedLower i) q = 0)
    (hsupp_col : ∀ (i k : WorkIdx n) (p : WorkIdx (n + 1)),
      M i k ≠ 0 → ¬(p.val < workDim n) → X p (embedLower i) = 0) :
    matComm X (liftLower M) = liftLower (matComm X₀ M) := by
  funext p q
  have hembed_val : ∀ x : WorkIdx n, (embedLower x).val = x.val := fun _ => rfl
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · dsimp only [liftLower, matComm, matSub]
      rw [dite_eq_left hp, dite_eq_left hq]
      dsimp only [matMul]
      have hmul1 :
          Fin.foldl (workDim (n + 1)) (fun acc k => acc + X p k * liftLower M k q) 0 =
          Fin.foldl (workDim n) (fun acc k => acc + X₀ ⟨p.val, hp⟩ k * M k ⟨q.val, hq⟩) 0 := by
        rw [foldl_trunc_lower n hn _ (fun k hk => by
          dsimp only [liftLower]; rw [dite_eq_right hk, Int.mul_zero])]
        congr 1; funext acc k
        have hk : (embedLower k).val < workDim n := by rw [hembed_val]; exact k.isLt
        dsimp only [liftLower]
        rw [dite_eq_left hk, dite_eq_left hq]
        have hp_eq : p = embedLower ⟨p.val, hp⟩ := Fin.ext (by rw [hembed_val])
        have hk_eq : (⟨(embedLower k).val, hk⟩ : WorkIdx n) = k := Fin.ext (hembed_val k)
        have hX : X p (embedLower k) = X₀ ⟨p.val, hp⟩ k :=
          (congrArg (fun idx => X idx (embedLower k)) hp_eq).trans (hblock ⟨p.val, hp⟩ k)
        have hM : M ⟨(embedLower k).val, hk⟩ ⟨q.val, hq⟩ = M k ⟨q.val, hq⟩ :=
          congrArg (fun idx => M idx ⟨q.val, hq⟩) hk_eq
        rw [hX, hM]
      have hmul2 :
          Fin.foldl (workDim (n + 1)) (fun acc k => acc + liftLower M p k * X k q) 0 =
          Fin.foldl (workDim n) (fun acc k => acc + M ⟨p.val, hp⟩ k * X₀ k ⟨q.val, hq⟩) 0 := by
        rw [foldl_trunc_lower n hn _ (fun k hk => by
          dsimp only [liftLower]; rw [dite_eq_left hp, dite_eq_right hk, Int.zero_mul])]
        congr 1; funext acc k
        have hk : (embedLower k).val < workDim n := by rw [hembed_val]; exact k.isLt
        dsimp only [liftLower]
        rw [dite_eq_left hp, dite_eq_left hk]
        have hq_eq : q = embedLower ⟨q.val, hq⟩ := Fin.ext (by rw [hembed_val])
        have hk_eq : (⟨(embedLower k).val, hk⟩ : WorkIdx n) = k := Fin.ext (hembed_val k)
        have hX : X (embedLower k) q = X₀ k ⟨q.val, hq⟩ :=
          (congrArg (fun idx => X (embedLower k) idx) hq_eq).trans (hblock k ⟨q.val, hq⟩)
        have hM : M ⟨p.val, hp⟩ ⟨(embedLower k).val, hk⟩ = M ⟨p.val, hp⟩ k :=
          congrArg (M ⟨p.val, hp⟩) hk_eq
        rw [hM, hX]
      rw [hmul1, hmul2]
    · dsimp only [liftLower, matComm, matSub]
      rw [dite_eq_left hp, dite_eq_right hq]
      dsimp only [matMul]
      have hz1 : Fin.foldl (workDim (n + 1)) (fun acc k => acc + X p k * liftLower M k q) 0 = 0 := by
        apply foldl_add_zero; intro k
        by_cases hk : k.val < workDim n
        · dsimp only [liftLower]; rw [dite_eq_left hk, dite_eq_right hq, Int.mul_zero]
        · dsimp only [liftLower]; rw [dite_eq_right hk, Int.mul_zero]
      have hz2 : Fin.foldl (workDim (n + 1)) (fun acc k => acc + liftLower M p k * X k q) 0 = 0 := by
        apply foldl_add_zero; intro k
        by_cases hk : k.val < workDim n
        · dsimp only [liftLower]; rw [dite_eq_left hp, dite_eq_left hk]
          by_cases hM0 : M ⟨p.val, hp⟩ ⟨k.val, hk⟩ = 0
          · rw [hM0, Int.zero_mul]
          · have hk_eq : k = embedLower ⟨k.val, hk⟩ := Fin.ext (by rw [hembed_val])
            have hX0 : X k q = 0 :=
              (congrArg (fun idx => X idx q) hk_eq).trans
                (hsupp_row ⟨p.val, hp⟩ ⟨k.val, hk⟩ q hM0 hq)
            rw [hX0, Int.mul_zero]
        · dsimp only [liftLower]; rw [dite_eq_left hp, dite_eq_right hk, Int.zero_mul]
      rw [hz1, hz2]; exact Int.sub_self 0
  · dsimp only [liftLower, matComm, matSub]
    rw [dite_eq_right hp]
    dsimp only [matMul]
    have hz1 : Fin.foldl (workDim (n + 1)) (fun acc k => acc + X p k * liftLower M k q) 0 = 0 := by
      apply foldl_add_zero; intro k
      by_cases hk : k.val < workDim n
      · by_cases hq : q.val < workDim n
        · dsimp only [liftLower]; rw [dite_eq_left hk, dite_eq_left hq]
          by_cases hM0 : M ⟨k.val, hk⟩ ⟨q.val, hq⟩ = 0
          · rw [hM0, Int.mul_zero]
          · have hk_eq : k = embedLower ⟨k.val, hk⟩ := Fin.ext (by rw [hembed_val])
            have hX0 : X p k = 0 :=
              (congrArg (X p) hk_eq).trans
                (hsupp_col ⟨k.val, hk⟩ ⟨q.val, hq⟩ p hM0 hp)
            rw [hX0, Int.zero_mul]
        · dsimp only [liftLower]; rw [dite_eq_left hk, dite_eq_right hq, Int.mul_zero]
      · dsimp only [liftLower]; rw [dite_eq_right hk, Int.mul_zero]
    have hz2 : Fin.foldl (workDim (n + 1)) (fun acc k => acc + liftLower M p k * X k q) 0 = 0 := by
      apply foldl_add_zero; intro k
      dsimp only [liftLower]; rw [dite_eq_right hp, Int.zero_mul]
    rw [hz1, hz2]; exact Int.sub_self 0


 -- === [TRANSPORT-BLOCK 7.9A-2 START: Редукция коммутатора с liftUpper на носителе M] ===

private theorem embedUpper_ge_two_pow {n : Nat} (k : WorkIdx n) :
    2 ^ n ≤ (embedUpper k).val := by
  change 2 ^ n ≤ k.val + 2 ^ n
  exact Nat.le_add_left (2 ^ n) k.val

private theorem embedUpper_sub_eq {n : Nat} (k : WorkIdx n)
    (hk_lt : (embedUpper k).val - 2 ^ n < workDim n) :
    (⟨(embedUpper k).val - 2 ^ n, hk_lt⟩ : WorkIdx n) = k := by
  apply Fin.ext
  change k.val + 2 ^ n - 2 ^ n = k.val
  exact Nat.add_sub_cancel k.val (2 ^ n)

/-- Если на носителе матрицы `M` матрица `X` не выходит за пределы верхнего полукуба
    (`2^n ≤ idx.val`) и совпадает на нём с `X₀`, то
    `[X, liftUpper M] = liftUpper [X₀, M]`. -/
theorem matComm_liftUpper_of_supp_isolated {n : Nat} (hn : 2 ≤ n)
    (X : Mat (workDim (n + 1))) (X₀ : Mat (workDim n)) (M : Mat (workDim n))
    (hblock : ∀ i j : WorkIdx n, X (embedUpper i) (embedUpper j) = X₀ i j)
    (hsupp_row : ∀ (k i : WorkIdx n) (q : WorkIdx (n + 1)),
      M k i ≠ 0 → ¬(2 ^ n ≤ q.val) → X (embedUpper i) q = 0)
    (hsupp_col : ∀ (i k : WorkIdx n) (p : WorkIdx (n + 1)),
      M i k ≠ 0 → ¬(2 ^ n ≤ p.val) → X p (embedUpper i) = 0) :
    matComm X (liftUpper M) = liftUpper (matComm X₀ M) := by
  funext p q
  have hdim_eq : workDim (n + 1) = 2 ^ n + workDim n := by
    dsimp only [workDim]; rw [Nat.pow_succ, Nat.mul_two]
    have hp2 : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n)
    omega
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · dsimp only [liftUpper, matComm, matSub]
      rw [dite_eq_left hp, dite_eq_left hq]
      dsimp only [matMul]
      let p₀ : WorkIdx n := ⟨p.val - 2 ^ n, by
        have h := p.isLt; have hd := hdim_eq; omega⟩
      let q₀ : WorkIdx n := ⟨q.val - 2 ^ n, by
        have h := q.isLt; have hd := hdim_eq; omega⟩
      have hp_eq : p = embedUpper p₀ :=
        Fin.ext (by change p.val = (p.val - 2 ^ n) + 2 ^ n; omega)
      have hq_eq : q = embedUpper q₀ :=
        Fin.ext (by change q.val = (q.val - 2 ^ n) + 2 ^ n; omega)
      have hmul1 :
          Fin.foldl (workDim (n + 1)) (fun acc k => acc + X p k * liftUpper M k q) 0 =
          Fin.foldl (workDim n) (fun acc k => acc + X₀ p₀ k * M k q₀) 0 := by
        rw [foldl_shift_upper n hn _ (fun k hk => by
          dsimp only [liftUpper]; rw [dite_eq_right hk, Int.mul_zero])]
        congr 1; funext acc k
        have hk : 2 ^ n ≤ (embedUpper k).val := embedUpper_ge_two_pow k
        dsimp only [liftUpper]
        rw [dite_eq_left hk, dite_eq_left hq]
        have hk_lt : (embedUpper k).val - 2 ^ n < workDim n := by
          change k.val + 2 ^ n - 2 ^ n < workDim n
          rw [Nat.add_sub_cancel]; exact k.isLt
        have hX : X p (embedUpper k) = X₀ p₀ k :=
          (congrArg (fun idx => X idx (embedUpper k)) hp_eq).trans (hblock p₀ k)
        have hM : M ⟨(embedUpper k).val - 2 ^ n, hk_lt⟩ q₀ = M k q₀ :=
          congrArg (fun idx => M idx q₀) (embedUpper_sub_eq k hk_lt)
        rw [hX, hM]
      have hmul2 :
          Fin.foldl (workDim (n + 1)) (fun acc k => acc + liftUpper M p k * X k q) 0 =
          Fin.foldl (workDim n) (fun acc k => acc + M p₀ k * X₀ k q₀) 0 := by
        rw [foldl_shift_upper n hn _ (fun k hk => by
          dsimp only [liftUpper]; rw [dite_eq_left hp, dite_eq_right hk, Int.zero_mul])]
        congr 1; funext acc k
        have hk : 2 ^ n ≤ (embedUpper k).val := embedUpper_ge_two_pow k
        dsimp only [liftUpper]
        rw [dite_eq_left hp, dite_eq_left hk]
        have hk_lt : (embedUpper k).val - 2 ^ n < workDim n := by
          change k.val + 2 ^ n - 2 ^ n < workDim n
          rw [Nat.add_sub_cancel]; exact k.isLt
        have hX : X (embedUpper k) q = X₀ k q₀ :=
          (congrArg (fun idx => X (embedUpper k) idx) hq_eq).trans (hblock k q₀)
        have hM : M p₀ ⟨(embedUpper k).val - 2 ^ n, hk_lt⟩ = M p₀ k :=
          congrArg (M p₀) (embedUpper_sub_eq k hk_lt)
        rw [hM, hX]
      rw [hmul1, hmul2]
    · dsimp only [liftUpper, matComm, matSub]
      rw [dite_eq_left hp, dite_eq_right hq]
      dsimp only [matMul]
      let p₀ : WorkIdx n := ⟨p.val - 2 ^ n, by
        have h := p.isLt; have hd := hdim_eq; omega⟩
      have hz1 : Fin.foldl (workDim (n + 1)) (fun acc k => acc + X p k * liftUpper M k q) 0 = 0 := by
        apply foldl_add_zero; intro k
        by_cases hk : 2 ^ n ≤ k.val
        · dsimp only [liftUpper]; rw [dite_eq_left hk, dite_eq_right hq, Int.mul_zero]
        · dsimp only [liftUpper]; rw [dite_eq_right hk, Int.mul_zero]
      have hz2 : Fin.foldl (workDim (n + 1)) (fun acc k => acc + liftUpper M p k * X k q) 0 = 0 := by
        apply foldl_add_zero; intro k
        by_cases hk : 2 ^ n ≤ k.val
        · dsimp only [liftUpper]; rw [dite_eq_left hp, dite_eq_left hk]
          let k₀ : WorkIdx n := ⟨k.val - 2 ^ n, by
            have h := k.isLt; have hd := hdim_eq; omega⟩
          by_cases hM0 : M p₀ k₀ = 0
          · rw [hM0, Int.zero_mul]
          · have hk_eq : k = embedUpper k₀ :=
              Fin.ext (by change k.val = (k.val - 2 ^ n) + 2 ^ n; omega)
            have hX0 : X k q = 0 :=
              (congrArg (fun idx => X idx q) hk_eq).trans (hsupp_row p₀ k₀ q hM0 hq)
            rw [hX0, Int.mul_zero]
        · dsimp only [liftUpper]; rw [dite_eq_left hp, dite_eq_right hk, Int.zero_mul]
      rw [hz1, hz2]; exact Int.sub_self 0
  · dsimp only [liftUpper, matComm, matSub]
    rw [dite_eq_right hp]
    dsimp only [matMul]
    have hz1 : Fin.foldl (workDim (n + 1)) (fun acc k => acc + X p k * liftUpper M k q) 0 = 0 := by
      apply foldl_add_zero; intro k
      by_cases hk : 2 ^ n ≤ k.val
      · by_cases hq : 2 ^ n ≤ q.val
        · dsimp only [liftUpper]; rw [dite_eq_left hk, dite_eq_left hq]
          let k₀ : WorkIdx n := ⟨k.val - 2 ^ n, by
            have h := k.isLt; have hd := hdim_eq; omega⟩
          let q₀ : WorkIdx n := ⟨q.val - 2 ^ n, by
            have h := q.isLt; have hd := hdim_eq; omega⟩
          by_cases hM0 : M k₀ q₀ = 0
          · rw [hM0, Int.mul_zero]
          · have hk_eq : k = embedUpper k₀ :=
              Fin.ext (by change k.val = (k.val - 2 ^ n) + 2 ^ n; omega)
            have hX0 : X p k = 0 :=
              (congrArg (X p) hk_eq).trans (hsupp_col k₀ q₀ p hM0 hp)
            rw [hX0, Int.zero_mul]
        · dsimp only [liftUpper]; rw [dite_eq_left hk, dite_eq_right hq, Int.mul_zero]
      · dsimp only [liftUpper]; rw [dite_eq_right hk, Int.mul_zero]
    have hz2 : Fin.foldl (workDim (n + 1)) (fun acc k => acc + liftUpper M p k * X k q) 0 = 0 := by
      apply foldl_add_zero; intro k
      dsimp only [liftUpper]; rw [dite_eq_right hp, Int.zero_mul]
    rw [hz1, hz2]; exact Int.sub_self 0

-- ===  ===

namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.9C START: Подъём L_0, R_0 на полукубы при обходе экваториальных граничных точек] ===

private theorem compressedR_zero_eqLow_off {n : Nat} (hn : 2 ≤ n) (q : WorkIdx (n + 1))
    (hq : q ≠ embedLower (lastLowWorkIdx n hn)) :
    let eqL := eqLowIdx n (by omega : 0 < n)
    compressedR (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ eqL q = 0 ∧
    compressedR (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ q eqL = 0 := by
  intro eqL
  have hpow : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hxor := one_xor_two_pow_sub_one hn
  have hlow_val : eqL.val + 1 = 2 ^ n - 1 := by
    dsimp only [eqL, eqLowIdx]; omega
  refine ⟨?_, ?_⟩
  · dsimp only [compressedR]
    apply ite_eq_right; intro hbeq
    have heq := beq_iff_eq.mp hbeq
    rw [Nat.xor_comm, hlow_val] at heq
    have hinv : q.val + 1 = (1 <<< 0) ^^^ (2 ^ n - 1) := by
      rw [← heq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hxor] at hinv
    exact hq (Fin.ext (by dsimp only [embedLower, lastLowWorkIdx]; omega))
  · dsimp only [compressedR]
    apply ite_eq_right; intro hbeq
    have heq := beq_iff_eq.mp hbeq
    rw [Nat.xor_comm, hlow_val, hxor] at heq
    exact hq (Fin.ext (by dsimp only [embedLower, lastLowWorkIdx]; omega))

private theorem compressedR_zero_eqHigh_off {n : Nat} (hn : 2 ≤ n) (q : WorkIdx (n + 1))
    (hq : q ≠ embedUpper (firstHighWorkIdx n hn)) :
    let eqH := eqHighIdx n (by omega : 0 < n)
    compressedR (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ eqH q = 0 ∧
    compressedR (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ q eqH = 0 := by
  intro eqH
  have hpow : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hxor := one_xor_two_pow hn
  have hhigh_val : eqH.val + 1 = 2 ^ n := by
    dsimp only [eqH, eqHighIdx]; omega
  refine ⟨?_, ?_⟩
  · dsimp only [compressedR]
    apply ite_eq_right; intro hbeq
    have heq := beq_iff_eq.mp hbeq
    rw [Nat.xor_comm, hhigh_val] at heq
    have hinv : q.val + 1 = (1 <<< 0) ^^^ (2 ^ n) := by
      rw [← heq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hxor] at hinv
    exact hq (Fin.ext (by dsimp only [embedUpper, firstHighWorkIdx]; omega))
  · dsimp only [compressedR]
    apply ite_eq_right; intro hbeq
    have heq := beq_iff_eq.mp hbeq
    rw [Nat.xor_comm, hhigh_val, hxor] at heq
    exact hq (Fin.ext (by dsimp only [embedUpper, firstHighWorkIdx]; omega))

/-- Если матрица `M` на уровне `n` не задевает граничную вершину `lastLowWorkIdx`,
    то `[R_0, liftLower M] = liftLower [R_0, M]`. -/
theorem comm_R_zero_liftLower_of_avoid_last {n : Nat} (hn : 2 ≤ n)
    (M : Mat (workDim n))
    (havoid_row : ∀ i : WorkIdx n, M (lastLowWorkIdx n hn) i = 0)
    (havoid_col : ∀ i : WorkIdx n, M i (lastLowWorkIdx n hn) = 0) :
    matComm (compressedR (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩) (liftLower M) =
      liftLower (matComm (compressedR (cubicCochainGe4 n) ⟨0, by omega⟩) M) := by
  have hpow : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  refine matComm_liftLower_of_supp_isolated hn
    (compressedR (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩)
    (compressedR (cubicCochainGe4 n) ⟨0, by omega⟩) M
    (fun i j => compressedR_lower_eq ⟨0, by omega⟩ i j) ?_ ?_
  · intro k i q hM hq
    have hi_ne : i ≠ lastLowWorkIdx n hn := fun h => hM (h ▸ havoid_col k)
    dsimp only [workDim] at hq
    by_cases hq_eq : q.val = 2 ^ n - 2
    · have hq_low : q = eqLowIdx n (by omega : 0 < n) :=
        Fin.ext (by dsimp only [eqLowIdx]; exact hq_eq)
      have hne_emb : embedLower i ≠ embedLower (lastLowWorkIdx n hn) :=
        fun h => hi_ne (embedLower_inj h)
      rw [hq_low]
      exact (compressedR_zero_eqLow_off hn (embedLower i) hne_emb).2
    · have hq_ge : 2 ^ n - 1 ≤ q.val := by omega
      exact (compressedR_lower_upperHalf_zero ⟨0, by omega⟩ i q hq_ge).1
  · intro i k p hM hp
    have hi_ne : i ≠ lastLowWorkIdx n hn := fun h => hM (h ▸ havoid_row k)
    dsimp only [workDim] at hp
    by_cases hp_eq : p.val = 2 ^ n - 2
    · have hp_low : p = eqLowIdx n (by omega : 0 < n) :=
        Fin.ext (by dsimp only [eqLowIdx]; exact hp_eq)
      have hne_emb : embedLower i ≠ embedLower (lastLowWorkIdx n hn) :=
        fun h => hi_ne (embedLower_inj h)
      rw [hp_low]
      exact (compressedR_zero_eqLow_off hn (embedLower i) hne_emb).1
    · have hp_ge : 2 ^ n - 1 ≤ p.val := by omega
      exact (compressedR_lower_upperHalf_zero ⟨0, by omega⟩ i p hp_ge).2

/-- Если матрица `M` на уровне `n` не задевает граничную вершину `firstHighWorkIdx` (`0`),
    то `[L_0, liftUpper M] = liftUpper [L_0, M]`. -/
theorem comm_L_zero_liftUpper_of_avoid_first {n : Nat} (hn : 4 ≤ n)
    (M : Mat (workDim n))
    (havoid_row : ∀ i : WorkIdx n, M (firstHighWorkIdx n (by omega)) i = 0)
    (havoid_col : ∀ i : WorkIdx n, M i (firstHighWorkIdx n (by omega)) = 0) :
    matComm (compressedL (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩) (liftUpper M) =
      liftUpper (matComm (compressedL (cubicCochainGe4 n) ⟨0, by omega⟩) M) := by
  have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  refine matComm_liftUpper_of_supp_isolated (by omega)
    (compressedL (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩)
    (compressedL (cubicCochainGe4 n) ⟨0, by omega⟩) M
    (fun i j => compressedL_upper_eq hn ⟨0, by omega⟩ i j) ?_ ?_
  · intro k i q hM hq
    have hi_ne : i ≠ firstHighWorkIdx n (by omega) := fun h => hM (h ▸ havoid_col k)
    by_cases hq_eq : q.val = 2 ^ n - 1
    · have hq_high : q = eqHighIdx n (by omega : 0 < n) :=
        Fin.ext (by dsimp only [eqHighIdx]; exact hq_eq)
      have hne_emb : embedUpper i ≠ embedUpper (firstHighWorkIdx n (by omega)) := by
        intro h; have hv := congrArg Fin.val h; dsimp only [embedUpper] at hv
        exact hi_ne (Fin.ext (by omega))
      rw [hq_high]
      exact (compressedL_zero_eqHigh_off (by omega) (embedUpper i) hne_emb).2
    · have hq_le : q.val ≤ 2 ^ n - 2 := by omega
      exact (compressedL_upper_lowerHalf_zero ⟨0, by omega⟩ i q hq_le).1
  · intro i k p hM hp
    have hi_ne : i ≠ firstHighWorkIdx n (by omega) := fun h => hM (h ▸ havoid_row k)
    by_cases hp_eq : p.val = 2 ^ n - 1
    · have hp_high : p = eqHighIdx n (by omega : 0 < n) :=
        Fin.ext (by dsimp only [eqHighIdx]; exact hp_eq)
      have hne_emb : embedUpper i ≠ embedUpper (firstHighWorkIdx n (by omega)) := by
        intro h; have hv := congrArg Fin.val h; dsimp only [embedUpper] at hv
        exact hi_ne (Fin.ext (by omega))
      rw [hp_high]
      exact (compressedL_zero_eqHigh_off (by omega) (embedUpper i) hne_emb).1
    · have hp_le : p.val ≤ 2 ^ n - 2 := by omega
      exact (compressedL_upper_lowerHalf_zero ⟨0, by omega⟩ i p hp_le).2

/-- Если матрица `M` на уровне `n` не задевает граничную вершину `firstHighWorkIdx` (`0`),
    то `[R_0, liftUpper M] = liftUpper [R_0, M]`. -/
theorem comm_R_zero_liftUpper_of_avoid_first {n : Nat} (hn : 4 ≤ n)
    (M : Mat (workDim n))
    (havoid_row : ∀ i : WorkIdx n, M (firstHighWorkIdx n (by omega)) i = 0)
    (havoid_col : ∀ i : WorkIdx n, M i (firstHighWorkIdx n (by omega)) = 0) :
    matComm (compressedR (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩) (liftUpper M) =
      liftUpper (matComm (compressedR (cubicCochainGe4 n) ⟨0, by omega⟩) M) := by
  have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  refine matComm_liftUpper_of_supp_isolated (by omega)
    (compressedR (cubicCochainGe4 (n + 1)) ⟨0, Nat.zero_lt_succ n⟩)
    (compressedR (cubicCochainGe4 n) ⟨0, by omega⟩) M
    (fun i j => compressedR_upper_eq hn ⟨0, by omega⟩ i j) ?_ ?_
  · intro k i q hM hq
    have hi_ne : i ≠ firstHighWorkIdx n (by omega) := fun h => hM (h ▸ havoid_col k)
    by_cases hq_eq : q.val = 2 ^ n - 1
    · have hq_high : q = eqHighIdx n (by omega : 0 < n) :=
        Fin.ext (by dsimp only [eqHighIdx]; exact hq_eq)
      have hne_emb : embedUpper i ≠ embedUpper (firstHighWorkIdx n (by omega)) := by
        intro h; have hv := congrArg Fin.val h; dsimp only [embedUpper] at hv
        exact hi_ne (Fin.ext (by omega))
      rw [hq_high]
      exact (compressedR_zero_eqHigh_off (by omega) (embedUpper i) hne_emb).2
    · have hq_le : q.val ≤ 2 ^ n - 2 := by omega
      exact (compressedR_upper_lowerHalf_zero ⟨0, by omega⟩ i q hq_le).1
  · intro i k p hM hp
    have hi_ne : i ≠ firstHighWorkIdx n (by omega) := fun h => hM (h ▸ havoid_row k)
    by_cases hp_eq : p.val = 2 ^ n - 1
    · have hp_high : p = eqHighIdx n (by omega : 0 < n) :=
        Fin.ext (by dsimp only [eqHighIdx]; exact hp_eq)
      have hne_emb : embedUpper i ≠ embedUpper (firstHighWorkIdx n (by omega)) := by
        intro h; have hv := congrArg Fin.val h; dsimp only [embedUpper] at hv
        exact hi_ne (Fin.ext (by omega))
      rw [hp_high]
      exact (compressedR_zero_eqHigh_off (by omega) (embedUpper i) hne_emb).1
    · have hp_le : p.val ≤ 2 ^ n - 2 := by omega
      exact (compressedR_upper_lowerHalf_zero ⟨0, by omega⟩ i p hp_le).2

-- === ===

namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.9D START: Склейка всех 2^{n+1}-2 вершин W_{n+1} из полукубов и экватора] ===

/-- Любая вершина `x : WorkIdx (n + 1)` лежит либо в нижнем полукубе (`embedLower u`),
    либо на нижней экваториальной точке (`eqLowIdx n`), либо на верхней экваториальной
    точке (`eqHighIdx n`), либо в верхнем полукубе (`embedUpper u`). -/
theorem workIdx_succ_cases {n : Nat} (hn : 2 ≤ n) (x : WorkIdx (n + 1)) :
    (∃ u : WorkIdx n, x = embedLower u) ∨
    x = eqLowIdx n (by omega : 0 < n) ∨
    x = eqHighIdx n (by omega : 0 < n) ∨
    (∃ u : WorkIdx n, x = embedUpper u) := by
  have hpow : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hdim : workDim (n + 1) = 2 ^ n + 2 ^ n - 2 := by
    dsimp only [workDim]; rw [Nat.pow_succ, Nat.mul_two]
  by_cases h1 : x.val < 2 ^ n - 2
  · exact Or.inl ⟨⟨x.val, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : x.val = 2 ^ n - 2
    · exact Or.inr (Or.inl (Fin.ext h2))
    · by_cases h3 : x.val = 2 ^ n - 1
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
      · have hx := x.isLt
        have hd := hdim
        refine Or.inr (Or.inr (Or.inr ⟨⟨x.val - 2 ^ n, ?_⟩, Fin.ext ?_⟩))
        · dsimp only [workDim]; omega
        · change x.val = (x.val - 2 ^ n) + 2 ^ n; omega

/-- Непустота множества генераторов `CompressedGen (cubicCochainGe4 m)` при `1 ≤ m`. -/
theorem compressedGen_ge4_nonempty {m : Nat} (hm : 1 ≤ m) :
    ∃ G : Mat (workDim m), CompressedGen (cubicCochainGe4 m) G :=
  ⟨compressedL (cubicCochainGe4 m) ⟨0, hm⟩, CompressedGen.left ⟨0, hm⟩⟩

private theorem dyadic_reach_of_unit {m : Nat} (Gen : Mat (workDim m) → Prop)
    {u v : WorkIdx m} (h : DyadicLieSpan Gen (elemSkew u v)) :
    DyadicSkewReach Gen u v :=
  ⟨0, by
    have h1 : matSmul (Int.ofNat (2 ^ 0)) (elemSkew u v) = elemSkew u v := by
      funext p q; dsimp only [matSmul]; change (1 : Int) * _ = _; omega
    rw [h1]; exact h⟩

/-- **Теорема полной склейки слоя $W_{n+1}$ (`n ≥ 4`):**
    если нижний полукуб `embedLower` и верхний полукуб `embedUpper` связны внутри себя
    в графе `DyadicSkewReach (CompressedGen (cubicCochainGe4 (n + 1)))` и на обоих
    полукубах присутствуют картановские диагонали `elemDiag`,
    то **любые две вершины `x, y : WorkIdx (n + 1)`** достижимы друг из друга. -/
theorem reach_succ_of_halves_and_diag {n : Nat} (hn : 4 ≤ n)
    (hlow_conn : ∀ u v : WorkIdx n,
      DyadicSkewReach (CompressedGen (cubicCochainGe4 (n + 1)))
        (embedLower u) (embedLower v))
    (hhigh_conn : ∀ u v : WorkIdx n,
      DyadicSkewReach (CompressedGen (cubicCochainGe4 (n + 1)))
        (embedUpper u) (embedUpper v))
    (hdiag_low : ∀ a b : WorkIdx n, a ≠ b →
      DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1)))
        (elemDiag (embedLower a) (embedLower b)))
    (hdiag_high : ∀ a b : WorkIdx n, a ≠ b →
      DyadicLieSpan (CompressedGen (cubicCochainGe4 (n + 1)))
        (elemDiag (embedUpper a) (embedUpper b))) :
    ∀ x y : WorkIdx (n + 1),
      DyadicSkewReach (CompressedGen (cubicCochainGe4 (n + 1))) x y := by
  have hn1 : 1 ≤ n + 1 := by omega
  have hn2 : 2 ≤ n := by omega
  have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  let G := CompressedGen (cubicCochainGe4 (n + 1))
  let hne := compressedGen_ge4_nonempty (m := n + 1) hn1
  let vLow := lastLowWorkIdx n hn2
  let wLow : WorkIdx n := ⟨0, by dsimp only [workDim]; omega⟩
  let uLow : WorkIdx n := ⟨1, by dsimp only [workDim]; omega⟩
  let vHigh := firstHighWorkIdx n hn2
  -- 1. Присоединение нижней экваториальной точки `eqLowIdx` к `embedLower vLow`:
  have heqL_vLow : DyadicSkewReach G (eqLowIdx n (by omega)) (embedLower vLow) :=
    dyadic_reach_of_unit G (equator_low_skew_edge hn hdiag_low)
  -- 2. Присоединение верхней экваториальной точки `eqHighIdx` к `embedUpper vHigh`:
  have heqH_vHigh : DyadicSkewReach G (eqHighIdx n (by omega)) (embedUpper vHigh) :=
    dyadic_reach_of_unit G (equator_high_skew_edge hn hdiag_high)
  -- 3. Межполукубный мост `embedUpper uLow ~ embedLower vLow`:
  have hne_uv : uLow ≠ vLow := fun h => by
    have hv := congrArg Fin.val h
    change (1 : Nat) = 2 ^ n - 3 at hv; omega
  have hne_uw : uLow ≠ wLow := fun h => by
    have hv := congrArg Fin.val h
    change (1 : Nat) = 0 at hv; omega
  have hne_vw : vLow ≠ wLow := fun h => by
    have hv := congrArg Fin.val h
    change 2 ^ n - 3 = 0 at hv; omega
  have hbridge : DyadicSkewReach G (embedUpper uLow) (embedLower vLow) :=
    dyadic_reach_of_unit G
      (bridge_skew_upper_lower (hn := hn) uLow vLow wLow hne_uv hne_uw hne_vw
        (dyadic_reach_implies_unit (hlow_conn uLow vLow))
        (hdiag_low vLow wLow hne_vw))
  -- 4. Сведение произвольной вершины `z : WorkIdx (n + 1)` к корневой `embedLower vLow`:
  have to_root : ∀ z : WorkIdx (n + 1), DyadicSkewReach G z (embedLower vLow) := by
    intro z
    rcases workIdx_succ_cases hn2 z with ⟨u, rfl⟩ | rfl | rfl | ⟨u, rfl⟩
    · exact hlow_conn u vLow
    · exact heqL_vLow
    · exact dyadic_reach_trans hne heqH_vHigh
        (dyadic_reach_trans hne (hhigh_conn vHigh uLow) hbridge)
    · exact dyadic_reach_trans hne (hhigh_conn u uLow) hbridge
  intro x y
  exact dyadic_reach_trans hne (to_root x) (dyadic_reach_symm (to_root y))

-- === ===
-- === [TRANSPORT-BLOCK 7.10A-1 START: Коцепь F_sl (ε = 1), редукция полукубов и экваториальная антисимметрия] ===

/-- Коцепь Фазы III (`ε = 1`) в размерности `n`: `F_sl(x, y) = (-1)^{x_0 y_0 ⊕ x_0 y_1 y_2}`.
    Добавление билинейного члена `x_0 y_0` не меняет 3-кограницу `∂F_sl = ∂D_{0,1,2}`,
    но разрушает `D`-инвариантность (`L_0^T D + D L_0 ≠ 0`) и делает `L_0` антисимметричным
    на обоих экваториальных стыках. -/
def slTwistCochainGe4 (n : Nat) : Cochain2 n :=
  fun x y =>
    let b0 := (x.val &&& 1) &&& (y.val &&& 1)
    let b1 := (x.val &&& 1) &&& ((y.val >>> 1) &&& 1) &&& ((y.val >>> 2) &&& 1)
    if (b0 ^^^ b1) == 1 then -1 else 1

/-- Прямая редукция `slTwistCochainGe4 (n + 1)` на верхнем полукубе к уровню `n` (`n ≥ 4`). -/
theorem slTwistCochainGe4_upper_to_n {n : Nat} (hn : 4 ≤ n) (x y : Nat)
    (hx : x < 2 ^ n) (_hy : y < 2 ^ n) :
    slTwistCochainGe4 (n + 1) ⟨x, Nat.lt_trans hx (two_pow_lt_two_pow_succ n)⟩
      ⟨y + 2 ^ n, by
        have : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
        rw [Nat.pow_succ]; omega⟩ =
    slTwistCochainGe4 n ⟨x, hx⟩ ⟨y, _hy⟩ := by
  dsimp only [slTwistCochainGe4]
  have hn1 : 1 < n := by omega
  have hn2 : 2 < n := by omega
  have hb0 : (y + 2 ^ n) &&& 1 = y &&& 1 := by
    have hsub0 : n = (n - 1) + 1 := by omega
    rw [hsub0]; exact and_one_add_two_pow_succ y (n - 1)
  have hb1 : ((y + 2 ^ n) >>> 1) &&& 1 = (y >>> 1) &&& 1 := by
    rw [shiftRight_add_two_pow_of_lt hn1 y]
    have hsub1 : n - 1 = (n - 2) + 1 := by omega
    rw [hsub1]; exact and_one_add_two_pow_succ (y >>> 1) (n - 2)
  have hb2 : ((y + 2 ^ n) >>> 2) &&& 1 = (y >>> 2) &&& 1 := by
    rw [shiftRight_add_two_pow_of_lt hn2 y]
    have hsub2 : n - 2 = (n - 3) + 1 := by omega
    rw [hsub2]; exact and_one_add_two_pow_succ (y >>> 2) (n - 3)
  rw [hb0, hb1, hb2]

private theorem slTwistCochainGe4_first_upper {n : Nat} (hn : 1 ≤ n) (x y : Nat)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    slTwistCochainGe4 (n + 1)
      ⟨x + 2 ^ n, by
        have : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
        rw [Nat.pow_succ]; omega⟩
      ⟨y, Nat.lt_trans hy (two_pow_lt_two_pow_succ n)⟩ =
    slTwistCochainGe4 n ⟨x, hx⟩ ⟨y, hy⟩ := by
  dsimp only [slTwistCochainGe4]
  have hsub : n = (n - 1) + 1 := by omega
  have hb0 : (x + 2 ^ n) &&& 1 = x &&& 1 := by
    rw [hsub]; exact and_one_add_two_pow_succ x (n - 1)
  rw [hb0]

theorem sl_compressedL_lower_eq {n : Nat} (a : Fin n) (i j : WorkIdx n) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (slTwistCochainGe4 (n + 1)) a' (embedLower i) (embedLower j) =
      compressedL (slTwistCochainGe4 n) a i j := by
  intro a'
  dsimp only [compressedL, embedLower, slTwistCochainGe4, a']

theorem sl_compressedR_lower_eq {n : Nat} (b : Fin n) (i j : WorkIdx n) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (slTwistCochainGe4 (n + 1)) b' (embedLower i) (embedLower j) =
      compressedR (slTwistCochainGe4 n) b i j := by
  intro b'
  dsimp only [compressedR, embedLower, slTwistCochainGe4, b']

theorem sl_compressedL_upper_eq {n : Nat} (hn : 4 ≤ n) (a : Fin n) (i j : WorkIdx n) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (slTwistCochainGe4 (n + 1)) a' (embedUpper i) (embedUpper j) =
      compressedL (slTwistCochainGe4 n) a i j := by
  intro a'
  dsimp only [compressedL, embedUpper]
  have : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  have hj : j.val + 1 < 2 ^ n := by have h := j.isLt; dsimp only [workDim] at h; omega
  have hea : 1 <<< a.val < 2 ^ n := shiftLeft_lt_two_pow_of_lt a.isLt
  have hadd : j.val + 2 ^ n + 1 = (j.val + 1) + 2 ^ n := by omega
  have hxor : (1 <<< a.val) ^^^ (j.val + 2 ^ n + 1) =
      ((1 <<< a.val) ^^^ (j.val + 1)) + 2 ^ n := by
    rw [hadd]; exact xor_add_two_pow_of_lt a.isLt hj
  by_cases hcond : ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1
  · have hcond' : ((1 <<< a'.val) ^^^ (j.val + 2 ^ n + 1)) = i.val + 2 ^ n + 1 := by
      dsimp only [a']; rw [hxor, hcond]; omega
    rw [ite_eq_left (beq_iff_eq.mpr hcond'), ite_eq_left (beq_iff_eq.mpr hcond)]
    have hidx : (⟨j.val + 2 ^ n + 1, by
        have h := j.isLt; dsimp only [workDim] at h
        rw [Nat.pow_succ]; omega⟩ : CubeIdx (n + 1)) =
      ⟨(j.val + 1) + 2 ^ n, by rw [Nat.pow_succ]; omega⟩ :=
      Fin.ext hadd
    rw [hidx]
    exact slTwistCochainGe4_upper_to_n hn (1 <<< a.val) (j.val + 1) hea hj
  · have hcond' : ((1 <<< a'.val) ^^^ (j.val + 2 ^ n + 1)) ≠ i.val + 2 ^ n + 1 := by
      dsimp only [a']; rw [hxor]; omega
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hcond'),
        ite_eq_right (by rw [beq_iff_eq]; exact hcond)]

theorem sl_compressedR_upper_eq {n : Nat} (_hn : 4 ≤ n) (b : Fin n) (i j : WorkIdx n) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (slTwistCochainGe4 (n + 1)) b' (embedUpper i) (embedUpper j) =
      compressedR (slTwistCochainGe4 n) b i j := by
  intro b'
  dsimp only [compressedR, embedUpper]
  have : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  have hj : j.val + 1 < 2 ^ n := by have h := j.isLt; dsimp only [workDim] at h; omega
  have heb : 1 <<< b.val < 2 ^ n := shiftLeft_lt_two_pow_of_lt b.isLt
  have hadd : j.val + 2 ^ n + 1 = (j.val + 1) + 2 ^ n := by omega
  have hxor : (j.val + 2 ^ n + 1) ^^^ (1 <<< b.val) =
      ((j.val + 1) ^^^ (1 <<< b.val)) + 2 ^ n := by
    rw [Nat.xor_comm, hadd, xor_add_two_pow_of_lt b.isLt hj, Nat.xor_comm]
  by_cases hcond : ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1
  · have hcond' : ((j.val + 2 ^ n + 1) ^^^ (1 <<< b'.val)) = i.val + 2 ^ n + 1 := by
      dsimp only [b']; rw [hxor, hcond]; omega
    rw [ite_eq_left (beq_iff_eq.mpr hcond'), ite_eq_left (beq_iff_eq.mpr hcond)]
    have hidx : (⟨j.val + 2 ^ n + 1, by
        have h := j.isLt; dsimp only [workDim] at h
        rw [Nat.pow_succ]; omega⟩ : CubeIdx (n + 1)) =
      ⟨(j.val + 1) + 2 ^ n, by rw [Nat.pow_succ]; omega⟩ :=
      Fin.ext hadd
    rw [hidx]
    exact slTwistCochainGe4_first_upper (by omega) (j.val + 1) (1 <<< b.val) hj heb
  · have hcond' : ((j.val + 2 ^ n + 1) ^^^ (1 <<< b'.val)) ≠ i.val + 2 ^ n + 1 := by
      dsimp only [b']; rw [hxor]; omega
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hcond'),
        ite_eq_right (by rw [beq_iff_eq]; exact hcond)]

-- ===
namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.10B START: База n = 4 для F_sl (slTwistCochainGe4 4)] ===

abbrev slGen4 := CompressedGen (slTwistCochainGe4 4)

def slL4 (a : Fin 4) : Mat (workDim 4) := compressedL (slTwistCochainGe4 4) a
def slR4 (b : Fin 4) : Mat (workDim 4) := compressedR (slTwistCochainGe4 4) b

theorem slL4_in_span (a : Fin 4) : DyadicLieSpan slGen4 (slL4 a) :=
  DyadicLieSpan.of_gen (CompressedGen.left a)

theorem slR4_in_span (b : Fin 4) : DyadicLieSpan slGen4 (slR4 b) :=
  DyadicLieSpan.of_gen (CompressedGen.right b)

theorem sl_gen4_nonempty : ∃ G : Mat (workDim 4), slGen4 G :=
  ⟨slL4 0, CompressedGen.left 0⟩

def slQ4_0 : Mat (workDim 4) := matSub (slL4 0) (slR4 0)

theorem slQ4_0_in_span : DyadicLieSpan slGen4 slQ4_0 := by
  have hq : slQ4_0 = matAdd (slL4 0) (matSmul (-1) (slR4 0)) := by
    funext i j; dsimp only [slQ4_0, matSub, matAdd, matSmul]; omega
  rw [hq]
  exact DyadicLieSpan.add (slL4_in_span 0) (DyadicLieSpan.smul (-1) (slR4_in_span 0))

/-- Перевод принадлежности `elemSkew u v ∈ DyadicLieSpan slGen4` в `DyadicSkewReach` уровня `k = 0`. -/
theorem sl4_skewReach_of_span {u v : WorkIdx 4}
    (h : DyadicLieSpan slGen4 (elemSkew u v)) :
    DyadicSkewReach slGen4 u v := by
  refine ⟨0, ?_⟩
  have h1 : matSmul (Int.ofNat (2 ^ 0)) (elemSkew u v) = elemSkew u v := by
    funext i j; dsimp only [matSmul]; change (1 : Int) * _ = _; omega
  rw [h1]; exact h

/-- Шаг 1: На `W_4` оператор `Q_0 = L_0 - R_0` сосредоточен на паре `(5, 6)` (`y ∈ {6, 7}`,
    тогда как пара `(14, 15)` обрезается верхним полюсом `15`):
    `Q_0 = 2 • elemSkew 5 6`, откуда `elemSkew 5 6 ∈ DyadicLieSpan slGen4`. -/
theorem sl4_elemSkew_5_6_in_span :
    DyadicLieSpan slGen4 (elemSkew (wIdx4 5) (wIdx4 6)) := by
  have hval : slQ4_0 = matSmul 2 (elemSkew (wIdx4 5) (wIdx4 6)) := by
    funext i j; revert i j; decide
  have hq := slQ4_0_in_span
  rw [hval] at hq
  exact DyadicLieSpan.div2 hq

/-- Шаг 2: Полюсной перенос базового ребра `5 ~ 6` вдоль оси `L_3` порождает
    корневой симметрический генератор `[L_3, elemSkew 5 6] = elemSym 6 13`
    и стартовое ребро достижимости `DyadicSkewReach slGen4 5 6`. -/
theorem sl4_sym_6_13_and_skew_5_6 :
    DyadicLieSpan slGen4 (elemSym (wIdx4 6) (wIdx4 13)) ∧
    DyadicSkewReach slGen4 (wIdx4 5) (wIdx4 6) := by
  have hval : matComm (slL4 3) (elemSkew (wIdx4 5) (wIdx4 6)) =
      elemSym (wIdx4 6) (wIdx4 13) := by
    funext i j; revert i j; decide
  have hsym : DyadicLieSpan slGen4 (elemSym (wIdx4 6) (wIdx4 13)) := by
    rw [← hval]
    exact DyadicLieSpan.comm (slL4_in_span 3) sl4_elemSkew_5_6_in_span
  exact ⟨hsym, sl4_skewReach_of_span sl4_elemSkew_5_6_in_span⟩

/-- Шаг 3 (положительный перенос): `[X, M] = elemSkew u v → DyadicSkewReach slGen4 u v`. -/
theorem sl4_reach_of_comm {X M : Mat (workDim 4)}
    (hX : DyadicLieSpan slGen4 X) (hM : DyadicLieSpan slGen4 M)
    (u v : WorkIdx 4)
    (heq : matComm X M = elemSkew u v := by funext i j; try dsimp; revert i j; decide) :
    DyadicSkewReach slGen4 u v := by
  apply sl4_skewReach_of_span
  rw [← heq]
  exact DyadicLieSpan.comm hX hM

/-- Шаг 3 (отрицательный перенос): `[X, M] = -1 • elemSkew u v → DyadicSkewReach slGen4 u v`. -/
theorem sl4_reach_of_comm_neg {X M : Mat (workDim 4)}
    (hX : DyadicLieSpan slGen4 X) (hM : DyadicLieSpan slGen4 M)
    (u v : WorkIdx 4)
    (heq : matComm X M = matSmul (-1) (elemSkew u v) := by funext i j; try dsimp; revert i j; decide) :
    DyadicSkewReach slGen4 u v := by
  apply sl4_skewReach_of_span
  have hc := DyadicLieSpan.comm hX hM
  rw [heq] at hc
  have hpos : matSmul (-1) (matSmul (-1) (elemSkew u v)) = elemSkew u v := by
    funext i j; dsimp only [matSmul]; omega
  have hc2 := DyadicLieSpan.smul (-1) hc
  rw [hpos] at hc2
  exact hc2

namespace CliffordOdd.SkewTransport

-- === [TRANSPORT-BLOCK 7.10C-1a START: Унитарное извлечение и дизъюнктный коммутатор] ===

theorem sl4_span_of_comm_unit {X Y M : Mat (workDim 4)} (s : Int)
    (hs : s = 1 ∨ s = (-1) ∨ s = 2 ∨ s = (-2))
    (hX : DyadicLieSpan slGen4 X) (hY : DyadicLieSpan slGen4 Y)
    (heq : matComm X Y = matSmul s M) :
    DyadicLieSpan slGen4 M := by
  have hc := DyadicLieSpan.comm hX hY
  rw [heq] at hc
  rcases hs with rfl | rfl | rfl | rfl
  · have h1 : matSmul 1 M = M := by funext i j; dsimp only [matSmul]; omega
    rw [h1] at hc; exact hc
  · have hneg : matSmul (-1) (matSmul (-1) M) = M := by funext i j; dsimp only [matSmul]; omega
    have hc2 := DyadicLieSpan.smul (-1) hc
    rw [hneg] at hc2; exact hc2
  · exact DyadicLieSpan.div2 hc
  · have hpos : matSmul (-1) (matSmul (-2) M) = matSmul 2 M := by
      funext i j; dsimp only [matSmul]; omega
    have hc2 := DyadicLieSpan.smul (-1) hc
    rw [hpos] at hc2
    exact DyadicLieSpan.div2 hc2

theorem comm_elemSym_elemSkew_disjoint {m : Nat} (a b c d : Fin m)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    matComm (elemSym a b) (elemSkew c d) = fun _ _ => 0 := by
  funext i j
  change matMul (matAdd (elemE a b) (elemE b a)) (matSub (elemE c d) (elemE d c)) i j -
         matMul (matSub (elemE c d) (elemE d c)) (matAdd (elemE a b) (elemE b a)) i j = 0
  rw [matMul_add_sub_bilin, matMul_sub_add_bilin,
      matMul_elemE_ne a b c d i j hbc, matMul_elemE_ne a b d c i j hbd,
      matMul_elemE_ne b a c d i j hac, matMul_elemE_ne b a d c i j had,
      matMul_elemE_ne c d a b i j had.symm, matMul_elemE_ne c d b a i j hbd.symm,
      matMul_elemE_ne d c a b i j hac.symm, matMul_elemE_ne d c b a i j hbc.symm]
  rfl

-- === [TRANSPORT-BLOCK 7.10C-2a START: Остовная звезда вершины 13 (часть 1)] ===

theorem sl4_unit_comm_span {X Y M : Mat (workDim 4)}
    (hX : DyadicLieSpan slGen4 X) (hY : DyadicLieSpan slGen4 Y)
    (heq : matComm X Y = matSmul 1 M := by funext i j; revert i j; decide) :
    DyadicLieSpan slGen4 M := by
  have hc := DyadicLieSpan.comm hX hY
  rw [heq] at hc
  have h1 : matSmul 1 M = M := by funext i j; dsimp only [matSmul]; omega
  rw [h1] at hc; exact hc

theorem sl4_neg_comm_span {X Y M : Mat (workDim 4)}
    (hX : DyadicLieSpan slGen4 X) (hY : DyadicLieSpan slGen4 Y)
    (heq : matComm X Y = matSmul (-1) M := by funext i j; revert i j; decide) :
    DyadicLieSpan slGen4 M := by
  have hc := DyadicLieSpan.comm hX hY
  rw [heq] at hc
  have h1 : matSmul (-1) (matSmul (-1) M) = M := by funext i j; dsimp only [matSmul]; omega
  have hc2 := DyadicLieSpan.smul (-1) hc
  rw [h1] at hc2; exact hc2

theorem sl4_sym_6_13 : DyadicLieSpan slGen4 (elemSym (wIdx4 6) (wIdx4 13)) :=
  sl4_sym_6_13_and_skew_5_6.1

theorem sl4_reach_5_6 : DyadicSkewReach slGen4 (wIdx4 5) (wIdx4 6) :=
  sl4_sym_6_13_and_skew_5_6.2

theorem sl4_shift_1_56 :
    DyadicLieSpan slGen4 (matSub (elemSym (wIdx4 3) (wIdx4 6)) (elemSym (wIdx4 4) (wIdx4 5))) :=
  sl4_unit_comm_span (slL4_in_span 1) sl4_elemSkew_5_6_in_span

theorem sl4_shift_2_56 :
    DyadicLieSpan slGen4 (matSub (elemSym (wIdx4 1) (wIdx4 6)) (elemSym (wIdx4 2) (wIdx4 5))) :=
  sl4_unit_comm_span (slL4_in_span 2) sl4_elemSkew_5_6_in_span

theorem sl4_reach_3_13 : DyadicSkewReach slGen4 (wIdx4 3) (wIdx4 13) :=
  sl4_skewReach_of_span (sl4_unit_comm_span sl4_shift_1_56 sl4_sym_6_13)

theorem sl4_reach_1_13 : DyadicSkewReach slGen4 (wIdx4 1) (wIdx4 13) :=
  sl4_skewReach_of_span (sl4_unit_comm_span sl4_shift_2_56 sl4_sym_6_13)

theorem sl4_reach_4_13 : DyadicSkewReach slGen4 (wIdx4 4) (wIdx4 13) :=
  sl4_skewReach_of_span (sl4_unit_comm_span (slL4_in_span 0) (dyadic_reach_implies_unit sl4_reach_3_13))

theorem sl4_reach_2_13 : DyadicSkewReach slGen4 (wIdx4 2) (wIdx4 13) :=
  sl4_skewReach_of_span (sl4_unit_comm_span (slL4_in_span 0) (dyadic_reach_implies_unit sl4_reach_1_13))

-- === [TRANSPORT-BLOCK 7.10C-2b START: Замыкание остовного дерева базы n = 4 (sl4_reach_all)] ===

theorem sl4_sym_1_11 : DyadicLieSpan slGen4 (elemSym (wIdx4 1) (wIdx4 11)) :=
  sl4_neg_comm_span (slL4_in_span 1) (dyadic_reach_implies_unit sl4_reach_1_13)

theorem sl4_sym_3_9 : DyadicLieSpan slGen4 (elemSym (wIdx4 3) (wIdx4 9)) :=
  sl4_neg_comm_span (slL4_in_span 2) (dyadic_reach_implies_unit sl4_reach_3_13)

theorem sl4_sym_11_13 : DyadicLieSpan slGen4 (elemSym (wIdx4 11) (wIdx4 13)) :=
  sl4_unit_comm_span sl4_sym_1_11 (dyadic_reach_implies_unit sl4_reach_1_13)

theorem sl4_sym_9_13 : DyadicLieSpan slGen4 (elemSym (wIdx4 9) (wIdx4 13)) :=
  sl4_unit_comm_span sl4_sym_3_9 (dyadic_reach_implies_unit sl4_reach_3_13)

theorem sl4_sym_12_13 : DyadicLieSpan slGen4 (elemSym (wIdx4 12) (wIdx4 13)) :=
  sl4_unit_comm_span (slL4_in_span 0) sl4_sym_11_13

theorem sl4_sym_10_13 : DyadicLieSpan slGen4 (elemSym (wIdx4 10) (wIdx4 13)) :=
  sl4_unit_comm_span (slL4_in_span 0) sl4_sym_9_13

theorem sl4_reach_11_12 : DyadicSkewReach slGen4 (wIdx4 11) (wIdx4 12) :=
  sl4_skewReach_of_span (sl4_unit_comm_span (slL4_in_span 1) sl4_sym_12_13)

theorem sl4_reach_9_10 : DyadicSkewReach slGen4 (wIdx4 9) (wIdx4 10) :=
  sl4_skewReach_of_span (sl4_unit_comm_span (slL4_in_span 2) sl4_sym_10_13)

theorem sl4_sym_1_9 : DyadicLieSpan slGen4 (elemSym (wIdx4 1) (wIdx4 9)) :=
  sl4_neg_comm_span sl4_sym_9_13 (dyadic_reach_implies_unit sl4_reach_1_13)

theorem sl4_sym_1_10 : DyadicLieSpan slGen4 (elemSym (wIdx4 1) (wIdx4 10)) :=
  sl4_neg_comm_span sl4_sym_10_13 (dyadic_reach_implies_unit sl4_reach_1_13)

theorem sl4_sym_2_12 : DyadicLieSpan slGen4 (elemSym (wIdx4 2) (wIdx4 12)) :=
  sl4_neg_comm_span sl4_sym_12_13 (dyadic_reach_implies_unit sl4_reach_2_13)

theorem sl4_reach_1_7 : DyadicSkewReach slGen4 (wIdx4 1) (wIdx4 7) :=
  sl4_skewReach_of_span (sl4_neg_comm_span (slL4_in_span 1) sl4_sym_1_9)

theorem sl4_reach_1_8 : DyadicSkewReach slGen4 (wIdx4 1) (wIdx4 8) :=
  sl4_skewReach_of_span (sl4_neg_comm_span (slL4_in_span 1) sl4_sym_1_10)

theorem sl4_reach_0_12 : DyadicSkewReach slGen4 (wIdx4 0) (wIdx4 12) :=
  sl4_skewReach_of_span (sl4_unit_comm_span (slL4_in_span 1) sl4_sym_2_12)



-- === [TRANSPORT-BLOCK 7.10C-3 START: Полная связность базы n = 4 (sl4_reach_all) и базис Шевалле] ===

private theorem val_eq_13_of_ne (k : Nat) (hk : k < 14)
    (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ 2) (h3 : k ≠ 3) (h4 : k ≠ 4)
    (h5 : k ≠ 5) (h6 : k ≠ 6) (h7 : k ≠ 7) (h8 : k ≠ 8) (h9 : k ≠ 9)
    (h10 : k ≠ 10) (h11 : k ≠ 11) (h12 : k ≠ 12) : k = 13 := by omega

private theorem sl4_reach_of_sym {a b c : WorkIdx 4}
    (h1 : DyadicLieSpan slGen4 (elemSym a b))
    (h2 : DyadicLieSpan slGen4 (elemSym b c))
    (heq : matComm (elemSym a b) (elemSym b c) = matSmul 1 (elemSkew a c) := by
      funext i j; revert i j; decide) :
    DyadicSkewReach slGen4 a c :=
  sl4_skewReach_of_span (sl4_unit_comm_span h1 h2 heq)

theorem sl4_sym_13_6 : DyadicLieSpan slGen4 (elemSym (wIdx4 13) (wIdx4 6)) := by
  rw [elemSym_symm]; exact sl4_sym_6_13

theorem sl4_sym_1_6 : DyadicLieSpan slGen4 (elemSym (wIdx4 1) (wIdx4 6)) := by
  have h6_1_sym : DyadicLieSpan slGen4 (elemSym (wIdx4 6) (wIdx4 1)) :=
    dyadic_sym_transport (by decide) (by decide) (by decide) sl4_sym_6_13 (dyadic_reach_symm sl4_reach_1_13)
  rw [elemSym_symm]; exact h6_1_sym

theorem sl4_reach_9_6 : DyadicSkewReach slGen4 (wIdx4 9) (wIdx4 6) :=
  sl4_skewReach_of_span (sl4_unit_comm_span (slL4_in_span 3) sl4_sym_1_6)

theorem sl4_reach_11_6 : DyadicSkewReach slGen4 (wIdx4 11) (wIdx4 6) :=
  sl4_reach_of_sym sl4_sym_11_13 sl4_sym_13_6

theorem sl4_reach_6_13 : DyadicSkewReach slGen4 (wIdx4 6) (wIdx4 13) := by
theorem sl4_reach_6_13 : DyadicSkewReach slGen4 (wIdx4 6) (wIdx4 13) := by
  have h5_13 : DyadicLieSpan slGen4 (elemSym (wIdx4 5) (wIdx4 13)) :=
    dyadic_sym_transport_left (a := wIdx4 6) (b := wIdx4 13) (c := wIdx4 5)
      (by decide) (by decide) (by decide) sl4_sym_6_13 (dyadic_reach_symm sl4_reach_5_6)
  have h5_6 : DyadicLieSpan slGen4 (elemSym (wIdx4 5) (wIdx4 6)) :=
    dyadic_sym_transport (a := wIdx4 5) (b := wIdx4 13) (c := wIdx4 6)
      (by decide) (by decide) (by decide) h5_13
      (dyadic_reach_of_two_sym (by decide) (by decide) (by decide) h5_13 sl4_sym_13_6)
  exact dyadic_reach_symm
    (dyadic_reach_of_sym_L_pole_same (slTwistCochainGe4 4) 3 (wIdx4 5) (wIdx4 6) (wIdx4 13) 1 (Or.inl rfl)
      h5_6 (by decide) (by decide) (by decide) (by decide))

private theorem sl4_to_root13 (x : WorkIdx 4) : DyadicSkewReach slGen4 x (wIdx4 13) :=
  let h6  := sl4_reach_6_13
  let h9  := dyadic_reach_trans sl_gen4_nonempty sl4_reach_9_6 h6
  let h11 := dyadic_reach_trans sl_gen4_nonempty sl4_reach_11_6 h6
  let h12 := dyadic_reach_trans sl_gen4_nonempty (dyadic_reach_symm sl4_reach_11_12) h11
  if h0 : x.val = 0 then (Fin.ext h0 : x = wIdx4 0).symm ▸ dyadic_reach_trans sl_gen4_nonempty sl4_reach_0_12 h12
  else if h1 : x.val = 1 then (Fin.ext h1 : x = wIdx4 1).symm ▸ sl4_reach_1_13
  else if h2 : x.val = 2 then (Fin.ext h2 : x = wIdx4 2).symm ▸ sl4_reach_2_13
  else if h3 : x.val = 3 then (Fin.ext h3 : x = wIdx4 3).symm ▸ sl4_reach_3_13
  else if h4 : x.val = 4 then (Fin.ext h4 : x = wIdx4 4).symm ▸ sl4_reach_4_13
  else if h5 : x.val = 5 then (Fin.ext h5 : x = wIdx4 5).symm ▸ dyadic_reach_trans sl_gen4_nonempty sl4_reach_5_6 h6
  else if h6' : x.val = 6 then (Fin.ext h6' : x = wIdx4 6).symm ▸ h6
  else if h7 : x.val = 7 then (Fin.ext h7 : x = wIdx4 7).symm ▸ dyadic_reach_trans sl_gen4_nonempty (dyadic_reach_symm sl4_reach_1_7) sl4_reach_1_13
  else if h8 : x.val = 8 then (Fin.ext h8 : x = wIdx4 8).symm ▸ dyadic_reach_trans sl_gen4_nonempty (dyadic_reach_symm sl4_reach_1_8) sl4_reach_1_13
  else if h9' : x.val = 9 then (Fin.ext h9' : x = wIdx4 9).symm ▸ h9
  else if h10 : x.val = 10 then (Fin.ext h10 : x = wIdx4 10).symm ▸ dyadic_reach_trans sl_gen4_nonempty (dyadic_reach_symm sl4_reach_9_10) h9
  else if h11' : x.val = 11 then (Fin.ext h11' : x = wIdx4 11).symm ▸ h11
  else if h12' : x.val = 12 then (Fin.ext h12' : x = wIdx4 12).symm ▸ h12
  else
    ((Fin.ext (val_eq_13_of_ne x.val x.isLt h0 h1 h2 h3 h4 h5 h6' h7 h8 h9' h10 h11' h12') : x = wIdx4 13).symm) ▸
      dyadic_reach_refl sl_gen4_nonempty (wIdx4 13)

theorem sl4_reach_all (x y : WorkIdx 4) : DyadicSkewReach slGen4 x y :=
  dyadic_reach_trans sl_gen4_nonempty (sl4_to_root13 x) (dyadic_reach_symm (sl4_to_root13 y))

theorem sl4_full_chevalley :
    (∀ u v : WorkIdx 4, u ≠ v → DyadicLieSpan slGen4 (elemSym u v)) ∧
    (∀ u v : WorkIdx 4, u ≠ v → DyadicLieSpan slGen4 (elemDiag u v)) ∧
    (∀ u v : WorkIdx 4, u ≠ v → DyadicLieSpan slGen4 (elemE u v)) :=
  cartan_full_expansion sl4_reach_all (wIdx4 6) (wIdx4 13) (by decide) sl4_sym_6_13

-- === [TRANSPORT-BLOCK 7.10C-3 END] ===
end CliffordOdd.SkewTransport
