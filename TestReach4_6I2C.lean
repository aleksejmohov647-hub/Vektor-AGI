-- Файл: TestReach4_6I2C.lean [Модуль 1.1: Базовые определения и эквивалентность]
namespace CliffordOdd.MatrixSl14

abbrev Idx14 := Fin 14
abbrev Mat14 := Idx14 → Idx14 → Int

structure DyadicMat14 where
  val  : Mat14
  pow2 : Nat

def dEq (X Y : DyadicMat14) : Prop :=
  ∀ i j, (2 : Int) ^ Y.pow2 * X.val i j = (2 : Int) ^ X.pow2 * Y.val i j

theorem two_pow_pos : ∀ k : Nat, 0 < (2 : Int) ^ k
  | 0 => by decide
  | k + 1 => by
      have hk := two_pow_pos k
      change 0 < (2 : Int) ^ k * 2
      omega

theorem int_mul_left_cancel {c a b : Int} (hc : 0 < c) (h : c * a = c * b) : a = b := by
  have hsub : c * (a - b) = 0 := by rw [Int.mul_sub, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp hsub with hc0 | hab <;> omega

theorem dEq_refl (X : DyadicMat14) : dEq X X := fun _ _ => rfl
theorem dEq_symm {X Y : DyadicMat14} (h : dEq X Y) : dEq Y X := fun i j => (h i j).symm
theorem dEq_trans {X Y Z : DyadicMat14} (h1 : dEq X Y) (h2 : dEq Y Z) : dEq X Z := by
  intro i j
  have hmul : (2 : Int) ^ Y.pow2 * ((2 : Int) ^ Z.pow2 * X.val i j) =
              (2 : Int) ^ Y.pow2 * ((2 : Int) ^ X.pow2 * Z.val i j) := by
    rw [Int.mul_left_comm ((2:Int)^Y.pow2) ((2:Int)^Z.pow2), h1 i j,
        Int.mul_left_comm ((2:Int)^Z.pow2) ((2:Int)^X.pow2), h2 i j,
        Int.mul_left_comm ((2:Int)^X.pow2) ((2:Int)^Y.pow2)]
  exact int_mul_left_cancel (two_pow_pos Y.pow2) hmul

def sum14Aux (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sum14Aux f k + f k

def sum14 (f : Idx14 → Int) : Int := sum14Aux (fun k => if h : k < 14 then f ⟨k, h⟩ else 0) 14
def matAdd (A B : Mat14) : Mat14 := fun i j => A i j + B i j
def matSub (A B : Mat14) : Mat14 := fun i j => A i j - B i j
def matSmul (c : Int) (A : Mat14) : Mat14 := fun i j => c * A i j
def matMul (A B : Mat14) : Mat14 := fun i j => sum14 (fun k => A i k * B k j)
def bracket (A B : Mat14) : Mat14 := matSub (matMul A B) (matMul B A)
def trace14 (A : Mat14) : Int := sum14 (fun i => A i i)
def dOfInt (A : Mat14) : DyadicMat14 := ⟨A, 0⟩
def dHalf (X : DyadicMat14) : DyadicMat14 := ⟨X.val, X.pow2 + 1⟩
def dAdd (X Y : DyadicMat14) : DyadicMat14 :=
  ⟨matAdd (matSmul ((2 : Int) ^ Y.pow2) X.val) (matSmul ((2 : Int) ^ X.pow2) Y.val), X.pow2 + Y.pow2⟩
def dSub (X Y : DyadicMat14) : DyadicMat14 :=
  ⟨matSub (matSmul ((2 : Int) ^ Y.pow2) X.val) (matSmul ((2 : Int) ^ X.pow2) Y.val), X.pow2 + Y.pow2⟩
def dBracket (X Y : DyadicMat14) : DyadicMat14 := ⟨bracket X.val Y.val, X.pow2 + Y.pow2⟩

-- Файл: TestReach4_6I2C.lean [Модуль 1.2: Свойства сумм и инвариантность следа]
namespace CliffordOdd.MatrixSl14

theorem sum14Aux_add (f g : Nat → Int) : ∀ m, sum14Aux (fun k => f k + g k) m = sum14Aux f m + sum14Aux g m
  | 0 => rfl
  | m + 1 => by simp only [sum14Aux, sum14Aux_add f g m]; omega

theorem sum14Aux_sub (f g : Nat → Int) : ∀ m, sum14Aux (fun k => f k - g k) m = sum14Aux f m - sum14Aux g m
  | 0 => rfl
  | m + 1 => by simp only [sum14Aux, sum14Aux_sub f g m]; omega

theorem sum14Aux_smul (c : Int) (f : Nat → Int) : ∀ m, sum14Aux (fun k => c * f k) m = c * sum14Aux f m
  | 0 => by simp [sum14Aux]
  | m + 1 => by simp only [sum14Aux, sum14Aux_smul c f m, Int.mul_add]

theorem sum14Aux_comm (f : Nat → Nat → Int) :
    ∀ m n, sum14Aux (fun i => sum14Aux (fun j => f i j) n) m = sum14Aux (fun j => sum14Aux (fun i => f i j) m) n

  | 0, n => by induction n with | zero => rfl | succ k ih => simp only [sum14Aux] at *; omega
  | m + 1, n => by simp only [sum14Aux, sum14Aux_comm f m n, sum14Aux_add]

theorem trace_bracket (A B : Mat14) : trace14 (bracket A B) = 0 := by
  let f : Nat → Nat → Int := fun i k =>
    if hi : i < 14 then (if hk : k < 14 then A ⟨i, hi⟩ ⟨k, hk⟩ * B ⟨k, hk⟩ ⟨i, hi⟩ else 0) else 0
  let g : Nat → Nat → Int := fun i k =>
    if hi : i < 14 then (if hk : k < 14 then B ⟨i, hi⟩ ⟨k, hk⟩ * A ⟨k, hk⟩ ⟨i, hi⟩ else 0) else 0
  have h1 : trace14 (bracket A B) =
      sum14Aux (fun i => sum14Aux (fun k => f i k) 14) 14 - sum14Aux (fun i => sum14Aux (fun k => g i k) 14) 14 := by
    unfold trace14 bracket matSub matMul sum14; rw [← sum14Aux_sub]; congr 1; funext i; by_cases hi : i < 14
    · simp only [hi, ↓reduceDIte, f, g]
    · simp [hi, f, g, sum14Aux]
  have hswap :
      sum14Aux (fun i => sum14Aux (fun k => f i k) 14) 14 = sum14Aux (fun i => sum14Aux (fun k => g i k) 14) 14 := by
    rw [sum14Aux_comm]; congr 1; funext k; congr 1; funext i
    by_cases hi : i < 14 <;> by_cases hk : k < 14 <;> simp [f, g, hi, hk, Int.mul_comm]
  rw [h1, hswap]; omega

theorem trace_dEq_invariant {X Y : DyadicMat14} (heq : dEq X Y) (hx : trace14 X.val = 0) : trace14 Y.val = 0 := by
  have hsum : (2 : Int) ^ X.pow2 * trace14 Y.val = (2 : Int) ^ Y.pow2 * trace14 X.val := by
    unfold trace14 sum14; rw [← sum14Aux_smul, ← sum14Aux_smul]; congr 1; funext k
    by_cases hk : k < 14
    · simp only [hk, ↓reduceDIte]; exact (heq ⟨k, hk⟩ ⟨k, hk⟩).symm
    · simp [hk]
  rw [hx, Int.mul_zero] at hsum; exact int_mul_left_cancel (two_pow_pos X.pow2) (hsum.trans (Int.mul_zero _).symm)

theorem trace14_smul (c : Int) (A : Mat14) : trace14 (matSmul c A) = c * trace14 A := by
  unfold trace14 matSmul sum14; rw [← sum14Aux_smul]; congr 1; funext k
  by_cases hk : k < 14 <;> simp [hk]

theorem trace_dHalf {X : DyadicMat14} (hx : trace14 X.val = 0) : trace14 (dHalf X).val = 0 := hx
theorem trace_dBracket (X Y : DyadicMat14) : trace14 (dBracket X Y).val = 0 := trace_bracket X.val Y.val
theorem trace_dAdd {X Y : DyadicMat14} (hx : trace14 X.val = 0) (hy : trace14 Y.val = 0) : trace14 (dAdd X Y).val = 0 := by
  unfold dAdd trace14 matAdd sum14; dsimp only
  have hsplit : (fun k => if h : k < 14 then matSmul ((2 : Int) ^ Y.pow2) X.val ⟨k, h⟩ ⟨k, h⟩ + matSmul ((2 : Int) ^ X.pow2) Y.val ⟨k, h⟩ ⟨k, h⟩ else 0) =
      (fun k => (if h : k < 14 then matSmul ((2 : Int) ^ Y.pow2) X.val ⟨k, h⟩ ⟨k, h⟩ else 0) +
                (if h : k < 14 then matSmul ((2 : Int) ^ X.pow2) Y.val ⟨k, h⟩ ⟨k, h⟩ else 0)) := by
    funext k; by_cases hk : k < 14 <;> simp [hk]
  rw [hsplit, sum14Aux_add]; change trace14 (matSmul _ X.val) + trace14 (matSmul _ Y.val) = 0
  rw [trace14_smul, trace14_smul, hx, hy, Int.mul_zero, Int.mul_zero, Int.add_zero]
theorem trace_dSub {X Y : DyadicMat14} (hx : trace14 X.val = 0) (hy : trace14 Y.val = 0) : trace14 (dSub X Y).val = 0 := by
  unfold dSub trace14 matSub sum14; dsimp only
  have hsplit : (fun k => if h : k < 14 then matSmul ((2 : Int) ^ Y.pow2) X.val ⟨k, h⟩ ⟨k, h⟩ - matSmul ((2 : Int) ^ X.pow2) Y.val ⟨k, h⟩ ⟨k, h⟩ else 0) =
      (fun k => (if h : k < 14 then matSmul ((2 : Int) ^ Y.pow2) X.val ⟨k, h⟩ ⟨k, h⟩ else 0) -
                (if h : k < 14 then matSmul ((2 : Int) ^ X.pow2) Y.val ⟨k, h⟩ ⟨k, h⟩ else 0)) := by
    funext k; by_cases hk : k < 14 <;> simp [hk]
  rw [hsplit, sum14Aux_sub]; change trace14 (matSmul _ X.val) - trace14 (matSmul _ Y.val) = 0
  rw [trace14_smul, trace14_smul, hx, hy, Int.mul_zero, Int.mul_zero, Int.sub_self]

-- Файл: TestReach4_6I2C.lean [Модуль 2.1: Генераторы n=4, InDyadicSpan, бесследовость и первые вращения]
namespace CliffordOdd.Reach4Dyadic

open CliffordOdd.MatrixSl14

def elemE14 (u v : Idx14) : Mat14 := fun i j => if i = u ∧ j = v then 1 else 0
def elemSkew14 (u v : Idx14) : Mat14 := matSub (elemE14 u v) (elemE14 v u)
def elemSym14 (u v : Idx14) : Mat14 := matAdd (elemE14 u v) (elemE14 v u)
def dElemE (u v : Idx14) : DyadicMat14 := dOfInt (elemE14 u v)
def dElemSkew (u v : Idx14) : DyadicMat14 := dOfInt (elemSkew14 u v)
def dElemSym (u v : Idx14) : DyadicMat14 := dOfInt (elemSym14 u v)

def cubic4 (x y : Fin 16) : Int :=
  if ((x.val &&& 1) &&& ((y.val >>> 1) &&& 1) &&& ((y.val >>> 2) &&& 1)) == 1 then -1 else 1

private theorem shift_lt_16 (a : Fin 4) : 1 <<< a.val < 16 := by
  have ha := a.isLt; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) ha

def L4Mat (a : Fin 4) : Mat14 := fun i j =>
  if ((1 <<< a.val) ^^^ (j.val + 1)) == i.val + 1 then cubic4 ⟨1 <<< a.val, shift_lt_16 a⟩ ⟨j.val + 1, by omega⟩ else 0

def R4Mat (b : Fin 4) : Mat14 := fun i j =>
  if ((j.val + 1) ^^^ (1 <<< b.val)) == i.val + 1 then cubic4 ⟨j.val + 1, by omega⟩ ⟨1 <<< b.val, shift_lt_16 b⟩ else 0

def dL4 (a : Fin 4) : DyadicMat14 := dOfInt (L4Mat a)
def dR4 (b : Fin 4) : DyadicMat14 := dOfInt (R4Mat b)
def dQ4_0 : DyadicMat14 := dSub (dL4 0) (dR4 0)

inductive InDyadicSpan : DyadicMat14 → Prop where
  | genL (a : Fin 4) : InDyadicSpan (dL4 a)
  | genR (b : Fin 4) : InDyadicSpan (dR4 b)
  | eqv {X Y : DyadicMat14} : InDyadicSpan X → dEq X Y → InDyadicSpan Y
  | half {X : DyadicMat14} : InDyadicSpan X → InDyadicSpan (dHalf X)
  | add {X Y : DyadicMat14} : InDyadicSpan X → InDyadicSpan Y → InDyadicSpan (dAdd X Y)
  | sub {X Y : DyadicMat14} : InDyadicSpan X → InDyadicSpan Y → InDyadicSpan (dSub X Y)
  | comm {X Y : DyadicMat14} : InDyadicSpan X → InDyadicSpan Y → InDyadicSpan (dBracket X Y)

theorem inDyadicSpan_trace_zero {X : DyadicMat14} (h : InDyadicSpan X) : trace14 X.val = 0 := by
  induction h with
  | genL a => revert a; decide
  | genR b => revert b; decide
  | eqv _ heq ih => exact trace_dEq_invariant heq ih
  | half _ ih => exact trace_dHalf ih
  | add _ _ ihX ihY => exact trace_dAdd ihX ihY
  | sub _ _ ihX ihY => exact trace_dSub ihX ihY
  | comm _ _ => exact trace_dBracket _ _

def DReach14 (u v : Idx14) : Prop := InDyadicSpan (dElemSkew u v)
theorem dQ4_0_in_span : InDyadicSpan dQ4_0 := InDyadicSpan.sub (InDyadicSpan.genL 0) (InDyadicSpan.genR 0)

theorem witness_crossComm_123 : InDyadicSpan (dOfInt (matAdd (elemSkew14 1 7) (elemSkew14 12 6))) := by
  have hc := InDyadicSpan.comm (InDyadicSpan.comm (InDyadicSpan.genL 1) (InDyadicSpan.genL 2)) (InDyadicSpan.comm (InDyadicSpan.genL 2) (InDyadicSpan.genL 3))
  refine InDyadicSpan.eqv hc ?_; intro i j; revert i j; decide

theorem sym14_12_5_in_span : InDyadicSpan (dElemSym 12 5) := by
  refine InDyadicSpan.eqv (InDyadicSpan.half (InDyadicSpan.comm dQ4_0_in_span witness_crossComm_123)) ?_; intro i j; revert i j; decide

theorem sym14_5_6_in_span : InDyadicSpan (dElemSym 5 6) := by
  refine InDyadicSpan.eqv (InDyadicSpan.comm sym14_12_5_in_span witness_crossComm_123) ?_; intro i j; revert i j; decide

theorem reach14_12_6 : DReach14 12 6 := by
  refine InDyadicSpan.eqv (InDyadicSpan.comm sym14_12_5_in_span sym14_5_6_in_span) ?_; intro i j; revert i j; decide

theorem reach14_1_7 : DReach14 1 7 := by
  refine InDyadicSpan.eqv (InDyadicSpan.sub witness_crossComm_123 reach14_12_6) ?_; intro i j; revert i j; decide

-- Файл: TestReach4_6I2C.lean [Модуль 2.2: Символьные законы транспорта над DyadicMat14]
namespace CliffordOdd.Reach4Dyadic

open CliffordOdd.MatrixSl14

theorem sum14_zero (f : Idx14 → Int) (hz : ∀ k, f k = 0) : sum14 f = 0 := by
  have gen : ∀ m, m ≤ 14 → sum14Aux (fun k => if h : k < 14 then f ⟨k, h⟩ else 0) m = 0 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; simp only [sum14Aux, Nat.lt_of_succ_le hl, ↓reduceDIte]
      rw [ih (Nat.le_of_succ_le hl), hz ⟨d, hl⟩, Int.add_zero]
  exact gen 14 (Nat.le_refl 14)

theorem sum14_single (f : Idx14 → Int) (k₀ : Idx14) (hz : ∀ k, k ≠ k₀ → f k = 0) : sum14 f = f k₀ := by
  have gen : ∀ m, m ≤ 14 → sum14Aux (fun k => if h : k < 14 then f ⟨k, h⟩ else 0) m = if k₀.val < m then f k₀ else 0 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; simp only [sum14Aux, Nat.lt_of_succ_le hl, ↓reduceDIte]; rw [ih (Nat.le_of_succ_le hl)]
      by_cases hd : d = k₀.val
      · have hk : (⟨d, hl⟩ : Idx14) = k₀ := Fin.ext hd
        rw [ite_eq_right (by omega), ite_eq_left (by omega), Int.zero_add, hk]
      · have hne : (⟨d, hl⟩ : Idx14) ≠ k₀ := fun h => hd (congrArg Fin.val h)
        rw [hz ⟨d, hl⟩ hne, Int.add_zero]
        by_cases hp : k₀.val < d
        · rw [ite_eq_left hp, ite_eq_left (by omega)]
        · rw [ite_eq_right hp, ite_eq_right (by omega)]
  have h0 := gen 14 (Nat.le_refl 14); rw [ite_eq_left k₀.isLt] at h0; exact h0

theorem mul_elemE14 (a b c d i j : Idx14) :
    matMul (elemE14 a b) (elemE14 c d) i j = if b = c then elemE14 a d i j else 0 := by
  dsimp only [matMul, elemE14]
  by_cases hbc : b = c
  · rw [ite_eq_left hbc, sum14_single _ b (fun k hk => by rw [ite_eq_right (fun h => hk h.2), Int.zero_mul])]
    by_cases had : i = a ∧ j = d
    · rw [ite_eq_left ⟨had.1, rfl⟩, ite_eq_left ⟨hbc, had.2⟩, ite_eq_left had, Int.mul_one]
    · rw [ite_eq_right had]; by_cases hia : i = a
      · rw [ite_eq_left ⟨hia, rfl⟩, ite_eq_right (fun h => had ⟨hia, h.2⟩), Int.one_mul]
      · rw [ite_eq_right (fun h => hia h.1), Int.zero_mul]
  · rw [ite_eq_right hbc]; apply sum14_zero; intro k
    by_cases hkb : k = b
    · rw [ite_eq_right (fun (h : k = c ∧ j = d) => hbc (hkb.symm.trans h.1)), Int.mul_zero]
    · rw [ite_eq_right (fun (h : i = a ∧ k = b) => hkb h.2), Int.zero_mul]

theorem dReach14_refl (u : Idx14) : DReach14 u u := by
  refine InDyadicSpan.eqv (InDyadicSpan.sub (InDyadicSpan.genL 0) (InDyadicSpan.genL 0)) ?_
  intro i j; simp only [dSub, dElemSkew, dOfInt, dL4, elemSkew14, matSub, matSmul, Nat.add_zero, Int.pow_zero, Int.one_mul]; omega

theorem dReach14_symm {u v : Idx14} (h : DReach14 u v) : DReach14 v u := by
  refine InDyadicSpan.eqv (InDyadicSpan.sub (InDyadicSpan.sub (InDyadicSpan.genL 0) (InDyadicSpan.genL 0)) h) ?_
  intro i j; simp only [dSub, dElemSkew, dOfInt, dL4, elemSkew14, matSub, matSmul, Nat.add_zero, Int.pow_zero, Int.one_mul]; omega

theorem dReach14_trans {u v w : Idx14} (huv : DReach14 u v) (hvw : DReach14 v w) : DReach14 u w := by
  by_cases huw : u = w
  · rw [huw]; exact dReach14_refl w
  by_cases huv_eq : u = v
  · rw [huv_eq]; exact hvw
  by_cases hvw_eq : v = w
  · rw [← hvw_eq]; exact huv
  refine InDyadicSpan.eqv (InDyadicSpan.comm huv hvw) ?_
  intro i j; dsimp [dBracket, dElemSkew, dOfInt, bracket, elemSkew14]
  have hlin : ∀ A B C D : Mat14, matMul (matSub A B) (matSub C D) i j =
      (matMul A C i j - matMul A D i j) - (matMul B C i j - matMul B D i j) := by
    intro A B C D; dsimp only [matMul, matSub, sum14]
    have hs : (fun k => if h : k < 14 then (A i ⟨k, h⟩ - B i ⟨k, h⟩) * (C ⟨k, h⟩ j - D ⟨k, h⟩ j) else 0) =
        (fun k => ((if h : k < 14 then A i ⟨k, h⟩ * C ⟨k, h⟩ j else 0) - (if h : k < 14 then A i ⟨k, h⟩ * D ⟨k, h⟩ j else 0)) -
                  ((if h : k < 14 then B i ⟨k, h⟩ * C ⟨k, h⟩ j else 0) - (if h : k < 14 then B i ⟨k, h⟩ * D ⟨k, h⟩ j else 0))) := by
      funext k; by_cases hk : k < 14
      · simp only [hk, ↓reduceDIte]; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      · simp [hk]
    rw [hs, sum14Aux_sub, sum14Aux_sub, sum14Aux_sub]
  dsimp only [matSub]
  rw [hlin, hlin, mul_elemE14 u v v w, mul_elemE14 u v w v, mul_elemE14 v u v w, mul_elemE14 v u w v,
      mul_elemE14 v w u v, mul_elemE14 v w v u, mul_elemE14 w v u v, mul_elemE14 w v v u]
  rw [ite_eq_left rfl, ite_eq_right hvw_eq, ite_eq_right huv_eq, ite_eq_right huw,
      ite_eq_right (Ne.symm huw), ite_eq_right (Ne.symm hvw_eq), ite_eq_right (Ne.symm huv_eq), ite_eq_left rfl]; omega

-- Файл: TestReach4_6I2C.lean [Модуль 2.3: Символьный транспорт сектора Картана и полюсные шаги]
namespace CliffordOdd.Reach4Dyadic

open CliffordOdd.MatrixSl14

theorem elemSym14_symm (u v : Idx14) : elemSym14 u v = elemSym14 v u := by
  funext i j; dsimp only [elemSym14, matAdd]; exact Int.add_comm _ _

theorem dElemSym_symm (u v : Idx14) : dElemSym u v = dElemSym v u :=
  congrArg dOfInt (elemSym14_symm u v)

private theorem matMul_add_sub_14 (A B C D : Mat14) (i j : Idx14) :
    matMul (matAdd A B) (matSub C D) i j = (matMul A C i j - matMul A D i j) + (matMul B C i j - matMul B D i j) := by
  dsimp only [matMul, matAdd, matSub, sum14]
  have hs : (fun k => if h : k < 14 then (A i ⟨k, h⟩ + B i ⟨k, h⟩) * (C ⟨k, h⟩ j - D ⟨k, h⟩ j) else 0) =
      (fun k => ((if h : k < 14 then A i ⟨k, h⟩ * C ⟨k, h⟩ j else 0) - (if h : k < 14 then A i ⟨k, h⟩ * D ⟨k, h⟩ j else 0)) +
                ((if h : k < 14 then B i ⟨k, h⟩ * C ⟨k, h⟩ j else 0) - (if h : k < 14 then B i ⟨k, h⟩ * D ⟨k, h⟩ j else 0))) := by
    funext k; by_cases hk : k < 14
    · simp only [hk, ↓reduceDIte]; rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
    · simp [hk]
  rw [hs, sum14Aux_add, sum14Aux_sub, sum14Aux_sub]

private theorem matMul_sub_add_14 (A B C D : Mat14) (i j : Idx14) :
    matMul (matSub A B) (matAdd C D) i j = (matMul A C i j + matMul A D i j) - (matMul B C i j + matMul B D i j) := by
  dsimp only [matMul, matAdd, matSub, sum14]
  have hs : (fun k => if h : k < 14 then (A i ⟨k, h⟩ - B i ⟨k, h⟩) * (C ⟨k, h⟩ j + D ⟨k, h⟩ j) else 0) =
      (fun k => ((if h : k < 14 then A i ⟨k, h⟩ * C ⟨k, h⟩ j else 0) + (if h : k < 14 then A i ⟨k, h⟩ * D ⟨k, h⟩ j else 0)) -
                ((if h : k < 14 then B i ⟨k, h⟩ * C ⟨k, h⟩ j else 0) + (if h : k < 14 then B i ⟨k, h⟩ * D ⟨k, h⟩ j else 0))) := by
    funext k; by_cases hk : k < 14
    · simp only [hk, ↓reduceDIte]; rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    · simp [hk]
  rw [hs, sum14Aux_sub, sum14Aux_add, sum14Aux_add]

private theorem matMul_add_add_14 (A B C D : Mat14) (i j : Idx14) :
    matMul (matAdd A B) (matAdd C D) i j = (matMul A C i j + matMul A D i j) + (matMul B C i j + matMul B D i j) := by
  dsimp only [matMul, matAdd, sum14]
  have hs : (fun k => if h : k < 14 then (A i ⟨k, h⟩ + B i ⟨k, h⟩) * (C ⟨k, h⟩ j + D ⟨k, h⟩ j) else 0) =
      (fun k => ((if h : k < 14 then A i ⟨k, h⟩ * C ⟨k, h⟩ j else 0) + (if h : k < 14 then A i ⟨k, h⟩ * D ⟨k, h⟩ j else 0)) +
                ((if h : k < 14 then B i ⟨k, h⟩ * C ⟨k, h⟩ j else 0) + (if h : k < 14 then B i ⟨k, h⟩ * D ⟨k, h⟩ j else 0))) := by
    funext k; by_cases hk : k < 14
    · simp only [hk, ↓reduceDIte]; rw [Int.add_mul, Int.mul_add, Int.mul_add]
    · simp [hk]
  rw [hs, sum14Aux_add, sum14Aux_add, sum14Aux_add]

theorem dSym_transport {a b c : Idx14} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsym : InDyadicSpan (dElemSym a b)) (hreach : DReach14 b c) : InDyadicSpan (dElemSym a c) := by
  refine InDyadicSpan.eqv (InDyadicSpan.comm hsym hreach) ?_
  intro i j; dsimp [dBracket, dElemSym, dElemSkew, dOfInt, bracket, elemSym14, elemSkew14]
  change 1 * (matMul _ _ i j - matMul _ _ i j) = 1 * (elemE14 a c i j + elemE14 c a i j)
  rw [matMul_add_sub_14, matMul_sub_add_14, mul_elemE14 a b b c, mul_elemE14 a b c b, mul_elemE14 b a b c, mul_elemE14 b a c b,
      mul_elemE14 b c a b, mul_elemE14 b c b a, mul_elemE14 c b a b, mul_elemE14 c b b a]
  rw [ite_eq_left rfl, ite_eq_right hbc, ite_eq_right hab, ite_eq_right hac,
      ite_eq_right (Ne.symm hac), ite_eq_right (Ne.symm hbc), ite_eq_right (Ne.symm hab), ite_eq_left rfl]; omega

theorem dSym_transport_left {a b c : Idx14} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c)
    (hsym : InDyadicSpan (dElemSym a b)) (hreach : DReach14 a c) : InDyadicSpan (dElemSym c b) := by
  rw [dElemSym_symm] at hsym ⊢; exact dSym_transport (Ne.symm hab) (Ne.symm hcb) hac hsym hreach

theorem dReach_of_two_sym {a b c : Idx14} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : InDyadicSpan (dElemSym a b)) (h2 : InDyadicSpan (dElemSym b c)) : DReach14 a c := by
  refine InDyadicSpan.eqv (InDyadicSpan.comm h1 h2) ?_
  intro i j; dsimp [dBracket, dElemSym, dElemSkew, dOfInt, bracket, elemSym14, elemSkew14]
  change 1 * (matMul _ _ i j - matMul _ _ i j) = 1 * (elemE14 a c i j - elemE14 c a i j)
  rw [matMul_add_add_14, matMul_add_add_14, mul_elemE14 a b b c, mul_elemE14 a b c b, mul_elemE14 b a b c, mul_elemE14 b a c b,
      mul_elemE14 b c a b, mul_elemE14 b c b a, mul_elemE14 c b a b, mul_elemE14 c b b a]
  rw [ite_eq_left rfl, ite_eq_right hbc, ite_eq_right hab, ite_eq_right hac,
      ite_eq_right (Ne.symm hac), ite_eq_right (Ne.symm hbc), ite_eq_right (Ne.symm hab), ite_eq_left rfl]; omega

theorem dSym_pole_step (a : Fin 4) (u v u' : Idx14) (hreach : DReach14 u v)
    (heq : dEq (dBracket (dL4 a) (dElemSkew u v)) (dElemSym u' v) := by intro i j; decide) :
    InDyadicSpan (dElemSym u' v) := InDyadicSpan.eqv (InDyadicSpan.comm (InDyadicSpan.genL a) hreach) heq

theorem dReach_sym_pole_step (a : Fin 4) (u v u' : Idx14) (hsym : InDyadicSpan (dElemSym u v))
    (heq : dEq (dBracket (dL4 a) (dElemSym u v)) (dElemSkew u' v) := by intro i j; decide) :
    DReach14 u' v := InDyadicSpan.eqv (InDyadicSpan.comm (InDyadicSpan.genL a) hsym) heq

-- Файл: TestReach4_6I2C.lean [Модуль 2.4: Полное замыкание всех 14 вершин базы n=4 к корню 12]
namespace CliffordOdd.Reach4Dyadic

open CliffordOdd.MatrixSl14

theorem sym14_5_12_in_span : InDyadicSpan (dElemSym 5 12) := by
  rw [dElemSym_symm]; exact sym14_12_5_in_span

theorem reach14_3_12 : DReach14 3 12 :=
  dReach_sym_pole_step 1 5 12 3 sym14_5_12_in_span (by intro i j; revert i j; decide)

theorem sym14_3_5_in_span : InDyadicSpan (dElemSym 3 5) := by
  have h := dSym_transport (by decide) (by decide) (by decide) sym14_5_12_in_span (dReach14_symm reach14_3_12)
  rw [dElemSym_symm]; exact h

theorem reach14_3_6 : DReach14 3 6 :=
  dReach_of_two_sym (by decide) (by decide) (by decide) sym14_3_5_in_span sym14_5_6_in_span

theorem reach14_1_3 : DReach14 1 3 := by
  have h : InDyadicSpan (dElemSym 5 3) := by rw [dElemSym_symm]; exact sym14_3_5_in_span
  exact dReach_sym_pole_step 2 5 3 1 h (by intro i j; revert i j; decide)

theorem reach14_1_12 : DReach14 1 12 := dReach14_trans reach14_1_3 reach14_3_12
theorem reach14_7_12 : DReach14 7 12 := dReach14_trans (dReach14_symm reach14_1_7) reach14_1_12

theorem reach14_13_6 : DReach14 13 6 :=
  dReach_sym_pole_step 3 5 6 13 sym14_5_6_in_span (by intro i j; revert i j; decide)

theorem reach14_13_12 : DReach14 13 12 := dReach14_trans reach14_13_6 (dReach14_symm reach14_12_6)

theorem sym14_11_12_in_span : InDyadicSpan (dElemSym 11 12) :=
  dSym_pole_step 1 13 12 11 reach14_13_12 (by intro i j; revert i j; decide)

theorem sym14_9_1_in_span : InDyadicSpan (dElemSym 9 1) :=
  dSym_pole_step 1 7 1 9 (dReach14_symm reach14_1_7) (by intro i j; revert i j; decide)

theorem reach14_4_5 : DReach14 4 5 := by
  have hsum : InDyadicSpan (dOfInt (matAdd (elemSkew14 13 12) (elemSkew14 4 5))) := by
    refine InDyadicSpan.eqv (InDyadicSpan.comm (InDyadicSpan.genL 3) sym14_5_12_in_span) ?_; intro i j; revert i j; decide
  refine InDyadicSpan.eqv (InDyadicSpan.sub hsum reach14_13_12) ?_; intro i j; revert i j; decide

theorem sym14_4_6_in_span : InDyadicSpan (dElemSym 4 6) :=
  dSym_pole_step 3 12 6 4 reach14_12_6 (by intro i j; revert i j; decide)

theorem reach14_4_6 : DReach14 4 6 := by
  have h6_4 : InDyadicSpan (dElemSym 6 4) := by rw [dElemSym_symm]; exact sym14_4_6_in_span
  have h4_6 := dSym_transport_left (by decide) (by decide) (by decide) sym14_5_6_in_span (dReach14_symm reach14_4_5)
  exact dReach_of_two_sym (by decide) (by decide) (by decide) h4_6 h6_4

theorem reach14_5_12 : DReach14 5 12 := by
  have h4_12 : InDyadicSpan (dElemSym 4 12) := dSym_transport (by decide) (by decide) (by decide) sym14_4_6_in_span (dReach14_symm reach14_12_6)
  have h5_4 : InDyadicSpan (dElemSym 5 4) := dSym_transport (by decide) (by decide) (by decide) sym14_5_6_in_span (dReach14_symm reach14_4_6)
  exact dReach_of_two_sym (by decide) (by decide) (by decide) h5_4 h4_12

theorem sym14_3_12_in_span : InDyadicSpan (dElemSym 3 12) :=
  dSym_transport_left (by decide) (by decide) (by decide) sym14_5_12_in_span (dReach14_trans reach14_5_12 (dReach14_symm reach14_3_12))

theorem reach14_4_12 : DReach14 4 12 := dReach14_trans reach14_4_5 reach14_5_12

theorem sym14_1_3_in_span : InDyadicSpan (dElemSym 1 3) :=
  dSym_pole_step 2 5 3 1 (dReach14_trans reach14_5_12 (dReach14_symm reach14_3_12)) (by intro i j; revert i j; decide)

theorem reach14_9_12 : DReach14 9 12 := by
  have h1_7 := dSym_transport (by decide) (by decide) (by decide) sym14_1_3_in_span (dReach14_trans reach14_3_12 (dReach14_symm reach14_7_12))
  exact dReach14_trans (dReach_of_two_sym (by decide) (by decide) (by decide) sym14_9_1_in_span h1_7) reach14_7_12

theorem reach14_11_12 : DReach14 11 12 := by
  have h11_13 := dSym_transport (by decide) (by decide) (by decide) sym14_11_12_in_span (dReach14_symm reach14_13_12)
  have h13_12 : InDyadicSpan (dElemSym 13 12) := dSym_transport_left (by decide) (by decide) (by decide) sym14_5_12_in_span (dReach14_trans reach14_5_12 (dReach14_symm reach14_13_12))
  exact dReach_of_two_sym (by decide) (by decide) (by decide) h11_13 h13_12

theorem reach14_8_12 : DReach14 8 12 := by
  have h12_3 : InDyadicSpan (dElemSym 12 3) := by rw [dElemSym_symm]; exact sym14_3_12_in_span
  exact dReach14_trans (dReach_sym_pole_step 2 12 3 8 h12_3 (by intro i j; revert i j; decide)) reach14_3_12

theorem sym14_8_12_in_span : InDyadicSpan (dElemSym 8 12) :=
  dSym_transport_left (by decide) (by decide) (by decide) sym14_3_12_in_span (dReach14_trans reach14_3_12 (dReach14_symm reach14_8_12))

theorem reach14_10_12 : DReach14 10 12 :=
  dReach_sym_pole_step 1 8 12 10 sym14_8_12_in_span (by intro i j; revert i j; decide)

theorem sym14_10_6_in_span : InDyadicSpan (dElemSym 10 6) :=
  dSym_transport (by decide) (by decide) (by decide) (dSym_transport_left (by decide) (by decide) (by decide) sym14_8_12_in_span (dReach14_trans reach14_8_12 (dReach14_symm reach14_10_12))) reach14_12_6

theorem reach14_2_12 : DReach14 2 12 :=
  dReach14_trans (dReach_sym_pole_step 3 10 6 2 sym14_10_6_in_span (by intro i j; revert i j; decide)) (dReach14_symm reach14_12_6)

theorem sym14_2_12_in_span : InDyadicSpan (dElemSym 2 12) :=
  dSym_transport (by decide) (by decide) (by decide) (dSym_transport_left (by decide) (by decide) (by decide) sym14_10_6_in_span (dReach14_trans reach14_10_12 (dReach14_symm reach14_2_12))) (dReach14_symm reach14_12_6)

theorem reach14_0_12 : DReach14 0 12 :=
  dReach_sym_pole_step 1 2 12 0 sym14_2_12_in_span (by intro i j; revert i j; decide)

theorem reach14_all (u v : Idx14) : DReach14 u v := by
  have to12 : ∀ w : Idx14, DReach14 w 12 := fun

    | ⟨0, _⟩ => reach14_0_12 | ⟨1, _⟩ => reach14_1_12 | ⟨2, _⟩ => reach14_2_12 | ⟨3, _⟩ => reach14_3_12
    | ⟨4, _⟩ => reach14_4_12 | ⟨5, _⟩ => reach14_5_12 | ⟨6, _⟩ => dReach14_symm reach14_12_6
    | ⟨7, _⟩ => reach14_7_12 | ⟨8, _⟩ => reach14_8_12 | ⟨9, _⟩ => reach14_9_12 | ⟨10, _⟩ => reach14_10_12
    | ⟨11, _⟩ => reach14_11_12 | ⟨12, _⟩ => dReach14_refl 12 | ⟨13, _⟩ => reach14_13_12
    | ⟨_ + 14, hk⟩ => by omega
  exact dReach14_trans (to12 u) (dReach14_symm (to12 v))

end CliffordOdd.Reach4Dyadic
