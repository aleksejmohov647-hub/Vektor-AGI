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

-- Файл: TestReach4_6I2C.lean [Модуль 2.2: Алгебраические законы транспорта и полюсной шаг над DyadicMat14]
namespace CliffordOdd.Reach4Dyadic

open CliffordOdd.MatrixSl14

theorem elemSym14_symm (u v : Idx14) : elemSym14 u v = elemSym14 v u := by
  funext i j; dsimp only [elemSym14, matAdd]; exact Int.add_comm _ _

theorem dElemSym_symm (u v : Idx14) : dElemSym u v = dElemSym v u :=
  congrArg dOfInt (elemSym14_symm u v)

theorem dReach14_refl (u : Idx14) : DReach14 u u := by
  refine InDyadicSpan.eqv (InDyadicSpan.sub (InDyadicSpan.genL 0) (InDyadicSpan.genL 0)) ?_
  intro i j; revert u i j; decide

theorem dReach14_symm {u v : Idx14} (h : DReach14 u v) : DReach14 v u := by
  refine InDyadicSpan.eqv (InDyadicSpan.sub (InDyadicSpan.sub (InDyadicSpan.genL 0) (InDyadicSpan.genL 0)) h) ?_
  have hall : ∀ x y : Idx14, dEq (dSub (dSub (dL4 0) (dL4 0)) (dElemSkew x y)) (dElemSkew y x) := by decide
  exact hall u v

theorem dReach14_trans {u v w : Idx14} (huv : DReach14 u v) (hvw : DReach14 v w) : DReach14 u w := by
  by_cases huw : u = w
  · rw [huw]; exact dReach14_refl w
  by_cases huv_eq : u = v
  · rw [huv_eq]; exact hvw
  by_cases hvw_eq : v = w
  · rw [← hvw_eq]; exact huv
  refine InDyadicSpan.eqv (InDyadicSpan.comm huv hvw) ?_
  have hall : ∀ x y z : Idx14, x ≠ y → x ≠ z → y ≠ z →
      dEq (dBracket (dElemSkew x y) (dElemSkew y z)) (dElemSkew x z) := by decide
  exact hall u v w huv_eq huw hvw_eq

theorem dSym_transport {a b c : Idx14} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsym : InDyadicSpan (dElemSym a b)) (hreach : DReach14 b c) : InDyadicSpan (dElemSym a c) := by
  refine InDyadicSpan.eqv (InDyadicSpan.comm hsym hreach) ?_
  have hall : ∀ x y z : Idx14, x ≠ y → x ≠ z → y ≠ z →
      dEq (dBracket (dElemSym x y) (dElemSkew y z)) (dElemSym x z) := by decide
  exact hall a b c hab hac hbc

theorem dSym_transport_left {a b c : Idx14} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c)
    (hsym : InDyadicSpan (dElemSym a b)) (hreach : DReach14 a c) : InDyadicSpan (dElemSym c b) := by
  rw [dElemSym_symm] at hsym ⊢
  exact dSym_transport hab.symm hcb.symm hac hsym hreach

theorem dReach_of_two_sym {a b c : Idx14} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : InDyadicSpan (dElemSym a b)) (h2 : InDyadicSpan (dElemSym b c)) : DReach14 a c := by
  refine InDyadicSpan.eqv (InDyadicSpan.comm h1 h2) ?_
  have hall : ∀ x y z : Idx14, x ≠ y → x ≠ z → y ≠ z →
      dEq (dBracket (dElemSym x y) (dElemSym y z)) (dElemSkew x z) := by decide
  exact hall a b c hab hac hbc

theorem dSym_pole_step (a : Fin 4) (u v u' : Idx14) (hreach : DReach14 u v)
    (heq : dEq (dBracket (dL4 a) (dElemSkew u v)) (dElemSym u' v) := by decide) :
    InDyadicSpan (dElemSym u' v) :=
  InDyadicSpan.eqv (InDyadicSpan.comm (InDyadicSpan.genL a) hreach) heq

theorem dReach_sym_pole_step (a : Fin 4) (u v u' : Idx14) (hsym : InDyadicSpan (dElemSym u v))
    (heq : dEq (dBracket (dL4 a) (dElemSym u v)) (dElemSkew u' v) := by decide) :
    DReach14 u' v :=
  InDyadicSpan.eqv (InDyadicSpan.comm (InDyadicSpan.genL a) hsym) heq

end CliffordOdd.Reach4Dyadic


