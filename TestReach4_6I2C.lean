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

end CliffordOdd.MatrixSl14
