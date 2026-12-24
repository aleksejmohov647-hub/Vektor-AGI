-- Файл: TestReach4_6I2C.lean [Модуль 1.1: Базовые определения и эквивалентность]
namespace CliffordOdd.MatrixSl14

abbrev Idx14 := Fin 14
abbrev Mat14 := Idx14 → Idx14 → Int

structure DyadicMat14 where
  val  : Mat14
  pow2 : Nat

def dEq (X Y : DyadicMat14) : Prop :=
  ∀ i j, (2 : Int) ^ Y.pow2 * X.val i j = (2 : Int) ^ X.pow2 * Y.val i j

theorem nat_two_pow_pos : ∀ k : Nat, 0 < (2 : Nat) ^ k
  | 0 => by decide
  | k + 1 => by have hk := nat_two_pow_pos k; rw [Nat.pow_succ]; omega

theorem two_pow_pos (k : Nat) : 0 < (2 : Int) ^ k := by
  have h := nat_two_pow_pos k
  have hcast : ((2 : Int) ^ k) = (((2 : Nat) ^ k : Nat) : Int) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ, Int.ofNat_mul]; exact congrArg (· * 2) ih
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

end CliffordOdd.MatrixSl14

