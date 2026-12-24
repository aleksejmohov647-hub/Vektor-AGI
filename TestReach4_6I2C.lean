-- Файл: TestReach4_6I2C.lean [Модуль 1: Матричная алгебра 14×14 над ℤ[1/2] и след]
namespace CliffordOdd.MatrixSl14

abbrev Idx14 := Fin 14
abbrev Mat14 := Idx14 → Idx14 → Int

/-- Элемент матричной алгебры над ℤ[1/2]: матрица `val / 2^pow2`. -/
structure DyadicMat14 where
  val  : Mat14
  pow2 : Nat
  deriving DecidableEq

def sum14Aux (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sum14Aux f k + f k

def sum14 (f : Idx14 → Int) : Int :=
  sum14Aux (fun k => if h : k < 14 then f ⟨k, h⟩ else 0) 14

@[ext] theorem mat14_ext {A B : Mat14} (h : ∀ i j, A i j = B i j) : A = B :=
  funext fun i => funext fun j => h i j

def matZero : Mat14 := fun _ _ => 0
def matAdd (A B : Mat14) : Mat14 := fun i j => A i j + B i j
def matSub (A B : Mat14) : Mat14 := fun i j => A i j - B i j
def matNeg (A : Mat14) : Mat14 := fun i j => -A i j
def matSmul (c : Int) (A : Mat14) : Mat14 := fun i j => c * A i j
def matMul (A B : Mat14) : Mat14 := fun i j => sum14 (fun k => A i k * B k j)
def bracket (A B : Mat14) : Mat14 := matSub (matMul A B) (matMul B A)
def trace14 (A : Mat14) : Int := sum14 (fun i => A i i)

/-- Диадные матричные операции над ℤ[1/2]: выравнивание показателей `pow2` и деление на 2. -/
def dOfInt (A : Mat14) : DyadicMat14 := ⟨A, 0⟩
def dHalf (X : DyadicMat14) : DyadicMat14 := ⟨X.val, X.pow2 + 1⟩
def dAdd (X Y : DyadicMat14) : DyadicMat14 :=
  ⟨matAdd (matSmul ((2 : Int) ^ Y.pow2) X.val) (matSmul ((2 : Int) ^ X.pow2) Y.val), X.pow2 + Y.pow2⟩
def dSub (X Y : DyadicMat14) : DyadicMat14 :=
  ⟨matSub (matSmul ((2 : Int) ^ Y.pow2) X.val) (matSmul ((2 : Int) ^ X.pow2) Y.val), X.pow2 + Y.pow2⟩
def dBracket (X Y : DyadicMat14) : DyadicMat14 :=
  ⟨bracket X.val Y.val, X.pow2 + Y.pow2⟩

private theorem sum14Aux_sub (f g : Nat → Int) :
    ∀ m, sum14Aux (fun k => f k - g k) m = sum14Aux f m - sum14Aux g m
  | 0 => rfl
  | m + 1 => by simp only [sum14Aux, sum14Aux_sub f g m]; omega

private theorem sum14Aux_add (f g : Nat → Int) :
    ∀ m, sum14Aux (fun k => f k + g k) m = sum14Aux f m + sum14Aux g m
  | 0 => rfl
  | m + 1 => by simp only [sum14Aux, sum14Aux_add f g m]; omega

private theorem sum14Aux_comm (f : Nat → Nat → Int) :
    ∀ m n, sum14Aux (fun i => sum14Aux (fun j => f i j) n) m =
           sum14Aux (fun j => sum14Aux (fun i => f i j) m) n

  | 0, n => by induction n with | zero => rfl | succ n ih => simp only [sum14Aux]; exact ih
  | m + 1, n => by simp only [sum14Aux, sum14Aux_comm f m n, sum14Aux_add]

theorem trace_bracket (A B : Mat14) : trace14 (bracket A B) = 0 := by
  unfold trace14 bracket matSub matMul sum14
  rw [sum14Aux_sub]
  have hswap : sum14Aux (fun i => if hi : i < 14 then
        sum14Aux (fun k => if hk : k < 14 then A ⟨i, hi⟩ ⟨k, hk⟩ * B ⟨k, hk⟩ ⟨i, hi⟩ else 0) 14 else 0) 14 =
      sum14Aux (fun k => if hk : k < 14 then
        sum14Aux (fun i => if hi : i < 14 then B ⟨k, hk⟩ ⟨i, hi⟩ * A ⟨i, hi⟩ ⟨k, hk⟩ else 0) 14 else 0) 14 := by
    rw [sum14Aux_comm]
    congr 1; funext k; by_cases hk : k < 14 <;> simp [hk, Int.mul_comm]
    congr 1; funext i; by_cases hi : i < 14 <;> simp [hi, Int.mul_comm]
  omega

end CliffordOdd.MatrixSl14
