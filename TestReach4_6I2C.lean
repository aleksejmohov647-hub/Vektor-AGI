-- Файл: TestReach4_6I2C.lean [Модуль 1: Матричная алгебра 14×14 над ℤ[1/2] и след]
namespace CliffordOdd.MatrixSl14

abbrev Idx14 := Fin 14
abbrev Mat14 := Idx14 → Idx14 → Int

structure DyadicMat14 where
  val  : Mat14
  pow2 : Nat

/-- Эквивалентность диадных матриц над ℤ[1/2]: `X.val / 2^X.pow2 = Y.val / 2^Y.pow2`. -/
def dEq (X Y : DyadicMat14) : Prop :=
  ∀ i j, (2 : Int) ^ Y.pow2 * X.val i j = (2 : Int) ^ X.pow2 * Y.val i j

def sum14Aux (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sum14Aux f k + f k

def sum14 (f : Idx14 → Int) : Int :=
  sum14Aux (fun k => if h : k < 14 then f ⟨k, h⟩ else 0) 14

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
def dBracket (X Y : DyadicMat14) : DyadicMat14 :=
  ⟨bracket X.val Y.val, X.pow2 + Y.pow2⟩

private theorem sum14Aux_add (f g : Nat → Int) :
    ∀ m, sum14Aux (fun k => f k + g k) m = sum14Aux f m + sum14Aux g m

  | 0 => rfl | m + 1 => by simp only [sum14Aux, sum14Aux_add f g m]; omega

private theorem sum14Aux_sub (f g : Nat → Int) :
    ∀ m, sum14Aux (fun k => f k - g k) m = sum14Aux f m - sum14Aux g m

  | 0 => rfl | m + 1 => by simp only [sum14Aux, sum14Aux_sub f g m]; omega

private theorem sum14Aux_smul (c : Int) (f : Nat → Int) :
    ∀ m, sum14Aux (fun k => c * f k) m = c * sum14Aux f m

  | 0 => by simp [sum14Aux] | m + 1 => by simp only [sum14Aux, sum14Aux_smul c f m, Int.mul_add]

private theorem sum14Aux_comm (f : Nat → Nat → Int) :
    ∀ m n, sum14Aux (fun i => sum14Aux (fun j => f i j) n) m =
           sum14Aux (fun j => sum14Aux (fun i => f i j) m) n

  | 0, n => by induction n with | zero => rfl | succ k ih => simp only [sum14Aux] at *; omega
  | m + 1, n => by simp only [sum14Aux, sum14Aux_comm f m n, sum14Aux_add]

theorem trace_bracket (A B : Mat14) : trace14 (bracket A B) = 0 := by
  let f : Nat → Nat → Int := fun i k =>
    if hi : i < 14 then (if hk : k < 14 then A ⟨i, hi⟩ ⟨k, hk⟩ * B ⟨k, hk⟩ ⟨i, hi⟩ else 0) else 0
  let g : Nat → Nat → Int := fun i k =>
    if hi : i < 14 then (if hk : k < 14 then B ⟨i, hi⟩ ⟨k, hk⟩ * A ⟨k, hk⟩ ⟨i, hi⟩ else 0) else 0
  have h1 : trace14 (bracket A B) = sum14Aux (fun i => sum14Aux (fun k => f i k - g i k) 14) 14 := by
    unfold trace14 bracket matSub matMul sum14
    congr 1; funext i; by_cases hi : i < 14
    · simp only [hi, ↓reduceDIte]; rw [← sum14Aux_sub]; congr 1; funext k; by_cases hk : k < 14 <;> simp [f, g, hi, hk]
    · simp [hi, f, g, sum14Aux]
  rw [h1]; simp only [sum14Aux_sub]
  have hswap : sum14Aux (fun i => sum14Aux (fun k => f i k) 14) 14 =
               sum14Aux (fun i => sum14Aux (fun k => g i k) 14) 14 := by
    rw [sum14Aux_comm]; congr 1; funext k; congr 1; funext i
    by_cases hi : i < 14 <;> by_cases hk : k < 14 <;> simp [f, g, hi, hk, Int.mul_comm]
  omega

theorem trace_zero_preserved {X Y : DyadicMat14} (hx : trace14 X.val = 0) (hy : trace14 Y.val = 0) :
    trace14 (dHalf X).val = 0 ∧ trace14 (dAdd X Y).val = 0 ∧
    trace14 (dSub X Y).val = 0 ∧ trace14 (dBracket X Y).val = 0 := by
  refine ⟨hx, ?_, ?_, trace_bracket X.val Y.val⟩
  · unfold dAdd trace14 matAdd matSmul sum14
    rw [sum14Aux_add]; have h2 : ∀ (c : Int) (M : Mat14), trace14 M = 0 →
      sum14Aux (fun k => if h : k < 14 then c * M ⟨k, h⟩ ⟨k, h⟩ else 0) 14 = 0 := by
        intro c M hm; have : (fun k => if h : k < 14 then c * M ⟨k, h⟩ ⟨k, h⟩ else 0) =
          (fun k => c * (if h : k < 14 then M ⟨k, h⟩ ⟨k, h⟩ else 0)) := by funext k; split <;> simp
        rw [this, sum14Aux_smul]; unfold trace14 sum14 at hm; rw [hm, Int.mul_zero]
    rw [h2 _ _ hx, h2 _ _ hy]; rfl
  · unfold dSub trace14 matSub matSmul sum14
    rw [sum14Aux_sub]; have h2 : ∀ (c : Int) (M : Mat14), trace14 M = 0 →
      sum14Aux (fun k => if h : k < 14 then c * M ⟨k, h⟩ ⟨k, h⟩ else 0) 14 = 0 := by
        intro c M hm; have : (fun k => if h : k < 14 then c * M ⟨k, h⟩ ⟨k, h⟩ else 0) =
          (fun k => c * (if h : k < 14 then M ⟨k, h⟩ ⟨k, h⟩ else 0)) := by funext k; split <;> simp
        rw [this, sum14Aux_smul]; unfold trace14 sum14 at hm; rw [hm, Int.mul_zero]
    rw [h2 _ _ hx, h2 _ _ hy]; rfl

end CliffordOdd.MatrixSl14
