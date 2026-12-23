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
  if h1 : 1 ≤ x then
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

end CliffordOdd.BridgeCliffordSl
