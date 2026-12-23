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

end CliffordOdd.BridgeCliffordSl
