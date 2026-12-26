-- === [RANKJUMP-BLOCK 1A START: Ядро матричной алгебры и единое диадическое замыкание Z[1/2]] ===

/-!
# CohomologicalRankJump: Безусловный каскад `so(2^n - 2) -> sl(2^n - 2, Z[1/2]) -> u(2^n - 2, Z[1/2, i])`
Автономный верифицированный модуль на чистом ядре Lean 4 (`Init`, Zero-Mathlib, Zero-Sorry).
-/

namespace CliffordOdd.CohomologicalRankJump

abbrev Mat (m : Nat) := Fin m → Fin m → Int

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

def elemSkew {m : Nat} (u v : Fin m) : Mat m := matSub (elemE u v) (elemE v u)
def elemSym  {m : Nat} (u v : Fin m) : Mat m := matAdd (elemE u v) (elemE v u)
def elemDiag {m : Nat} (u v : Fin m) : Mat m := matSub (elemE u u) (elemE v v)

/-- Единая диадическая оболочка Ли над `ℤ[1/2]`, устраняющая разрыв масштабов `2^k`. -/
inductive DyadicLieSpan {m : Nat} (Gen : Mat m → Prop) : Mat m → Prop where
  | of_gen {A : Mat m} : Gen A → DyadicLieSpan Gen A
  | add {A B : Mat m} :
      DyadicLieSpan Gen A → DyadicLieSpan Gen B → DyadicLieSpan Gen (matAdd A B)
  | smul (c : Int) {A : Mat m} :
      DyadicLieSpan Gen A → DyadicLieSpan Gen (matSmul c A)
  | comm {A B : Mat m} :
      DyadicLieSpan Gen A → DyadicLieSpan Gen B → DyadicLieSpan Gen (matComm A B)
  | div2 {A : Mat m} :
      DyadicLieSpan Gen (matSmul 2 A) → DyadicLieSpan Gen A

/-- Целевой индуктивный инвариант: полный базис Шевалле `sl(m, ℤ[1/2])` без внешних допущений. -/
def HasFullChevalleySpan {m : Nat} (Gen : Mat m → Prop) : Prop :=
  (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemE u v)) ∧
  (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemDiag u v)) ∧
  (∀ X : Mat m, DyadicLieSpan Gen X → matTrace X = 0)

-- === [RANKJUMP-BLOCK 1A END] ===
