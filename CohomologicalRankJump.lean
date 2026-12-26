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
-- === [RANKJUMP-BLOCK 2 START: Линейность свёртки Fin.foldl и перестановка двойной суммы] ===

private theorem foldl_zero_int (m : Nat) (f : Fin m → Int) (hz : ∀ k : Fin m, f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 = 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), hz ⟨d, hl⟩, Int.zero_add]
  exact gen m (Nat.le_refl m)

private theorem foldl_add_int (m : Nat) (f g : Fin m → Int) :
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

private theorem foldl_sub_int (m : Nat) (f g : Fin m → Int) :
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

private theorem foldl_comm_2d (m : Nat) (f : Fin m → Fin m → Int) :
    Fin.foldl m (fun acc i => acc + Fin.foldl m (fun acc₂ j => acc₂ + f i j) 0) 0 =
      Fin.foldl m (fun acc j => acc + Fin.foldl m (fun acc₁ i => acc₁ + f i j) 0) 0 := by
  have gen : ∀ (limJ : Nat) (hlJ : limJ ≤ m),
      Fin.foldl m (fun acc i => acc + Fin.foldl limJ (fun acc₂ (j : Fin limJ) =>
        acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0) 0 =
      Fin.foldl limJ (fun acc (j : Fin limJ) =>
        acc + Fin.foldl m (fun acc₁ i => acc₁ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0) 0 := by
    intro limJ; induction limJ with
    | zero => intro _; exact foldl_zero_int m (fun _ => 0) (fun _ => rfl)
    | succ d ih =>
      intro hlJ; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      have hbody : (fun acc i => acc + Fin.foldl (d + 1) (fun acc₂ (j : Fin (d + 1)) =>
          acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0) =
        (fun acc i => acc + (Fin.foldl d (fun acc₂ (j : Fin d) =>
          acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hlJ)⟩) 0 + f i ⟨d, hlJ⟩)) := by
        funext acc i; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [hbody, foldl_add_int m _ _, ih (Nat.le_of_succ_le hlJ)]
  exact gen m (Nat.le_refl m)

-- === [RANKJUMP-BLOCK 2 END] ===
