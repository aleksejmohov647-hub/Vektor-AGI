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
-- === [RANKJUMP-BLOCK 3 START: Бесследовость коммутатора и диадической оболочки] ===

theorem matTrace_add {m : Nat} (A B : Mat m) :
    matTrace (matAdd A B) = matTrace A + matTrace B :=
  foldl_add_int m (fun k => A k k) (fun k => B k k)

theorem matTrace_smul {m : Nat} (c : Int) (A : Mat m) :
    matTrace (matSmul c A) = c * matTrace A := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + matSmul c A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      c * Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim; induction lim with
    | zero => intro _; exact (Int.mul_zero c).symm
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]; exact (Int.mul_add c _ _).symm
  exact gen m (Nat.le_refl m)

theorem matTrace_comm_zero {m : Nat} (A B : Mat m) :
    matTrace (matComm A B) = 0 := by
  dsimp only [matComm, matTrace, matSub, matMul]
  rw [foldl_sub_int, foldl_comm_2d m (fun i k => A i k * B k i)]
  have hfn : (fun acc k => acc + Fin.foldl m (fun acc₁ i => acc₁ + A i k * B k i) 0) =
      (fun acc k => acc + Fin.foldl m (fun acc₁ i => acc₁ + B k i * A i k) 0) := by
    funext acc k
    refine congrArg (fun fn => acc + Fin.foldl m fn 0) ?_
    funext acc₁ i
    exact congrArg (acc₁ + ·) (Int.mul_comm (A i k) (B k i))
  rw [hfn, Int.sub_self]

/-- Инвариант бесследовости для всей диадической оболочки Ли `DyadicLieSpan Gen` (включая `div2`). -/
theorem trace_zero_of_dyadicLieSpan {m : Nat} {Gen : Mat m → Prop}
    (hgen : ∀ G : Mat m, Gen G → matTrace G = 0)
    {X : Mat m} (hX : DyadicLieSpan Gen X) :
    matTrace X = 0 := by
  induction hX with
  | of_gen hg => exact hgen _ hg
  | add _ _ ihA ihB => rw [matTrace_add, ihA, ihB, Int.add_zero]
  | smul c _ ihA => rw [matTrace_smul, ihA, Int.mul_zero]
  | comm _ _ => exact matTrace_comm_zero _ _
  | div2 _ ih =>
    rw [matTrace_smul] at ih
    change (2 : Int) * matTrace _ = 0 at ih
    omega

-- === [RANKJUMP-BLOCK 3 END] ===
-- === [RANKJUMP-BLOCK 4 START: Алгебра матричных единиц elemE и умножение справа/слева] ===

private theorem foldl_single_int (m : Nat) (f : Fin m → Int) (k₀ : Fin m)
    (hz : ∀ k : Fin m, k ≠ k₀ → f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = f k₀ := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      if h : k₀.val < lim then f k₀ else 0 := by
    intro lim; induction lim with
    | zero => intro _; rw [dite_eq_right (Nat.not_lt_zero k₀.val)]; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      by_cases hlast : d = k₀.val
      · have hk : (⟨d, hl⟩ : Fin m) = k₀ := Fin.ext hlast
        rw [dite_eq_right (by omega), dite_eq_left (by omega), Int.zero_add, hk]
      · have hne : (⟨d, hl⟩ : Fin m) ≠ k₀ := fun h => hlast (congrArg Fin.val h)
        rw [hz ⟨d, hl⟩ hne, Int.add_zero]
        by_cases hp : k₀.val < d
        · rw [dite_eq_left hp, dite_eq_left (by omega)]
        · rw [dite_eq_right hp, dite_eq_right (by omega)]
  have hres := gen m (Nat.le_refl m)
  rw [dite_eq_left k₀.isLt] at hres; exact hres

theorem matMul_elemE_left {m : Nat} (u v : Fin m) (B : Mat m) (i j : Fin m) :
    matMul (elemE u v) B i j = if i = u then B v j else 0 := by
  dsimp only [matMul, elemE]
  by_cases hiu : i = u
  · rw [ite_eq_left hiu, foldl_single_int m _ v (fun k hkv => by
      by_cases h : i = u ∧ k = v
      · exact absurd h.2 hkv
      · rw [ite_eq_right h, Int.zero_mul]), ite_eq_left ⟨hiu, rfl⟩, Int.one_mul]
  · rw [ite_eq_right hiu]; apply foldl_zero_int; intro k
    by_cases h : i = u ∧ k = v
    · exact absurd h.1 hiu
    · rw [ite_eq_right h, Int.zero_mul]

theorem matMul_elemE_right {m : Nat} (A : Mat m) (u v : Fin m) (i j : Fin m) :
    matMul A (elemE u v) i j = if j = v then A i u else 0 := by
  dsimp only [matMul, elemE]
  by_cases hjv : j = v
  · rw [ite_eq_left hjv, foldl_single_int m _ u (fun k hku => by
      by_cases h : k = u ∧ j = v
      · exact absurd h.1 hku
      · rw [ite_eq_right h, Int.mul_zero]), ite_eq_left ⟨rfl, hjv⟩, Int.mul_one]
  · rw [ite_eq_right hjv]; apply foldl_zero_int; intro k
    by_cases h : k = u ∧ j = v
    · exact absurd h.2 hjv
    · rw [ite_eq_right h, Int.mul_zero]

theorem matMul_elemE_eq {m : Nat} (a b d : Fin m) :
    matMul (elemE a b) (elemE b d) = elemE a d := by
  funext i j; rw [matMul_elemE_left]; dsimp only [elemE]
  by_cases hia : i = a
  · rw [ite_eq_left hia]; by_cases hjd : j = d
    · rw [ite_eq_left ⟨rfl, hjd⟩, ite_eq_left ⟨hia, hjd⟩]
    · have h1 : ¬(b = b ∧ j = d) := fun h => hjd h.2
      have h2 : ¬(i = a ∧ j = d) := fun h => hjd h.2
      rw [ite_eq_right h1, ite_eq_right h2]
  · rw [ite_eq_right hia, ite_eq_right (fun h : i = a ∧ j = d => hia h.1)]

theorem matMul_elemE_ne {m : Nat} (a b c d : Fin m) (hbc : b ≠ c) :
    matMul (elemE a b) (elemE c d) = fun _ _ => (0 : Int) := by
  funext i j; rw [matMul_elemE_left]; dsimp only [elemE]
  by_cases hia : i = a
  · rw [ite_eq_left hia, ite_eq_right (fun h : b = c ∧ j = d => hbc h.1)]
  · rw [ite_eq_right hia]

-- === [RANKJUMP-BLOCK 4 END] ===
-- === [RANKJUMP-BLOCK 5 START: Билинейность умножения и точные коммутаторы рёбер] ===

theorem matMul_add_left {m : Nat} (A B C : Mat m) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; dsimp only [matMul, matAdd]
  have hfn : (fun acc k => acc + (A i k + B i k) * C k j) =
      (fun acc k => acc + (A i k * C k j + B i k * C k j)) := by
    funext acc k; rw [Int.add_mul]
  rw [hfn, foldl_add_int m (fun k => A i k * C k j) (fun k => B i k * C k j)]

theorem matMul_sub_left {m : Nat} (A B C : Mat m) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j; dsimp only [matMul, matSub]
  have hfn : (fun acc k => acc + (A i k - B i k) * C k j) =
      (fun acc k => acc + (A i k * C k j - B i k * C k j)) := by
    funext acc k; rw [Int.sub_mul]
  rw [hfn, foldl_sub_int m (fun k => A i k * C k j) (fun k => B i k * C k j)]

theorem matMul_add_right {m : Nat} (A B C : Mat m) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; dsimp only [matMul, matAdd]
  have hfn : (fun acc k => acc + A i k * (B k j + C k j)) =
      (fun acc k => acc + (A i k * B k j + A i k * C k j)) := by
    funext acc k; rw [Int.mul_add]
  rw [hfn, foldl_add_int m (fun k => A i k * B k j) (fun k => A i k * C k j)]

theorem matMul_sub_right {m : Nat} (A B C : Mat m) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j; dsimp only [matMul, matSub]
  have hfn : (fun acc k => acc + A i k * (B k j - C k j)) =
      (fun acc k => acc + (A i k * B k j - A i k * C k j)) := by
    funext acc k; rw [Int.mul_sub]
  rw [hfn, foldl_sub_int m (fun k => A i k * B k j) (fun k => A i k * C k j)]

theorem comm_elemSkew_chain {m : Nat} (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    matComm (elemSkew a b) (elemSkew b c) = elemSkew a c := by
  dsimp only [matComm, elemSkew]
  rw [matMul_sub_left (elemE a b) (elemE b a), matMul_sub_right (elemE a b),
      matMul_sub_right (elemE b a), matMul_sub_left (elemE b c) (elemE c b),
      matMul_sub_right (elemE b c), matMul_sub_right (elemE c b),
      matMul_elemE_eq a b c, matMul_elemE_ne a b c b hbc,
      matMul_elemE_ne b a b c hab, matMul_elemE_ne b a c b hac,
      matMul_elemE_ne b c a b hac.symm, matMul_elemE_ne b c b a hbc.symm,
      matMul_elemE_ne c b a b hab.symm, matMul_elemE_eq c b a]
  funext i j; dsimp only [matSub]; omega

theorem comm_elemSym_elemSkew {m : Nat} (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    matComm (elemSym a b) (elemSkew b c) = elemSym a c := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left (elemE a b) (elemE b a), matMul_sub_right (elemE a b),
      matMul_sub_right (elemE b a), matMul_sub_left (elemE b c) (elemE c b),
      matMul_add_right (elemE b c), matMul_add_right (elemE c b),
      matMul_elemE_eq a b c, matMul_elemE_ne a b c b hbc,
      matMul_elemE_ne b a b c hab, matMul_elemE_ne b a c b hac,
      matMul_elemE_ne b c a b hac.symm, matMul_elemE_ne b c b a hbc.symm,
      matMul_elemE_ne c b a b hab.symm, matMul_elemE_eq c b a]
  funext i j; dsimp only [matAdd, matSub]; omega

-- === [RANKJUMP-BLOCK 5 END] ===

-- === [RANKJUMP-BLOCK 6 START: Тор Картана, комбинаторы графа и транзитивность Шевалле] ===

theorem elemSym_symm {m : Nat} (u v : Fin m) : elemSym u v = elemSym v u := by
  funext i j; dsimp only [elemSym, matAdd]; omega

theorem comm_elemSym_elemSkew_diag {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemSym u v) (elemSkew u v) = matSmul (-2) (elemDiag u v) := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left (elemE u v) (elemE v u), matMul_sub_right (elemE u v),
      matMul_sub_right (elemE v u), matMul_sub_left (elemE u v) (elemE v u),
      matMul_add_right (elemE u v), matMul_add_right (elemE v u),
      matMul_elemE_ne u v u v huv.symm, matMul_elemE_eq u v u,
      matMul_elemE_eq v u v, matMul_elemE_ne v u v u huv]
  funext i j; dsimp only [matAdd, matSub, matSmul, elemDiag]; omega

def DyadicSkewReach {m : Nat} (Gen : Mat m → Prop) (u v : Fin m) : Prop :=
  DyadicLieSpan Gen (elemSkew u v)

theorem dyadic_reach_refl {m : Nat} {Gen : Mat m → Prop} (hne : ∃ G, Gen G) (u : Fin m) :
    DyadicSkewReach Gen u u := by
  obtain ⟨G, hG⟩ := hne
  have h0 : elemSkew u u = matAdd G (matSmul (-1) G) := by
    funext i j; dsimp only [elemSkew, matSub, matAdd, matSmul]; omega
  dsimp only [DyadicSkewReach]; rw [h0]
  exact DyadicLieSpan.add (DyadicLieSpan.of_gen hG) (DyadicLieSpan.smul (-1) (DyadicLieSpan.of_gen hG))

theorem dyadic_reach_symm {m : Nat} {Gen : Mat m → Prop} {u v : Fin m}
    (h : DyadicSkewReach Gen u v) : DyadicSkewReach Gen v u := by
  have hflip : matSmul (-1) (elemSkew u v) = elemSkew v u := by
    funext i j; dsimp only [matSmul, elemSkew, matSub]; omega
  dsimp only [DyadicSkewReach]; rw [← hflip]; exact DyadicLieSpan.smul (-1) h

theorem dyadic_reach_trans {m : Nat} {Gen : Mat m → Prop} (hne : ∃ G, Gen G) {u v w : Fin m}
    (huv : DyadicSkewReach Gen u v) (hvw : DyadicSkewReach Gen v w) :
    DyadicSkewReach Gen u w := by
  by_cases huw : u = w
  · rw [huw]; exact dyadic_reach_refl hne w
  by_cases huv_eq : u = v
  · rw [huv_eq]; exact hvw
  by_cases hvw_eq : v = w
  · rw [← hvw_eq]; exact huv
  have hc := DyadicLieSpan.comm huv hvw
  rw [comm_elemSkew_chain u v w huv_eq huw hvw_eq] at hc; exact hc

theorem cartan_full_expansion {m : Nat} {Gen : Mat m → Prop}
    (hconn : ∀ u v : Fin m, DyadicSkewReach Gen u v)
    (u₀ v₀ : Fin m) (hne₀ : u₀ ≠ v₀) (hsym₀ : DyadicLieSpan Gen (elemSym u₀ v₀)) :
    (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemE u v)) ∧
    (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemDiag u v)) := by
  have hstep1 : ∀ w : Fin m, w ≠ u₀ → DyadicLieSpan Gen (elemSym u₀ w) := by
    intro w hwu₀
    by_cases hwv₀ : w = v₀
    · rw [hwv₀]; exact hsym₀
    · have hc := DyadicLieSpan.comm hsym₀ (hconn v₀ w)
      rw [comm_elemSym_elemSkew u₀ v₀ w hne₀ (Ne.symm hwu₀) (Ne.symm hwv₀)] at hc; exact hc
  have hsym_all : ∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemSym u v) := by
    intro u v huv
    by_cases huu₀ : u = u₀
    · rw [huu₀] at huv; rw [huu₀]; exact hstep1 v (Ne.symm huv)
    · have h1 : DyadicLieSpan Gen (elemSym u u₀) := by rw [elemSym_symm]; exact hstep1 u huu₀
      by_cases hvu₀ : v = u₀
      · rw [hvu₀]; exact h1
      · have hc := DyadicLieSpan.comm h1 (hconn u₀ v)
        rw [comm_elemSym_elemSkew u u₀ v huu₀ huv (Ne.symm hvu₀)] at hc; exact hc
  refine ⟨fun u v huv => ?_, fun u v huv => ?_⟩
  · have hsum := DyadicLieSpan.add (hsym_all u v huv) (hconn u v)
    have h2e : matAdd (elemSym u v) (elemSkew u v) = matSmul 2 (elemE u v) := by
      funext i j; dsimp only [matAdd, elemSym, elemSkew, matSub, matSmul]; omega
    rw [h2e] at hsum; exact DyadicLieSpan.div2 hsum
  · have hc := DyadicLieSpan.comm (hsym_all u v huv) (hconn u v)
    rw [comm_elemSym_elemSkew_diag u v huv] at hc
    have hpos : matSmul (-1) (matSmul (-2) (elemDiag u v)) = matSmul 2 (elemDiag u v) := by
      funext i j; dsimp only [matSmul]; omega
    have hc2 := DyadicLieSpan.smul (-1) hc
    rw [hpos] at hc2; exact DyadicLieSpan.div2 hc2

-- === [RANKJUMP-BLOCK 6 END] ===
-- === [RANKJUMP-BLOCK 7 START: Выколотый куб, сжатые сдвиги и коцепь Фазы III] ===

abbrev CubeIdx (n : Nat) := Fin (2 ^ n)
def workDim (n : Nat) : Nat := 2 ^ n - 2
abbrev WorkIdx (n : Nat) := Fin (workDim n)
abbrev Cochain2 (n : Nat) := CubeIdx n → CubeIdx n → Int

private theorem one_shiftLeft_lt_two_pow {a n : Nat} (ha : a < n) : 1 <<< a < 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by omega) ha

def basisCubeIdx {n : Nat} (a : Fin n) : CubeIdx n :=
  ⟨1 <<< a.val, one_shiftLeft_lt_two_pow a.isLt⟩

def workToCubeIdx {n : Nat} (j : WorkIdx n) : CubeIdx n :=
  ⟨j.val + 1, by have hj := j.isLt; dsimp only [workDim] at hj; omega⟩

def compressedL {n : Nat} (F : Cochain2 n) (a : Fin n) : Mat (workDim n) :=
  fun i j =>
    if ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1 then
      F (basisCubeIdx a) (workToCubeIdx j)
    else 0

def compressedR {n : Nat} (F : Cochain2 n) (b : Fin n) : Mat (workDim n) :=
  fun i j =>
    if ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1 then
      F (workToCubeIdx j) (basisCubeIdx b)
    else 0

inductive CompressedGen {n : Nat} (F : Cochain2 n) : Mat (workDim n) → Prop where
  | left (a : Fin n) : CompressedGen F (compressedL F a)
  | right (b : Fin n) : CompressedGen F (compressedR F b)

theorem compressedGen_nonempty {n : Nat} (hn : 1 ≤ n) (F : Cochain2 n) :
    ∃ G : Mat (workDim n), CompressedGen F G :=
  ⟨compressedL F ⟨0, hn⟩, CompressedGen.left ⟨0, hn⟩⟩

/-- Коцепь Фазы III (`ε = 1`): `T_{2,1}(x, y) = (-1)^{x_0 y_0 ⊕ x_0 y_1 y_2}`. -/
def slTwistCochain (n : Nat) : Cochain2 n :=
  fun x y =>
    let b0 := (x.val &&& 1) &&& (y.val &&& 1)
    let b1 := (x.val &&& 1) &&& ((y.val >>> 1) &&& 1) &&& ((y.val >>> 2) &&& 1)
    if (b0 ^^^ b1) = 1 then -1 else 1

-- === [RANKJUMP-BLOCK 7 END] ===
-- === [RANKJUMP-BLOCK 8 START: Бесследовость сжатых генераторов и оболочки Ли] ===

private theorem shiftLeft_xor_ne_self (a x : Nat) : ((1 <<< a) ^^^ x) ≠ x := by
  intro h
  have h1 : ((1 <<< a) ^^^ x) ^^^ x = x ^^^ x := congrArg (· ^^^ x) h
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
  rw [Nat.shiftLeft_eq, Nat.one_mul] at h1
  have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
  omega

theorem trace_compressedL_zero {n : Nat} (F : Cochain2 n) (a : Fin n) :
    matTrace (compressedL F a) = 0 := by
  dsimp only [matTrace]
  apply foldl_zero_int; intro k
  dsimp only [compressedL]
  exact ite_eq_right (shiftLeft_xor_ne_self a.val (k.val + 1))

theorem trace_compressedR_zero {n : Nat} (F : Cochain2 n) (b : Fin n) :
    matTrace (compressedR F b) = 0 := by
  dsimp only [matTrace]
  apply foldl_zero_int; intro k
  dsimp only [compressedR]
  exact ite_eq_right (fun h => shiftLeft_xor_ne_self b.val (k.val + 1)
    ((Nat.xor_comm (1 <<< b.val) (k.val + 1)).trans h))

/-- Любой оператор в диадической оболочке сжатой алгебры Клиффорда имеет нулевой след (`⊆ sl(2^n - 2)`). -/
theorem trace_zero_of_compressed_span {n : Nat} (F : Cochain2 n)
    {X : Mat (workDim n)} (hX : DyadicLieSpan (CompressedGen F) X) :
    matTrace X = 0 := by
  refine trace_zero_of_dyadicLieSpan (fun G hG => ?_) hX
  cases hG with
  | left a => exact trace_compressedL_zero F a
  | right b => exact trace_compressedR_zero F b

-- === [RANKJUMP-BLOCK 8 END] ===
-- === [RANKJUMP-BLOCK 9 START: Вложение слоёв W_n -> W_{n+1} и побитовая локализация] ===

private theorem two_pow_lt_two_pow_succ (n : Nat) : 2 ^ n < 2 ^ (n + 1) := by
  rw [Nat.pow_succ]; have hp := Nat.two_pow_pos n; omega

def embedLower {n : Nat} (u : WorkIdx n) : WorkIdx (n + 1) :=
  ⟨u.val, by have hu := u.isLt; dsimp only [workDim] at hu ⊢; have hp := two_pow_lt_two_pow_succ n; omega⟩

def embedUpper {n : Nat} (u : WorkIdx n) : WorkIdx (n + 1) :=
  ⟨u.val + 2 ^ n, by have hu := u.isLt; dsimp only [workDim] at hu ⊢; have hp := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩

def eqLowIdx (n : Nat) (hn : 0 < n) : WorkIdx (n + 1) :=
  ⟨2 ^ n - 2, by have hp : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn; dsimp only [workDim]; rw [Nat.pow_succ]; omega⟩

def eqHighIdx (n : Nat) (hn : 0 < n) : WorkIdx (n + 1) :=
  ⟨2 ^ n - 1, by have hp : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn; dsimp only [workDim]; rw [Nat.pow_succ]; omega⟩

theorem embedLower_ne_embedUpper {n : Nat} (u v : WorkIdx n) : embedLower u ≠ embedUpper v := by
  intro h; have hv := congrArg Fin.val h; dsimp only [embedLower, embedUpper] at hv
  have hu := u.isLt; dsimp only [workDim] at hu; omega

theorem embedLower_inj {n : Nat} {u v : WorkIdx n} (h : embedLower u = embedLower v) : u = v := by
  have hv := congrArg Fin.val h; dsimp only [embedLower] at hv; exact Fin.ext hv

theorem embedUpper_inj {n : Nat} {u v : WorkIdx n} (h : embedUpper u = embedUpper v) : u = v := by
  have hv := congrArg Fin.val h; dsimp only [embedUpper] at hv; exact Fin.ext (by omega)

private theorem two_pow_add_of_lt {k n : Nat} (hkn : k < n) : ∃ d : Nat, 2 ^ n = 2 ^ k * (2 * 2 ^ d) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hkn; refine ⟨d, ?_⟩
  rw [hd, Nat.add_assoc, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ d) 2]

theorem add_two_pow_eq_xor {n y : Nat} (hy : y < 2 ^ n) : y + 2 ^ n = y ^^^ 2 ^ n := by
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_xor]
  by_cases hkn : k < n
  · obtain ⟨d, hmul⟩ := two_pow_add_of_lt hkn
    have h2 : (2 ^ n).testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hmul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k), Nat.mul_mod_right]; rfl
    have hdiv : (y + 2 ^ n) / 2 ^ k = 2 * 2 ^ d + y / 2 ^ k := by rw [Nat.add_comm, hmul, Nat.mul_add_div (Nat.two_pow_pos k)]
    have hmod : ((y + 2 ^ n) / 2 ^ k) % 2 = (y / 2 ^ k) % 2 := by rw [hdiv, Nat.mul_add_mod_self_left]
    rw [h2, Bool.xor_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hmod]
  · have hge : n ≤ k := by omega
    have hyk : y.testBit k = false := by
      have hpow_le : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; rfl
    rw [hyk, Bool.false_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.eq_or_lt_of_le hge with rfl | hlt
    · rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_self (Nat.two_pow_pos n), Nat.div_eq_of_lt hy, Nat.zero_add]
    · have hpow_lt : 2 ^ n < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
      have h2n_le : 2 ^ n + 2 ^ n ≤ 2 ^ k := by
        have hsucc : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt
        rw [Nat.pow_succ, Nat.mul_two] at hsucc; exact hsucc
      rw [Nat.div_eq_of_lt (by omega : y + 2 ^ n < 2 ^ k), Nat.div_eq_of_lt hpow_lt]

theorem xor_add_two_pow_of_lt {a n y : Nat} (ha : a < n) (hy : y < 2 ^ n) :
    (1 <<< a) ^^^ (y + 2 ^ n) = ((1 <<< a) ^^^ y) + 2 ^ n := by
  have hea : 1 <<< a < 2 ^ n := one_shiftLeft_lt_two_pow ha
  have hxor_lt : (1 <<< a) ^^^ y < 2 ^ n := Nat.xor_lt_two_pow hea hy
  rw [add_two_pow_eq_xor hy, add_two_pow_eq_xor hxor_lt, Nat.xor_assoc]

-- === [RANKJUMP-BLOCK 9 END] ===
-- === [RANKJUMP-BLOCK 10 START: Редукция коцепи Фазы III на полукубах W_{n+1}] ===

private theorem shiftRight_add_two_pow_of_lt {s n : Nat} (hs : s < n) (y : Nat) :
    (y + 2 ^ n) >>> s = (y >>> s) + 2 ^ (n - s) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hs
  have hsub : n - s = d + 1 := by omega
  have hmul : 2 ^ n = 2 ^ s * 2 ^ (d + 1) := by rw [hd, Nat.add_assoc, Nat.pow_add]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hsub, Nat.add_comm y (2 ^ n),
      hmul, Nat.mul_add_div (Nat.two_pow_pos s), Nat.add_comm]

private theorem and_one_add_two_pow_succ (z d : Nat) :
    (z + 2 ^ (d + 1)) &&& 1 = z &&& 1 := by
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.testBit_and]
  cases k with
  | zero =>
    rw [Nat.testBit_zero, Nat.testBit_zero]
    have h1 : decide ((1 : Nat) % 2 = 1) = true := by decide
    rw [h1, Bool.and_true, Bool.and_true, Nat.add_comm z (2 ^ (d + 1)), Nat.pow_succ,
        Nat.mul_comm (2 ^ d) 2, Nat.mul_add_mod_self_left 2 (2 ^ d) z, Nat.testBit_zero]
  | succ m =>
    have hlt : 1 < 2 ^ (m + 1) := Nat.lt_of_lt_of_le (by decide : 1 < 2)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ m + 1))
    have h1 : (1 : Nat).testBit (m + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
    rw [h1, Bool.and_false, Bool.and_false]

theorem slTwistCochain_upper_right {n : Nat} (hn : 4 ≤ n) (x y : Nat)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    slTwistCochain (n + 1) ⟨x, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩
      ⟨y + 2 ^ n, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ =
    slTwistCochain n ⟨x, hx⟩ ⟨y, hy⟩ := by
  dsimp only [slTwistCochain]
  have hn1 : 1 < n := by omega
  have hn2 : 2 < n := by omega
  have hb0 : (y + 2 ^ n) &&& 1 = y &&& 1 := by
    have hsub0 : n = (n - 1) + 1 := by omega
    rw [hsub0]; exact and_one_add_two_pow_succ y (n - 1)
  have hb1 : ((y + 2 ^ n) >>> 1) &&& 1 = (y >>> 1) &&& 1 := by
    rw [shiftRight_add_two_pow_of_lt hn1 y]
    have hsub1 : n - 1 = (n - 2) + 1 := by omega
    rw [hsub1]; exact and_one_add_two_pow_succ (y >>> 1) (n - 2)
  have hb2 : ((y + 2 ^ n) >>> 2) &&& 1 = (y >>> 2) &&& 1 := by
    rw [shiftRight_add_two_pow_of_lt hn2 y]
    have hsub2 : n - 2 = (n - 3) + 1 := by omega
    rw [hsub2]; exact and_one_add_two_pow_succ (y >>> 2) (n - 3)
  rw [hb0, hb1, hb2]

theorem slTwistCochain_upper_left {n : Nat} (hn : 1 ≤ n) (x y : Nat)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    slTwistCochain (n + 1)
      ⟨x + 2 ^ n, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩
      ⟨y, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ =
    slTwistCochain n ⟨x, hx⟩ ⟨y, hy⟩ := by
  dsimp only [slTwistCochain]
  have hsub : n = (n - 1) + 1 := by omega
  have hb0 : (x + 2 ^ n) &&& 1 = x &&& 1 := by
    rw [hsub]; exact and_one_add_two_pow_succ x (n - 1)
  rw [hb0]

-- === [RANKJUMP-BLOCK 10 END] ===
-- === [RANKJUMP-BLOCK 11 START: Блочная редукция L_a и R_b на полукубах для T_{2,1}] ===

theorem sl_compressedL_lower_eq {n : Nat} (a : Fin n) (i j : WorkIdx n) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (slTwistCochain (n + 1)) a' (embedLower i) (embedLower j) =
      compressedL (slTwistCochain n) a i j := by
  intro a'
  dsimp only [compressedL, embedLower, slTwistCochain, basisCubeIdx, workToCubeIdx, a']

theorem sl_compressedR_lower_eq {n : Nat} (b : Fin n) (i j : WorkIdx n) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (slTwistCochain (n + 1)) b' (embedLower i) (embedLower j) =
      compressedR (slTwistCochain n) b i j := by
  intro b'
  dsimp only [compressedR, embedLower, slTwistCochain, basisCubeIdx, workToCubeIdx, b']

theorem sl_compressedL_upper_eq {n : Nat} (hn : 4 ≤ n) (a : Fin n) (i j : WorkIdx n) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (slTwistCochain (n + 1)) a' (embedUpper i) (embedUpper j) =
      compressedL (slTwistCochain n) a i j := by
  intro a'; dsimp only [compressedL, embedUpper, basisCubeIdx, workToCubeIdx]
  have hj : j.val + 1 < 2 ^ n := by have h := j.isLt; dsimp only [workDim] at h; omega
  have hea : 1 <<< a.val < 2 ^ n := (basisCubeIdx a).isLt
  have hadd : j.val + 2 ^ n + 1 = (j.val + 1) + 2 ^ n := by omega
  have hxor : (1 <<< a.val) ^^^ (j.val + 2 ^ n + 1) = ((1 <<< a.val) ^^^ (j.val + 1)) + 2 ^ n := by
    rw [hadd]; exact xor_add_two_pow_of_lt a.isLt hj
  by_cases hcond : ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1
  · have hcond' : ((1 <<< a'.val) ^^^ (j.val + 2 ^ n + 1)) = i.val + 2 ^ n + 1 := by
      dsimp only [a']; rw [hxor, hcond]; omega
    rw [ite_eq_left hcond', ite_eq_left hcond]
    have hidx : (⟨j.val + 2 ^ n + 1, by have h := j.isLt; dsimp only [workDim] at h; have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ : CubeIdx (n + 1)) =
      ⟨(j.val + 1) + 2 ^ n, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ := Fin.ext hadd
    exact (congrArg (slTwistCochain (n + 1) ⟨1 <<< a'.val, (basisCubeIdx a').isLt⟩) hidx).trans
      (slTwistCochain_upper_right hn (1 <<< a.val) (j.val + 1) hea hj)
  · have hcond' : ((1 <<< a'.val) ^^^ (j.val + 2 ^ n + 1)) ≠ i.val + 2 ^ n + 1 := by
      dsimp only [a']; rw [hxor]; omega
    rw [ite_eq_right hcond', ite_eq_right hcond]

theorem sl_compressedR_upper_eq {n : Nat} (_hn : 4 ≤ n) (b : Fin n) (i j : WorkIdx n) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (slTwistCochain (n + 1)) b' (embedUpper i) (embedUpper j) =
      compressedR (slTwistCochain n) b i j := by
  intro b'; dsimp only [compressedR, embedUpper, basisCubeIdx, workToCubeIdx]
  have hj : j.val + 1 < 2 ^ n := by have h := j.isLt; dsimp only [workDim] at h; omega
  have heb : 1 <<< b.val < 2 ^ n := (basisCubeIdx b).isLt
  have hadd : j.val + 2 ^ n + 1 = (j.val + 1) + 2 ^ n := by omega
  have hxor : (j.val + 2 ^ n + 1) ^^^ (1 <<< b.val) = ((j.val + 1) ^^^ (1 <<< b.val)) + 2 ^ n := by
    rw [Nat.xor_comm, hadd, xor_add_two_pow_of_lt b.isLt hj, Nat.xor_comm]
  by_cases hcond : ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1
  · have hcond' : ((j.val + 2 ^ n + 1) ^^^ (1 <<< b'.val)) = i.val + 2 ^ n + 1 := by
      dsimp only [b']; rw [hxor, hcond]; omega
    rw [ite_eq_left hcond', ite_eq_left hcond]
    have hidx : (⟨j.val + 2 ^ n + 1, by have h := j.isLt; dsimp only [workDim] at h; have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ : CubeIdx (n + 1)) =
      ⟨(j.val + 1) + 2 ^ n, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ := Fin.ext hadd
    exact (congrArg (fun x => slTwistCochain (n + 1) x ⟨1 <<< b'.val, (basisCubeIdx b').isLt⟩) hidx).trans
      (slTwistCochain_upper_left (by have := b.isLt; omega) (j.val + 1) (1 <<< b.val) hj heb)
  · have hcond' : ((j.val + 2 ^ n + 1) ^^^ (1 <<< b'.val)) ≠ i.val + 2 ^ n + 1 := by
      dsimp only [b']; rw [hxor]; omega
    rw [ite_eq_right hcond', ite_eq_right hcond]

-- === [RANKJUMP-BLOCK 11 END] ===
-- === [RANKJUMP-BLOCK 12 START: Блочный подъём матриц liftLower и liftUpper] ===

def liftLower {n : Nat} (M : Mat (workDim n)) : Mat (workDim (n + 1)) :=
  fun p q =>
    if hp : p.val < workDim n then
      if hq : q.val < workDim n then M ⟨p.val, hp⟩ ⟨q.val, hq⟩ else 0
    else 0

def liftUpper {n : Nat} (M : Mat (workDim n)) : Mat (workDim (n + 1)) :=
  fun p q =>
    if hp : 2 ^ n ≤ p.val then
      if hq : 2 ^ n ≤ q.val then
        M ⟨p.val - 2 ^ n, by
            have h := p.isLt; dsimp only [workDim] at h ⊢
            have hdim : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
            omega⟩
          ⟨q.val - 2 ^ n, by
            have h := q.isLt; dsimp only [workDim] at h ⊢
            have hdim : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
            omega⟩
      else 0
    else 0

theorem liftLower_elemSkew {n : Nat} (u v : WorkIdx n) :
    liftLower (elemSkew u v) = elemSkew (embedLower u) (embedLower v) := by
  funext p q; dsimp only [liftLower, elemSkew, matSub, elemE]
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · rw [dite_eq_left hp, dite_eq_left hq]; dsimp only [embedLower]; simp only [Fin.ext_iff]
    · rw [dite_eq_left hp, dite_eq_right hq]
      rw [ite_eq_right (fun h : p = embedLower u ∧ q = embedLower v => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedLower] at hv; rw [hv]; exact v.isLt)),
          ite_eq_right (fun h : p = embedLower v ∧ q = embedLower u => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedLower] at hv; rw [hv]; exact u.isLt)), Int.sub_self]
  · rw [dite_eq_right hp]
    rw [ite_eq_right (fun h : p = embedLower u ∧ q = embedLower v => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedLower] at hv; rw [hv]; exact u.isLt)),
        ite_eq_right (fun h : p = embedLower v ∧ q = embedLower u => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedLower] at hv; rw [hv]; exact v.isLt)), Int.sub_self]

theorem liftUpper_elemSkew {n : Nat} (u v : WorkIdx n) :
    liftUpper (elemSkew u v) = elemSkew (embedUpper u) (embedUpper v) := by
  funext p q; dsimp only [liftUpper, elemSkew, matSub, elemE]
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · rw [dite_eq_left hp, dite_eq_left hq]; dsimp only [embedUpper]
      have h1 : (p.val - 2 ^ n = u.val ∧ q.val - 2 ^ n = v.val) ↔ (p.val = u.val + 2 ^ n ∧ q.val = v.val + 2 ^ n) := by omega
      have h2 : (p.val - 2 ^ n = v.val ∧ q.val - 2 ^ n = u.val) ↔ (p.val = v.val + 2 ^ n ∧ q.val = u.val + 2 ^ n) := by omega
      simp only [Fin.ext_iff, h1, h2]
    · rw [dite_eq_left hp, dite_eq_right hq]
      rw [ite_eq_right (fun h : p = embedUpper u ∧ q = embedUpper v => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedUpper] at hv; omega)),
          ite_eq_right (fun h : p = embedUpper v ∧ q = embedUpper u => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedUpper] at hv; omega)), Int.sub_self]
  · rw [dite_eq_right hp]
    rw [ite_eq_right (fun h : p = embedUpper u ∧ q = embedUpper v => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedUpper] at hv; omega)),
        ite_eq_right (fun h : p = embedUpper v ∧ q = embedUpper u => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedUpper] at hv; omega)), Int.sub_self]

-- === [RANKJUMP-BLOCK 12 END] ===
-- === [RANKJUMP-BLOCK 13 START: Линейность liftLower/liftUpper и подъём elemDiag/elemSym] ===

theorem liftLower_add {n : Nat} (A B : Mat (workDim n)) :
    liftLower (matAdd A B) = matAdd (liftLower A) (liftLower B) := by
  funext p q; dsimp only [liftLower, matAdd]
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp, dite_eq_left hq, dite_eq_left hq, dite_eq_left hq]
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp, dite_eq_right hq, dite_eq_right hq, dite_eq_right hq, Int.add_zero]
  · rw [dite_eq_right hp, dite_eq_right hp, dite_eq_right hp, Int.add_zero]

theorem liftLower_smul {n : Nat} (c : Int) (A : Mat (workDim n)) :
    liftLower (matSmul c A) = matSmul c (liftLower A) := by
  funext p q; dsimp only [liftLower, matSmul]
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hq, dite_eq_left hq]
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_right hq, dite_eq_right hq, Int.mul_zero]
  · rw [dite_eq_right hp, dite_eq_right hp, Int.mul_zero]

theorem liftLower_sub {n : Nat} (A B : Mat (workDim n)) :
    liftLower (matSub A B) = matSub (liftLower A) (liftLower B) := by
  have h1 : matSub A B = matAdd A (matSmul (-1) B) := by funext i j; dsimp only [matSub, matAdd, matSmul]; omega
  have h2 : matSub (liftLower A) (liftLower B) = matAdd (liftLower A) (matSmul (-1) (liftLower B)) := by
    funext i j; dsimp only [matSub, matAdd, matSmul]; omega
  rw [h1, h2, liftLower_add, liftLower_smul]

theorem liftUpper_add {n : Nat} (A B : Mat (workDim n)) :
    liftUpper (matAdd A B) = matAdd (liftUpper A) (liftUpper B) := by
  funext p q; dsimp only [liftUpper, matAdd]
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp, dite_eq_left hq, dite_eq_left hq, dite_eq_left hq]
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp, dite_eq_right hq, dite_eq_right hq, dite_eq_right hq, Int.add_zero]
  · rw [dite_eq_right hp, dite_eq_right hp, dite_eq_right hp, Int.add_zero]

theorem liftUpper_smul {n : Nat} (c : Int) (A : Mat (workDim n)) :
    liftUpper (matSmul c A) = matSmul c (liftUpper A) := by
  funext p q; dsimp only [liftUpper, matSmul]
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hq, dite_eq_left hq]
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_right hq, dite_eq_right hq, Int.mul_zero]
  · rw [dite_eq_right hp, dite_eq_right hp, Int.mul_zero]

theorem liftUpper_sub {n : Nat} (A B : Mat (workDim n)) :
    liftUpper (matSub A B) = matSub (liftUpper A) (liftUpper B) := by
  have h1 : matSub A B = matAdd A (matSmul (-1) B) := by funext i j; dsimp only [matSub, matAdd, matSmul]; omega
  have h2 : matSub (liftUpper A) (liftUpper B) = matAdd (liftUpper A) (matSmul (-1) (liftUpper B)) := by
    funext i j; dsimp only [matSub, matAdd, matSmul]; omega
  rw [h1, h2, liftUpper_add, liftUpper_smul]

theorem liftLower_elemDiag {n : Nat} (u v : WorkIdx n) :
    liftLower (elemDiag u v) = elemDiag (embedLower u) (embedLower v) := by
  funext p q; dsimp only [liftLower, elemDiag, matSub, elemE]
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · rw [dite_eq_left hp, dite_eq_left hq]; dsimp only [embedLower]; simp only [Fin.ext_iff]
    · rw [dite_eq_left hp, dite_eq_right hq]
      rw [ite_eq_right (fun h : p = embedLower u ∧ q = embedLower u => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedLower] at hv; rw [hv]; exact u.isLt)),
          ite_eq_right (fun h : p = embedLower v ∧ q = embedLower v => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedLower] at hv; rw [hv]; exact v.isLt)), Int.sub_self]
  · rw [dite_eq_right hp]
    rw [ite_eq_right (fun h : p = embedLower u ∧ q = embedLower u => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedLower] at hv; rw [hv]; exact u.isLt)),
        ite_eq_right (fun h : p = embedLower v ∧ q = embedLower v => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedLower] at hv; rw [hv]; exact v.isLt)), Int.sub_self]

theorem liftUpper_elemDiag {n : Nat} (u v : WorkIdx n) :
    liftUpper (elemDiag u v) = elemDiag (embedUpper u) (embedUpper v) := by
  funext p q; dsimp only [liftUpper, elemDiag, matSub, elemE]
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · rw [dite_eq_left hp, dite_eq_left hq]; dsimp only [embedUpper]
      have h1 : (p.val - 2 ^ n = u.val ∧ q.val - 2 ^ n = u.val) ↔ (p.val = u.val + 2 ^ n ∧ q.val = u.val + 2 ^ n) := by omega
      have h2 : (p.val - 2 ^ n = v.val ∧ q.val - 2 ^ n = v.val) ↔ (p.val = v.val + 2 ^ n ∧ q.val = v.val + 2 ^ n) := by omega
      simp only [Fin.ext_iff, h1, h2]
    · rw [dite_eq_left hp, dite_eq_right hq]
      rw [ite_eq_right (fun h : p = embedUpper u ∧ q = embedUpper u => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedUpper] at hv; omega)),
          ite_eq_right (fun h : p = embedUpper v ∧ q = embedUpper v => hq (by have hv := congrArg Fin.val h.2; dsimp only [embedUpper] at hv; omega)), Int.sub_self]
  · rw [dite_eq_right hp]
    rw [ite_eq_right (fun h : p = embedUpper u ∧ q = embedUpper u => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedUpper] at hv; omega)),
        ite_eq_right (fun h : p = embedUpper v ∧ q = embedUpper v => hp (by have hv := congrArg Fin.val h.1; dsimp only [embedUpper] at hv; omega)), Int.sub_self]

-- === [RANKJUMP-BLOCK 13 END] ===
-- === [RANKJUMP-BLOCK 14 START: Свёртка нижнего полукуба и гомоморфизм liftLower_comm] ===

private theorem foldl_trunc_lower (n : Nat) (hn : 2 ≤ n) (g : WorkIdx (n + 1) → Int)
    (hz : ∀ k : WorkIdx (n + 1), ¬(k.val < workDim n) → g k = 0) :
    Fin.foldl (workDim (n + 1)) (fun acc k => acc + g k) 0 =
    Fin.foldl (workDim n) (fun acc k => acc + g (embedLower k)) 0 := by
  have hlt : workDim n < workDim (n + 1) := by
    have hp4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    dsimp only [workDim]; rw [Nat.pow_succ, Nat.mul_two]; omega
  have gen : ∀ (lim : Nat) (hl : lim ≤ workDim (n + 1)),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      if h : lim ≤ workDim n then
        Fin.foldl lim (fun acc (k : Fin lim) => acc + g (embedLower ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩)) 0
      else
        Fin.foldl (workDim n) (fun acc k => acc + g (embedLower k)) 0 := by
    intro lim; induction lim with
    | zero => intro _; rw [dite_eq_left (Nat.zero_le _)]; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      by_cases hsd : d + 1 ≤ workDim n
      · rw [dite_eq_left (Nat.le_of_succ_le hsd), dite_eq_left hsd, Fin.foldl_succ_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]; rfl
      · rw [dite_eq_right hsd, hz ⟨d, hl⟩ (by dsimp only; omega), Int.add_zero]
        by_cases hd : d ≤ workDim n
        · rw [dite_eq_left hd]
          have hfin : ∀ (m : Nat) (hm : m = workDim n),
              Fin.foldl m (fun acc (k : Fin m) => acc + g (embedLower ⟨k.val, hm ▸ k.isLt⟩)) 0 =
              Fin.foldl (workDim n) (fun acc k => acc + g (embedLower k)) 0 := by
            intro m hm; subst hm; rfl
          exact hfin d (by omega)
        · rw [dite_eq_right hd]
  have h0 := gen (workDim (n + 1)) (Nat.le_refl _)
  rw [dite_eq_right (by omega : ¬(workDim (n + 1) ≤ workDim n))] at h0; exact h0

theorem liftLower_mul {n : Nat} (hn : 2 ≤ n) (A B : Mat (workDim n)) :
    liftLower (matMul A B) = matMul (liftLower A) (liftLower B) := by
  funext p q; dsimp only [liftLower, matMul]
  by_cases hp : p.val < workDim n
  · by_cases hq : q.val < workDim n
    · rw [dite_eq_left hp, dite_eq_left hq]
      rw [foldl_trunc_lower n hn _ (fun k hk => by rw [dite_eq_right hk, Int.mul_zero])]
      refine congrArg (fun fn => Fin.foldl (workDim n) fn 0) ?_
      funext acc k
      have hk : (embedLower k).val < workDim n := k.isLt
      rw [dite_eq_left hp, dite_eq_left hk, dite_eq_left hk, dite_eq_left hq]; rfl
    · rw [dite_eq_left hp, dite_eq_right hq]; symm
      apply foldl_zero_int; intro k
      by_cases hk : k.val < workDim n
      · rw [dite_eq_left hk, dite_eq_right hq, Int.mul_zero]
      · rw [dite_eq_right hk, Int.mul_zero]
  · rw [dite_eq_right hp]; symm
    apply foldl_zero_int; intro _; rw [dite_eq_right hp, Int.zero_mul]

theorem liftLower_comm {n : Nat} (hn : 2 ≤ n) (A B : Mat (workDim n)) :
    liftLower (matComm A B) = matComm (liftLower A) (liftLower B) := by
  dsimp only [matComm]; rw [liftLower_sub, liftLower_mul hn A B, liftLower_mul hn B A]

-- === [RANKJUMP-BLOCK 14 END] ===
-- === [RANKJUMP-BLOCK 15 START: Свёртка верхнего полукуба через сдвиг] ===

theorem sub_two_pow_lt_workDim {n : Nat} (p : WorkIdx (n + 1)) (hp : 2 ^ n ≤ p.val) :
    p.val - 2 ^ n < workDim n := by
  have : p.val < 2 ^ (n + 1) - 2 := p.isLt
  have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
  dsimp only [workDim]
  omega

private def natSumU : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | d + 1, f => natSumU d f + f d

private theorem foldl_eq_natSumU (m : Nat) (f : Nat → Int) :
    Fin.foldl m (fun acc (k : Fin m) => acc + f k.val) 0 = natSumU m f := by
  induction m with
  | zero => rfl
  | succ d ih =>
    rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last, natSumU]; rw [ih]

private theorem natSumU_zero (a : Nat) (f : Nat → Int) (hz : ∀ k : Nat, k < a → f k = 0) :
    natSumU a f = 0 := by
  induction a with
  | zero => rfl
  | succ d ih =>
    dsimp only [natSumU]
    rw [ih (fun k hk => hz k (Nat.lt_succ_of_lt hk)), hz d (Nat.lt_succ_self d), Int.add_zero]

private theorem natSumU_split (a b : Nat) (f : Nat → Int) (hz : ∀ k : Nat, k < a → f k = 0) :
    natSumU (a + b) f = natSumU b (fun d => f (a + d)) := by
  induction b with
  | zero => exact natSumU_zero a f hz
  | succ d ih => rw [Nat.add_succ]; dsimp only [natSumU]; rw [ih]

theorem foldl_shift_upper (n : Nat) (hn : 2 ≤ n) (g : WorkIdx (n + 1) → Int)
    (hz : ∀ k : WorkIdx (n + 1), ¬(2 ^ n ≤ k.val) → g k = 0) :
    Fin.foldl (workDim (n + 1)) (fun acc k => acc + g k) 0 =
    Fin.foldl (workDim n) (fun acc k => acc + g (embedUpper k)) 0 := by
  have hdim : workDim (n + 1) = 2 ^ n + workDim n := by
    have : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    dsimp only [workDim]; rw [Nat.pow_succ, Nat.mul_two]; omega
  let f : Nat → Int := fun k => if hk : k < workDim (n + 1) then g ⟨k, hk⟩ else 0
  have hL : (fun acc (k : WorkIdx (n + 1)) => acc + g k) =
      (fun acc (k : WorkIdx (n + 1)) => acc + f k.val) := by
    funext acc k; dsimp only [f]; rw [dite_eq_left k.isLt]
  have hR : (fun acc (k : WorkIdx n) => acc + g (embedUpper k)) =
      (fun acc (k : WorkIdx n) => acc + f (2 ^ n + k.val)) := by
    funext acc k
    have : (embedUpper k).val < workDim (n + 1) := (embedUpper k).isLt
    have hlt : 2 ^ n + k.val < workDim (n + 1) := by dsimp only [embedUpper] at this; omega
    have heq : (⟨2 ^ n + k.val, hlt⟩ : WorkIdx (n + 1)) = embedUpper k := by
      apply Fin.ext; dsimp only [embedUpper]; omega
    dsimp only [f]
    have hd : (if hk : 2 ^ n + k.val < workDim (n + 1) then g ⟨2 ^ n + k.val, hk⟩ else 0) =
        g ⟨2 ^ n + k.val, hlt⟩ :=
      dite_eq_left (c := 2 ^ n + k.val < workDim (n + 1))
        (t := fun hk => g ⟨2 ^ n + k.val, hk⟩) (e := fun _ => (0 : Int)) hlt
    exact (congrArg (fun x => acc + g x) heq.symm).trans (congrArg (acc + ·) hd.symm)
  rw [hL, hR, foldl_eq_natSumU (workDim (n + 1)) f,
      foldl_eq_natSumU (workDim n) (fun d => f (2 ^ n + d)), hdim]
  exact natSumU_split (2 ^ n) (workDim n) f (fun k hk => by
    have hlt : k < workDim (n + 1) := by omega
    dsimp only [f]; rw [dite_eq_left hlt]; exact hz ⟨k, hlt⟩ (by dsimp only; omega))

-- === [RANKJUMP-BLOCK 15 END] ===
-- === [RANKJUMP-BLOCK 16 START: Гомоморфизм верхнего полукуба liftUpper_mul и liftUpper_comm] ===

private theorem liftUpper_apply_pos {n : Nat} (M : Mat (workDim n)) (p q : WorkIdx (n + 1))
    (hp : 2 ^ n ≤ p.val) (hq : 2 ^ n ≤ q.val) :
    liftUpper M p q = M ⟨p.val - 2 ^ n, sub_two_pow_lt_workDim p hp⟩ ⟨q.val - 2 ^ n, sub_two_pow_lt_workDim q hq⟩ := by
  dsimp only [liftUpper]; rw [dite_eq_left hp, dite_eq_left hq]

theorem liftUpper_mul {n : Nat} (hn : 2 ≤ n) (A B : Mat (workDim n)) :
    liftUpper (matMul A B) = matMul (liftUpper A) (liftUpper B) := by
  funext p q
  by_cases hp : 2 ^ n ≤ p.val
  · by_cases hq : 2 ^ n ≤ q.val
    · rw [liftUpper_apply_pos (matMul A B) p q hp hq]
      dsimp only [matMul]
      rw [foldl_shift_upper n hn _ (fun k hk => by
            dsimp only [liftUpper]; rw [dite_eq_right hk, Int.mul_zero])]
      refine congrArg (fun fn => Fin.foldl (workDim n) fn 0) ?_
      funext acc k
      have hk : 2 ^ n ≤ (embedUpper k).val := by dsimp only [embedUpper]; omega
      have hfin : (⟨(embedUpper k).val - 2 ^ n, sub_two_pow_lt_workDim (embedUpper k) hk⟩ : WorkIdx n) = k :=
        Fin.ext (by dsimp only [embedUpper]; omega)
      have hA : liftUpper A p (embedUpper k) = A ⟨p.val - 2 ^ n, sub_two_pow_lt_workDim p hp⟩ k :=
        (liftUpper_apply_pos A p (embedUpper k) hp hk).trans
          (congrArg (A ⟨p.val - 2 ^ n, sub_two_pow_lt_workDim p hp⟩) hfin)
      have hB : liftUpper B (embedUpper k) q = B k ⟨q.val - 2 ^ n, sub_two_pow_lt_workDim q hq⟩ :=
        (liftUpper_apply_pos B (embedUpper k) q hk hq).trans
          (congrArg (fun x => B x ⟨q.val - 2 ^ n, sub_two_pow_lt_workDim q hq⟩) hfin)
      rw [hA, hB]
    · have hLHS : liftUpper (matMul A B) p q = 0 := by
        dsimp only [liftUpper]; rw [dite_eq_left hp, dite_eq_right hq]
      rw [hLHS]; symm; dsimp only [matMul]
      apply foldl_zero_int; intro k; dsimp only [liftUpper]
      by_cases hk : 2 ^ n ≤ k.val
      · rw [dite_eq_left hk, dite_eq_right hq, Int.mul_zero]
      · rw [dite_eq_right hk, Int.mul_zero]
  · have hLHS : liftUpper (matMul A B) p q = 0 := by
      dsimp only [liftUpper]; rw [dite_eq_right hp]
    rw [hLHS]; symm; dsimp only [matMul]
    apply foldl_zero_int; intro _; dsimp only [liftUpper]; rw [dite_eq_right hp, Int.zero_mul]

theorem liftUpper_comm {n : Nat} (hn : 2 ≤ n) (A B : Mat (workDim n)) :
    liftUpper (matComm A B) = matComm (liftUpper A) (liftUpper B) := by
  dsimp only [matComm]; rw [liftUpper_sub, liftUpper_mul hn A B, liftUpper_mul hn B A]

-- === [RANKJUMP-BLOCK 16 END] ===

-- === [RANKJUMP-BLOCK 17A START: Квадранты LL и UU для L_a^{(n+1)}] ===

private theorem xor_lt_two_pow_iff {a x n : Nat} (ha : a < 2 ^ n) :
    (a ^^^ x) < 2 ^ n ↔ x < 2 ^ n := by
  refine ⟨fun h => ?_, fun h => Nat.xor_lt_two_pow ha h⟩
  have h1 : a ^^^ (a ^^^ x) = x := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [← h1]; exact Nat.xor_lt_two_pow ha h

private theorem compressedL_sl_quad_LL (n : Nat) (a : Fin n) (p q : WorkIdx (n + 1))
    (hp : p.val < workDim n) (hq : q.val < workDim n) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (slTwistCochain (n + 1)) a' p q =
      matAdd (liftLower (compressedL (slTwistCochain n) a)) (liftUpper (compressedL (slTwistCochain n) a)) p q := by
  intro a'; dsimp only [matAdd, liftLower, liftUpper]
  have : p.val < 2 ^ n - 2 := hp
  have hup : ¬(2 ^ n ≤ p.val) := by omega
  rw [dite_eq_left hp, dite_eq_left hq, dite_eq_right hup, Int.add_zero]
  exact sl_compressedL_lower_eq a ⟨p.val, hp⟩ ⟨q.val, hq⟩

private theorem compressedL_sl_quad_UU (n : Nat) (hn : 4 ≤ n) (a : Fin n) (p q : WorkIdx (n + 1))
    (hp : 2 ^ n ≤ p.val) (hq : 2 ^ n ≤ q.val) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (slTwistCochain (n + 1)) a' p q =
      matAdd (liftLower (compressedL (slTwistCochain n) a)) (liftUpper (compressedL (slTwistCochain n) a)) p q := by
  intro a'; dsimp only [matAdd, liftLower, liftUpper]
  have : ¬(p.val < 2 ^ n - 2) := by omega
  have hlow : ¬(p.val < workDim n) := this
  rw [dite_eq_right hlow, dite_eq_left hp, dite_eq_left hq, Int.zero_add]
  let p0 : WorkIdx n := ⟨p.val - 2 ^ n, sub_two_pow_lt_workDim p hp⟩
  let q0 : WorkIdx n := ⟨q.val - 2 ^ n, sub_two_pow_lt_workDim q hq⟩
  have hp_eq : p = embedUpper p0 := Fin.ext (by dsimp only [embedUpper, p0]; omega)
  have hq_eq : q = embedUpper q0 := Fin.ext (by dsimp only [embedUpper, q0]; omega)
  exact (congrArg (fun x => compressedL (slTwistCochain (n + 1)) a' x q) hp_eq).trans
    ((congrArg (compressedL (slTwistCochain (n + 1)) a' (embedUpper p0)) hq_eq).trans
      (sl_compressedL_upper_eq hn a p0 q0))

-- === [RANKJUMP-BLOCK 17A END] ===
-- === [RANKJUMP-BLOCK 17B START: Внедиагональные квадранты L_a^{(n+1)}] ===

private theorem compressedL_sl_quad_off (n : Nat) (hn : 4 ≤ n) (a : Fin n) (p q : WorkIdx (n + 1))
    (h1 : p.val < 2 ^ n - 2 → ¬(q.val < 2 ^ n - 2)) (h2 : 2 ^ n ≤ p.val → ¬(2 ^ n ≤ q.val))
    (hp_ne1 : p.val ≠ 2 ^ n - 2) (hp_ne2 : p.val ≠ 2 ^ n - 1)
    (hq_ne1 : q.val ≠ 2 ^ n - 2) (hq_ne2 : q.val ≠ 2 ^ n - 1) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (slTwistCochain (n + 1)) a' p q =
      matAdd (liftLower (compressedL (slTwistCochain n) a)) (liftUpper (compressedL (slTwistCochain n) a)) p q := by
  intro a'; have ha : 1 <<< a.val < 2 ^ n := (basisCubeIdx a).isLt
  have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hRHS : matAdd (liftLower (compressedL (slTwistCochain n) a)) (liftUpper (compressedL (slTwistCochain n) a)) p q = 0 := by
    dsimp only [matAdd, liftLower, liftUpper]
    by_cases hp_l : p.val < workDim n
    · have : p.val < 2 ^ n - 2 := hp_l
      have hnot_ql : ¬(q.val < workDim n) := by exact h1 this
      rw [dite_eq_left hp_l, dite_eq_right hnot_ql, dite_eq_right (by omega : ¬(2 ^ n ≤ p.val)), Int.add_zero]
    · rw [dite_eq_right hp_l]; by_cases hp_u : 2 ^ n ≤ p.val
      · rw [dite_eq_left hp_u, dite_eq_right (h2 hp_u), Int.zero_add]
      · rw [dite_eq_right hp_u, Int.zero_add]
  rw [hRHS]; dsimp only [compressedL, a']
  by_cases hp_l : p.val < 2 ^ n - 2
  · apply ite_eq_right; intro hxor
    have : ¬(q.val < 2 ^ n - 2) := h1 hp_l
    have : q.val + 1 < 2 ^ n := (xor_lt_two_pow_iff ha).mp (by rw [hxor]; omega)
    omega
  · by_cases hp_u : 2 ^ n ≤ p.val
    · apply ite_eq_right; intro hxor
      have : ¬(2 ^ n ≤ q.val) := h2 hp_u
      have : (1 <<< a.val) ^^^ (q.val + 1) < 2 ^ n := Nat.xor_lt_two_pow ha (by omega)
      rw [hxor] at this; omega
    · exfalso; omega

-- === [RANKJUMP-BLOCK 17B END] ===
-- === [RANKJUMP-BLOCK 17C START: Финальная сборка расщепления L_a^{(n+1)} вне экватора] ===

theorem compressedL_sl_split_off_eq (n : Nat) (hn : 4 ≤ n) (a : Fin n) (p q : WorkIdx (n + 1))
    (hp_ne1 : p.val ≠ 2 ^ n - 2) (hp_ne2 : p.val ≠ 2 ^ n - 1)
    (hq_ne1 : q.val ≠ 2 ^ n - 2) (hq_ne2 : q.val ≠ 2 ^ n - 1) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (slTwistCochain (n + 1)) a' p q =
      matAdd (liftLower (compressedL (slTwistCochain n) a)) (liftUpper (compressedL (slTwistCochain n) a)) p q := by
  have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  by_cases hp_l : p.val < workDim n
  · by_cases hq_l : q.val < workDim n
    · exact compressedL_sl_quad_LL n a p q hp_l hq_l
    · exact compressedL_sl_quad_off n hn a p q (fun _ => (hq_l : ¬(q.val < 2 ^ n - 2)))
        (fun hp_u => by have : p.val < 2 ^ n - 2 := hp_l; omega) hp_ne1 hp_ne2 hq_ne1 hq_ne2
  · by_cases hp_u : 2 ^ n ≤ p.val
    · by_cases hq_u : 2 ^ n ≤ q.val
      · exact compressedL_sl_quad_UU n hn a p q hp_u hq_u
      · exact compressedL_sl_quad_off n hn a p q (fun h => by exfalso; exact hp_l (h : p.val < workDim n))
          (fun _ => hq_u) hp_ne1 hp_ne2 hq_ne1 hq_ne2
    · exfalso; have : ¬(p.val < 2 ^ n - 2) := hp_l; omega

-- === [RANKJUMP-BLOCK 17C END] ===
-- === [RANKJUMP-BLOCK 18A START: Квадранты LL и UU для R_b^{(n+1)}] ===

private theorem compressedR_sl_quad_LL (n : Nat) (b : Fin n) (p q : WorkIdx (n + 1))
    (hp : p.val < workDim n) (hq : q.val < workDim n) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (slTwistCochain (n + 1)) b' p q =
      matAdd (liftLower (compressedR (slTwistCochain n) b)) (liftUpper (compressedR (slTwistCochain n) b)) p q := by
  intro b'; dsimp only [matAdd, liftLower, liftUpper]
  have : p.val < 2 ^ n - 2 := hp
  have hup : ¬(2 ^ n ≤ p.val) := by omega
  rw [dite_eq_left hp, dite_eq_left hq, dite_eq_right hup, Int.add_zero]
  exact sl_compressedR_lower_eq b ⟨p.val, hp⟩ ⟨q.val, hq⟩

private theorem compressedR_sl_quad_UU (n : Nat) (hn : 4 ≤ n) (b : Fin n) (p q : WorkIdx (n + 1))
    (hp : 2 ^ n ≤ p.val) (hq : 2 ^ n ≤ q.val) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (slTwistCochain (n + 1)) b' p q =
      matAdd (liftLower (compressedR (slTwistCochain n) b)) (liftUpper (compressedR (slTwistCochain n) b)) p q := by
  intro b'; dsimp only [matAdd, liftLower, liftUpper]
  have : ¬(p.val < 2 ^ n - 2) := by omega
  have hlow : ¬(p.val < workDim n) := this
  rw [dite_eq_right hlow, dite_eq_left hp, dite_eq_left hq, Int.zero_add]
  let p0 : WorkIdx n := ⟨p.val - 2 ^ n, sub_two_pow_lt_workDim p hp⟩
  let q0 : WorkIdx n := ⟨q.val - 2 ^ n, sub_two_pow_lt_workDim q hq⟩
  have hp_eq : p = embedUpper p0 := Fin.ext (by dsimp only [embedUpper, p0]; omega)
  have hq_eq : q = embedUpper q0 := Fin.ext (by dsimp only [embedUpper, q0]; omega)
  exact (congrArg (fun x => compressedR (slTwistCochain (n + 1)) b' x q) hp_eq).trans
    ((congrArg (compressedR (slTwistCochain (n + 1)) b' (embedUpper p0)) hq_eq).trans
      (sl_compressedR_upper_eq hn b p0 q0))

-- === [RANKJUMP-BLOCK 18A END] ===
-- === [RANKJUMP-BLOCK 18B START: Внедиагональные квадранты R_b^{(n+1)}] ===

private theorem compressedR_sl_quad_off (n : Nat) (hn : 4 ≤ n) (b : Fin n) (p q : WorkIdx (n + 1))
    (h1 : p.val < 2 ^ n - 2 → ¬(q.val < 2 ^ n - 2)) (h2 : 2 ^ n ≤ p.val → ¬(2 ^ n ≤ q.val))
    (hp_ne1 : p.val ≠ 2 ^ n - 2) (hp_ne2 : p.val ≠ 2 ^ n - 1)
    (hq_ne1 : q.val ≠ 2 ^ n - 2) (hq_ne2 : q.val ≠ 2 ^ n - 1) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (slTwistCochain (n + 1)) b' p q =
      matAdd (liftLower (compressedR (slTwistCochain n) b)) (liftUpper (compressedR (slTwistCochain n) b)) p q := by
  intro b'; have hb : 1 <<< b.val < 2 ^ n := (basisCubeIdx b).isLt
  have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hRHS : matAdd (liftLower (compressedR (slTwistCochain n) b)) (liftUpper (compressedR (slTwistCochain n) b)) p q = 0 := by
    dsimp only [matAdd, liftLower, liftUpper]
    by_cases hp_l : p.val < workDim n
    · have : p.val < 2 ^ n - 2 := hp_l
      have hnot_ql : ¬(q.val < workDim n) := by exact h1 this
      rw [dite_eq_left hp_l, dite_eq_right hnot_ql, dite_eq_right (by omega : ¬(2 ^ n ≤ p.val)), Int.add_zero]
    · rw [dite_eq_right hp_l]; by_cases hp_u : 2 ^ n ≤ p.val
      · rw [dite_eq_left hp_u, dite_eq_right (h2 hp_u), Int.zero_add]
      · rw [dite_eq_right hp_u, Int.zero_add]
  rw [hRHS]; dsimp only [compressedR, b']
  by_cases hp_l : p.val < 2 ^ n - 2
  · apply ite_eq_right; intro hxor; rw [Nat.xor_comm] at hxor
    have : ¬(q.val < 2 ^ n - 2) := h1 hp_l
    have : q.val + 1 < 2 ^ n := (xor_lt_two_pow_iff hb).mp (by rw [hxor]; omega); omega
  · by_cases hp_u : 2 ^ n ≤ p.val
    · apply ite_eq_right; intro hxor; rw [Nat.xor_comm] at hxor
      have : ¬(2 ^ n ≤ q.val) := h2 hp_u
      have : (1 <<< b.val) ^^^ (q.val + 1) < 2 ^ n := Nat.xor_lt_two_pow hb (by omega)
      rw [hxor] at this; omega
    · exfalso; omega

-- === [RANKJUMP-BLOCK 18B END] ===

-- === [RANKJUMP-BLOCK 18C START: Финальная сборка расщепления R_b^{(n+1)} вне экватора] ===

theorem compressedR_sl_split_off_eq (n : Nat) (hn : 4 ≤ n) (b : Fin n) (p q : WorkIdx (n + 1))
    (hp_ne1 : p.val ≠ 2 ^ n - 2) (hp_ne2 : p.val ≠ 2 ^ n - 1)
    (hq_ne1 : q.val ≠ 2 ^ n - 2) (hq_ne2 : q.val ≠ 2 ^ n - 1) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (slTwistCochain (n + 1)) b' p q =
      matAdd (liftLower (compressedR (slTwistCochain n) b)) (liftUpper (compressedR (slTwistCochain n) b)) p q := by
  have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  by_cases hp_l : p.val < workDim n
  · by_cases hq_l : q.val < workDim n
    · exact compressedR_sl_quad_LL n b p q hp_l hq_l
    · exact compressedR_sl_quad_off n hn b p q (fun _ => (hq_l : ¬(q.val < 2 ^ n - 2)))
        (fun hp_u => by have : p.val < 2 ^ n - 2 := hp_l; omega) hp_ne1 hp_ne2 hq_ne1 hq_ne2
  · by_cases hp_u : 2 ^ n ≤ p.val
    · by_cases hq_u : 2 ^ n ≤ q.val
      · exact compressedR_sl_quad_UU n hn b p q hp_u hq_u
      · exact compressedR_sl_quad_off n hn b p q (fun h => by exfalso; exact hp_l (h : p.val < workDim n))
          (fun _ => hq_u) hp_ne1 hp_ne2 hq_ne1 hq_ne2
    · exfalso; have : ¬(p.val < 2 ^ n - 2) := hp_l; omega

-- === [RANKJUMP-BLOCK 18C END] ===
-- === [RANKJUMP-BLOCK 19A START: Действие тора Картана [H_{u,v}, E_{u,v}] = 2 E_{u,v}] ===

theorem matComm_elemDiag_elemE {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemDiag u v) (elemE u v) = matSmul 2 (elemE u v) := by
  dsimp only [matComm, elemDiag]
  rw [matMul_sub_left (elemE u u) (elemE v v) (elemE u v),
      matMul_sub_right (elemE u v) (elemE u u) (elemE v v),
      matMul_elemE_eq u u v, matMul_elemE_ne v v u v huv.symm,
      matMul_elemE_ne u v u u huv.symm, matMul_elemE_eq u v v]
  funext i j; dsimp only [matSub, matSmul]; omega

-- === [RANKJUMP-BLOCK 19A END] ===
-- === [RANKJUMP-BLOCK 19B START: Точная весовая формула двойного коммутатора с H_{u,v}] ===

private theorem matComm_elemDiag_apply {m : Nat} (u v : Fin m) (X : Mat m) (i j : Fin m) :
    matComm (elemDiag u v) X i j =
      ((if i = u then X u j else 0) - (if i = v then X v j else 0)) -
      ((if j = u then X i u else 0) - (if j = v then X i v else 0)) := by
  dsimp only [matComm, elemDiag, matSub]
  rw [matMul_sub_left (elemE u u) (elemE v v) X, matMul_sub_right X (elemE u u) (elemE v v)]
  dsimp only [matSub]; rw [matMul_elemE_left, matMul_elemE_left, matMul_elemE_right, matMul_elemE_right]

private theorem ite_eq_left' {α : Type} {c : Prop} [h : Decidable c] (hc : c) (t e : α) :
    @ite α c h t e = t := by
  cases h with | isFalse hn => exact absurd hc hn | isTrue _ => rfl

private theorem ite_eq_right' {α : Type} {c : Prop} [h : Decidable c] (hc : ¬c) (t e : α) :
    @ite α c h t e = e := by
  cases h with | isFalse _ => rfl | isTrue hp => exact absurd hp hc

def diagWeight {m : Nat} (u v i j : Fin m) : Int :=
  ((if i = u then 1 else 0) - (if i = v then 1 else 0)) -
  ((if j = u then 1 else 0) - (if j = v then 1 else 0))

theorem matComm_elemDiag_eq_diagWeight {m : Nat} (u v : Fin m) (X : Mat m) (i j : Fin m) :
    matComm (elemDiag u v) X i j = diagWeight u v i j * X i j := by
  have h1 : (if i = u then X u j else 0) = (if i = u then (1 : Int) else 0) * X i j := by
    by_cases h : i = u
    · rw [ite_eq_left' h, ite_eq_left' h, h, Int.one_mul]
    · rw [ite_eq_right' h, ite_eq_right' h, Int.zero_mul]
  have h2 : (if i = v then X v j else 0) = (if i = v then (1 : Int) else 0) * X i j := by
    by_cases h : i = v
    · rw [ite_eq_left' h, ite_eq_left' h, h, Int.one_mul]
    · rw [ite_eq_right' h, ite_eq_right' h, Int.zero_mul]
  have h3 : (if j = u then X i u else 0) = (if j = u then (1 : Int) else 0) * X i j := by
    by_cases h : j = u
    · rw [ite_eq_left' h, ite_eq_left' h, h, Int.one_mul]
    · rw [ite_eq_right' h, ite_eq_right' h, Int.zero_mul]
  have h4 : (if j = v then X i v else 0) = (if j = v then (1 : Int) else 0) * X i j := by
    by_cases h : j = v
    · rw [ite_eq_left' h, ite_eq_left' h, h, Int.one_mul]
    · rw [ite_eq_right' h, ite_eq_right' h, Int.zero_mul]
  rw [matComm_elemDiag_apply, h1, h2, h3, h4]
  dsimp only [diagWeight]; rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]

theorem double_comm_elemDiag_apply {m : Nat} (M : Mat m) (u v i j : Fin m) :
    matComm (elemDiag u v) (matComm (elemDiag u v) M) i j =
      diagWeight u v i j * (diagWeight u v i j * M i j) := by
  rw [matComm_elemDiag_eq_diagWeight, matComm_elemDiag_eq_diagWeight]

-- === [RANKJUMP-BLOCK 19B END] ===
-- === [RANKJUMP-BLOCK 20A START: Кубический фильтр [H, [H, [H, M]]] - [H, M]] ===

private theorem diagWeight_cubic_cases {m : Nat} (u v i j : Fin m) (huv : u ≠ v) :
    (diagWeight u v i j * diagWeight u v i j - 1) * diagWeight u v i j =
      (if i = u ∧ j = v then 6 else 0) + (if i = v ∧ j = u then -6 else 0) := by
  dsimp only [diagWeight]
  by_cases hiu : i = u
  · have hiv : i ≠ v := fun h => huv (hiu.symm.trans h)
    rw [ite_eq_left' hiu, ite_eq_right' hiv, ite_eq_right' (fun h : i = v ∧ j = u => hiv h.1)]
    by_cases hju : j = u
    · have hjv : j ≠ v := fun h => huv (hju.symm.trans h)
      rw [ite_eq_left' hju, ite_eq_right' hjv, ite_eq_right' (fun h : i = u ∧ j = v => hjv h.2)]; decide
    · by_cases hjv : j = v
      · rw [ite_eq_right' hju, ite_eq_left' hjv, ite_eq_left' ⟨hiu, hjv⟩]; decide
      · rw [ite_eq_right' hju, ite_eq_right' hjv, ite_eq_right' (fun h : i = u ∧ j = v => hjv h.2)]; decide
  · by_cases hiv : i = v
    · rw [ite_eq_right' hiu, ite_eq_left' hiv, ite_eq_right' (fun h : i = u ∧ j = v => hiu h.1)]
      by_cases hju : j = u
      · have hjv : j ≠ v := fun h => huv (hju.symm.trans h)
        rw [ite_eq_left' hju, ite_eq_right' hjv, ite_eq_left' ⟨hiv, hju⟩]; decide
      · by_cases hjv : j = v
        · rw [ite_eq_right' hju, ite_eq_left' hjv, ite_eq_right' (fun h : i = v ∧ j = u => hju h.2)]; decide
        · rw [ite_eq_right' hju, ite_eq_right' hjv, ite_eq_right' (fun h : i = v ∧ j = u => hju h.2)]; decide
    · rw [ite_eq_right' hiu, ite_eq_right' hiv,
          ite_eq_right' (fun h : i = u ∧ j = v => hiu h.1), ite_eq_right' (fun h : i = v ∧ j = u => hiv h.1)]
      by_cases hju : j = u
      · have hjv : j ≠ v := fun h => huv (hju.symm.trans h)
        rw [ite_eq_left' hju, ite_eq_right' hjv]; decide
      · by_cases hjv : j = v
        · rw [ite_eq_right' hju, ite_eq_left' hjv]; decide
        · rw [ite_eq_right' hju, ite_eq_right' hjv]; decide

theorem cubic_filter_elemDiag {m : Nat} (M : Mat m) (u v : Fin m) (huv : u ≠ v) :
    matSub (matComm (elemDiag u v) (matComm (elemDiag u v) (matComm (elemDiag u v) M)))
           (matComm (elemDiag u v) M) =
      matAdd (matSmul (6 * M u v) (elemE u v)) (matSmul (-6 * M v u) (elemE v u)) := by
  funext i j; dsimp only [matSub, matAdd, matSmul, elemE]
  rw [double_comm_elemDiag_apply, matComm_elemDiag_eq_diagWeight, ← Int.mul_assoc]
  have hw : (diagWeight u v i j * diagWeight u v i j) * (diagWeight u v i j * M i j) -
      diagWeight u v i j * M i j =
      ((diagWeight u v i j * diagWeight u v i j - 1) * diagWeight u v i j) * M i j := by
    rw [Int.sub_mul, Int.sub_mul, Int.one_mul, ← Int.mul_assoc]
  rw [hw, diagWeight_cubic_cases u v i j huv, Int.add_mul]
  by_cases h1 : i = u ∧ j = v
  · have h2 : ¬(i = v ∧ j = u) := fun h => huv (h1.1.symm.trans h.1)
    rw [ite_eq_left' h1, ite_eq_left' h1, ite_eq_right' h2, ite_eq_right' h2, h1.1, h1.2, Int.mul_one, Int.mul_zero]; omega
  · by_cases h2 : i = v ∧ j = u
    · rw [ite_eq_right' h1, ite_eq_right' h1, ite_eq_left' h2, ite_eq_left' h2, h2.1, h2.2, Int.mul_zero, Int.mul_one]; omega
    · rw [ite_eq_right' h1, ite_eq_right' h1, ite_eq_right' h2, ite_eq_right' h2, Int.mul_zero, Int.mul_zero]; omega

-- === [RANKJUMP-BLOCK 20A END] ===
-- === [RANKJUMP-BLOCK 20B START: Извлечение 3 * M_{u,v} E_{u,v} и 3 * S_{u,v} из кубического фильтра] ===

private theorem matComm_elemDiag_cubic_out {m : Nat} (u v : Fin m) (huv : u ≠ v) (a b : Int) :
    matComm (elemDiag u v) (matAdd (matSmul a (elemE u v)) (matSmul b (elemE v u))) =
      matAdd (matSmul (2 * a) (elemE u v)) (matSmul (-2 * b) (elemE v u)) := by
  funext i j
  rw [matComm_elemDiag_eq_diagWeight]
  dsimp only [diagWeight, matAdd, matSmul, elemE]
  by_cases h1 : i = u ∧ j = v
  · have hiu : i = u := h1.1
    have hjv : j = v := h1.2
    have hiv : i ≠ v := fun h => huv (hiu.symm.trans h)
    have hju : j ≠ u := fun h => huv (h.symm.trans hjv)
    have h2 : ¬(i = v ∧ j = u) := fun h => hiv h.1
    rw [ite_eq_left' hiu, ite_eq_right' hiv, ite_eq_right' hju, ite_eq_left' hjv,
        ite_eq_left' h1, ite_eq_right' h2]
    omega
  · by_cases h2 : i = v ∧ j = u
    · have hiv : i = v := h2.1
      have hju : j = u := h2.2
      have hiu : i ≠ u := fun h => huv (h.symm.trans hiv)
      have hjv : j ≠ v := fun h => huv (hju.symm.trans h)
      rw [ite_eq_right' hiu, ite_eq_left' hiv, ite_eq_left' hju, ite_eq_right' hjv,
          ite_eq_right' h1, ite_eq_left' h2]
      omega
    · rw [ite_eq_right' h1, ite_eq_right' h2]
      simp only [Int.mul_zero, Int.add_zero]

theorem extract_three_elemE_from_cubic {m : Nat} {Gen : Mat m → Prop}
    (M : Mat m) (hM : DyadicLieSpan Gen M)
    (u v : Fin m) (huv : u ≠ v) (hH : DyadicLieSpan Gen (elemDiag u v)) :
    DyadicLieSpan Gen (matSmul (3 * M u v) (elemE u v)) := by
  have hc1 := DyadicLieSpan.comm hH hM
  have hc2 := DyadicLieSpan.comm hH hc1
  have hc3 := DyadicLieSpan.comm hH hc2
  have hcub := DyadicLieSpan.add hc3 (DyadicLieSpan.smul (-1) hc1)
  have hsub_eq :
      matAdd (matComm (elemDiag u v) (matComm (elemDiag u v) (matComm (elemDiag u v) M)))
             (matSmul (-1) (matComm (elemDiag u v) M)) =
      matSub (matComm (elemDiag u v) (matComm (elemDiag u v) (matComm (elemDiag u v) M)))
             (matComm (elemDiag u v) M) := by
    funext i j; dsimp only [matAdd, matSmul, matSub]; omega
  rw [hsub_eq, cubic_filter_elemDiag M u v huv] at hcub
  have hc4 := DyadicLieSpan.comm hH hcub
  rw [matComm_elemDiag_cubic_out u v huv] at hc4
  have hsum := DyadicLieSpan.add (DyadicLieSpan.smul 2 hcub) hc4
  have h24 :
      matAdd (matSmul 2 (matAdd (matSmul (6 * M u v) (elemE u v)) (matSmul (-6 * M v u) (elemE v u))))
             (matAdd (matSmul (2 * (6 * M u v)) (elemE u v)) (matSmul (-2 * (-6 * M v u)) (elemE v u))) =
      matSmul 2 (matSmul 2 (matSmul 2 (matSmul (3 * M u v) (elemE u v)))) := by
    funext i j; dsimp only [matAdd, matSmul, elemE]
    by_cases h1 : i = u ∧ j = v
    · rw [ite_eq_left' h1]
      by_cases h2 : i = v ∧ j = u
      · rw [ite_eq_left' h2]; omega
      · rw [ite_eq_right' h2]; omega
    · rw [ite_eq_right' h1]
      by_cases h2 : i = v ∧ j = u
      · rw [ite_eq_left' h2]; omega
      · rw [ite_eq_right' h2]; omega
  rw [h24] at hsum
  exact DyadicLieSpan.div2 (DyadicLieSpan.div2 (DyadicLieSpan.div2 hsum))

theorem extract_three_elemSym_from_cubic {m : Nat} {Gen : Mat m → Prop}
    (M : Mat m) (hM : DyadicLieSpan Gen M)
    (u v : Fin m) (huv : u ≠ v) (hH : DyadicLieSpan Gen (elemDiag u v))
    (hMuv : M u v = 1) (hMvu : M v u = 1) :
    DyadicLieSpan Gen (matSmul 3 (elemSym u v)) := by
  have hH' : DyadicLieSpan Gen (elemDiag v u) := by
    have hflip : matSmul (-1) (elemDiag u v) = elemDiag v u := by
      funext i j; dsimp only [matSmul, elemDiag, matSub]; omega
    rw [← hflip]; exact DyadicLieSpan.smul (-1) hH
  have h1 := extract_three_elemE_from_cubic M hM u v huv hH
  have h2 := extract_three_elemE_from_cubic M hM v u huv.symm hH'
  rw [hMuv, Int.mul_one] at h1
  rw [hMvu, Int.mul_one] at h2
  have hsum := DyadicLieSpan.add h1 h2
  have heq : matAdd (matSmul 3 (elemE u v)) (matSmul 3 (elemE v u)) = matSmul 3 (elemSym u v) := by
    funext i j; dsimp only [matAdd, matSmul, elemSym]; omega
  rw [heq] at hsum
  exact hsum

-- === [RANKJUMP-BLOCK 20B END] ===
-- === [RANKJUMP-BLOCK 21 START: Дихотомия индексов W_{n+1} и комбинатор склейки связности] ===

theorem workIdx_succ_cases (n : Nat) (hn : 2 ≤ n) (p : WorkIdx (n + 1)) :
    (∃ u : WorkIdx n, p = embedLower u) ∨
    (∃ u : WorkIdx n, p = embedUpper u) ∨
    p = eqLowIdx n (by omega) ∨
    p = eqHighIdx n (by omega) := by
  have hp_lt : p.val < workDim (n + 1) := p.isLt
  dsimp only [workDim] at hp_lt
  have h2n : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
  have hp4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  by_cases h1 : p.val < 2 ^ n - 2
  · exact Or.inl ⟨⟨p.val, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : p.val = 2 ^ n - 2
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
    · by_cases h3 : p.val = 2 ^ n - 1
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h3)))
      · have hsub : p.val - 2 ^ n < workDim n := by dsimp only [workDim]; omega
        let u : WorkIdx n := ⟨p.val - 2 ^ n, hsub⟩
        exact Or.inr (Or.inl ⟨u, Fin.ext (by dsimp only [embedUpper, u]; omega)⟩)

theorem dyadic_reach_glue_succ (n : Nat) (hn : 2 ≤ n)
    {Gen : Mat (workDim (n + 1)) → Prop} (hne : ∃ G, Gen G)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach Gen (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach Gen (embedUpper u) (embedUpper v))
    {z₀ : WorkIdx n}
    (heq_low : DyadicSkewReach Gen (eqLowIdx n (by omega)) (embedLower z₀))
    (heq_high : DyadicSkewReach Gen (eqHighIdx n (by omega)) (embedUpper z₀))
    (hbridge : DyadicSkewReach Gen (embedLower z₀) (embedUpper z₀)) :
    ∀ p q : WorkIdx (n + 1), DyadicSkewReach Gen p q := by
  have hbase : ∀ p : WorkIdx (n + 1), DyadicSkewReach Gen p (embedLower z₀) := by
    intro p
    rcases workIdx_succ_cases n hn p with ⟨u, rfl⟩ | ⟨u, rfl⟩ | hlo | hhi
    · exact hlow u z₀
    · exact dyadic_reach_trans hne (hup u z₀) (dyadic_reach_symm hbridge)
    · rw [hlo]; exact heq_low
    · rw [hhi]; exact dyadic_reach_trans hne heq_high (dyadic_reach_symm hbridge)
  exact fun p q => dyadic_reach_trans hne (hbase p) (dyadic_reach_symm (hbase q))

-- === [RANKJUMP-BLOCK 21 END] ===

-- === [RANKJUMP-BLOCK 22A START: Экстракция тора Картана из изолированного дефекта] ===

private theorem matComm_elemSkew_zero_of_cross_zero {m : Nat} (Δ : Mat m) (u₀ v₀ : Fin m)
    (hrow_u : ∀ k : Fin m, Δ u₀ k = 0) (hcol_u : ∀ k : Fin m, Δ k u₀ = 0)
    (hrow_v : ∀ k : Fin m, Δ v₀ k = 0) (hcol_v : ∀ k : Fin m, Δ k v₀ = 0) :
    matComm Δ (elemSkew u₀ v₀) = fun _ _ => (0 : Int) := by
  funext i j; dsimp only [matComm, matSub, elemSkew]
  rw [matMul_sub_right Δ (elemE u₀ v₀) (elemE v₀ u₀),
      matMul_sub_left (elemE u₀ v₀) (elemE v₀ u₀) Δ]
  dsimp only [matSub]
  rw [matMul_elemE_right Δ u₀ v₀, matMul_elemE_right Δ v₀ u₀,
      matMul_elemE_left u₀ v₀ Δ, matMul_elemE_left v₀ u₀ Δ]
  have t1 : (if j = v₀ then Δ i u₀ else 0) = 0 := by
    by_cases h : j = v₀
    · rw [ite_eq_left' h]; exact hcol_u i
    · rw [ite_eq_right' h]
  have t2 : (if j = u₀ then Δ i v₀ else 0) = 0 := by
    by_cases h : j = u₀
    · rw [ite_eq_left' h]; exact hcol_v i
    · rw [ite_eq_right' h]
  have t3 : (if i = u₀ then Δ v₀ j else 0) = 0 := by
    by_cases h : i = u₀
    · rw [ite_eq_left' h]; exact hrow_v j
    · rw [ite_eq_right' h]
  have t4 : (if i = v₀ then Δ u₀ j else 0) = 0 := by
    by_cases h : i = v₀
    · rw [ite_eq_left' h]; exact hrow_u j
    · rw [ite_eq_right' h]
  rw [t1, t2, t3, t4]; decide

private theorem matMul_smul_left_22 {m : Nat} (c : Int) (A B : Mat m) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j; dsimp only [matMul, matSmul]
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (c * A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) * B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 =
      c * Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ * B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
    intro lim; induction lim with
    | zero => intro _; exact (Int.mul_zero c).symm
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), Int.mul_assoc, ← Int.mul_add]
  exact gen m (Nat.le_refl m)

private theorem matMul_smul_right_22 {m : Nat} (c : Int) (A B : Mat m) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j; dsimp only [matMul, matSmul]
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ * (c * B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j)) 0 =
      c * Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ * B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
    intro lim; induction lim with
    | zero => intro _; exact (Int.mul_zero c).symm
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), Int.mul_left_comm, ← Int.mul_add]
  exact gen m (Nat.le_refl m)

private theorem matComm_smul_left_22 {m : Nat} (c : Int) (A B : Mat m) :
    matComm (matSmul c A) B = matSmul c (matComm A B) := by
  dsimp only [matComm]; rw [matMul_smul_left_22, matMul_smul_right_22]
  funext i j; dsimp only [matSub, matSmul]; rw [Int.mul_sub]

theorem isolated_defect_comm_eq_diag {m : Nat} (M : Mat m)
    (u₀ v₀ : Fin m) (hne₀ : u₀ ≠ v₀) (α : Int)
    (hM_iso : ∀ a b : Fin m,
      (a = u₀ ∨ a = v₀ ∨ b = u₀ ∨ b = v₀) →
      M a b = matSmul α (elemSym u₀ v₀) a b) :
    matComm M (elemSkew u₀ v₀) = matSmul (-2 * α) (elemDiag u₀ v₀) := by
  let Δ : Mat m := matSub M (matSmul α (elemSym u₀ v₀))
  have hΔ_zero : matComm Δ (elemSkew u₀ v₀) = fun _ _ => (0 : Int) := by
    refine matComm_elemSkew_zero_of_cross_zero Δ u₀ v₀
      (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_)
    · dsimp only [Δ, matSub]; rw [hM_iso u₀ k (Or.inl rfl), Int.sub_self]
    · dsimp only [Δ, matSub]; rw [hM_iso k u₀ (Or.inr (Or.inr (Or.inl rfl))), Int.sub_self]
    · dsimp only [Δ, matSub]; rw [hM_iso v₀ k (Or.inr (Or.inl rfl)), Int.sub_self]
    · dsimp only [Δ, matSub]; rw [hM_iso k v₀ (Or.inr (Or.inr (Or.inr rfl))), Int.sub_self]
  have hM_decomp : M = matAdd (matSmul α (elemSym u₀ v₀)) Δ := by
    funext i j; dsimp only [Δ, matAdd, matSub]; omega
  rw [hM_decomp]
  have hlin : matComm (matAdd (matSmul α (elemSym u₀ v₀)) Δ) (elemSkew u₀ v₀) =
      matAdd (matComm (matSmul α (elemSym u₀ v₀)) (elemSkew u₀ v₀)) (matComm Δ (elemSkew u₀ v₀)) := by
    dsimp only [matComm]; rw [matMul_add_left, matMul_add_right]
    funext i j; dsimp only [matAdd, matSub]; omega
  rw [hlin, hΔ_zero, matComm_smul_left_22, comm_elemSym_elemSkew_diag u₀ v₀ hne₀]
  funext i j; dsimp only [matAdd, matSmul]; rw [← Int.mul_assoc, Int.mul_comm α (-2), Int.add_zero]

-- === [RANKJUMP-BLOCK 22A END] ===

-- === [RANKJUMP-BLOCK 22B START: Финальный критерий Шевалле, унитарный каскад и шаг n ≥ 4] ===

/-- Порождение косоэрмитова базиса Шевалле специальной унитарной алгебры Ли
    `su(m, ℤ[1/2, i]) = u(m, ℤ[1/2, i]) ∩ sl(m, ℤ[1/2, i])` в разложении Картана
    `su(m, ℤ[1/2, i]) ≅ so(m, ℤ[1/2]) ⊕ i · sym_0(m, ℤ[1/2])`. -/
def HasFullUnitaryCascade {m : Nat} (Gen : Mat m → Prop) : Prop :=
  (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemSkew u v)) ∧
  (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemSym u v)) ∧
  (∀ u v : Fin m, u ≠ v → DyadicLieSpan Gen (elemDiag u v)) ∧
  (∀ X : Mat m, DyadicLieSpan Gen X → matTrace X = 0)

/-- Объединённый индуктивный инвариант каскада `so(m) -> sl(m, ℤ[1/2]) -> su(m, ℤ[1/2, i])`. -/
def HasFullRankJumpCascade {m : Nat} (Gen : Mat m → Prop) : Prop :=
  HasFullChevalleySpan Gen ∧ HasFullUnitaryCascade Gen

theorem unitary_cascade_of_chevalley {m : Nat} {Gen : Mat m → Prop}
    (hchev : HasFullChevalleySpan Gen) : HasFullUnitaryCascade Gen := by
  rcases hchev with ⟨hE, hH, htr⟩
  refine ⟨fun u v huv => ?_, fun u v huv => ?_, hH, htr⟩
  · have hsum := DyadicLieSpan.add (hE u v huv) (DyadicLieSpan.smul (-1) (hE v u huv.symm))
    have heq : matAdd (elemE u v) (matSmul (-1) (elemE v u)) = elemSkew u v := by
      funext i j; dsimp only [matAdd, matSmul, elemSkew, matSub]; omega
    rw [heq] at hsum; exact hsum
  · exact DyadicLieSpan.add (hE u v huv) (hE v u huv.symm)

/-- Из полного базиса Шевалле автоматически следует глобальная связность вращений `so(m, ℤ[1/2])`. -/
theorem chevalley_implies_skew_reach {m : Nat} {Gen : Mat m → Prop}
    (hne : ∃ G, Gen G) (hchev : HasFullChevalleySpan Gen) :
    ∀ u v : Fin m, DyadicSkewReach Gen u v := by
  intro u v
  by_cases huv : u = v
  · rw [huv]; exact dyadic_reach_refl hne v
  · exact (unitary_cascade_of_chevalley hchev).1 u v huv

private theorem matComm_elemDiag_elemSkew {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemDiag u v) (elemSkew u v) = matSmul 2 (elemSym u v) := by
  dsimp only [matComm, elemDiag, elemSkew]
  rw [matMul_sub_left (elemE u u) (elemE v v) (matSub (elemE u v) (elemE v u)),
      matMul_sub_right (elemE u u) (elemE u v) (elemE v u),
      matMul_sub_right (elemE v v) (elemE u v) (elemE v u),
      matMul_sub_left (elemE u v) (elemE v u) (matSub (elemE u u) (elemE v v)),
      matMul_sub_right (elemE u v) (elemE u u) (elemE v v),
      matMul_sub_right (elemE v u) (elemE u u) (elemE v v),
      matMul_elemE_eq u u v, matMul_elemE_ne u u v u huv,
      matMul_elemE_ne v v u v huv.symm, matMul_elemE_eq v v u,
      matMul_elemE_ne u v u u huv.symm, matMul_elemE_eq u v v,
      matMul_elemE_eq v u u, matMul_elemE_ne v u v v huv]
  funext i j; dsimp only [matAdd, matSub, matSmul, elemSym]; omega

/-- Безусловный критерий Шевалле для изолированного дефекта `M` с единичным масштабом. -/
theorem chevalley_from_isolated_defect {m : Nat} {Gen : Mat m → Prop}
    (hconn : ∀ u v : Fin m, DyadicSkewReach Gen u v)
    (M : Mat m) (hM : DyadicLieSpan Gen M)
    (u₀ v₀ : Fin m) (hne₀ : u₀ ≠ v₀)
    (hM_iso : ∀ a b : Fin m,
      (a = u₀ ∨ a = v₀ ∨ b = u₀ ∨ b = v₀) →
      M a b = matSmul 1 (elemSym u₀ v₀) a b)
    (htrace : ∀ G : Mat m, Gen G → matTrace G = 0) :
    HasFullChevalleySpan Gen := by
  have hc := DyadicLieSpan.comm hM (hconn u₀ v₀)
  rw [isolated_defect_comm_eq_diag M u₀ v₀ hne₀ 1 hM_iso] at hc
  have hpos : matSmul (-1) (matSmul (-2 * 1) (elemDiag u₀ v₀)) = matSmul 2 (elemDiag u₀ v₀) := by
    funext i j; dsimp only [matSmul]; omega
  have hH₀ : DyadicLieSpan Gen (elemDiag u₀ v₀) := by
    have hc2 := DyadicLieSpan.smul (-1) hc
    rw [hpos] at hc2; exact DyadicLieSpan.div2 hc2
  have hsym2 := DyadicLieSpan.comm hH₀ (hconn u₀ v₀)
  rw [matComm_elemDiag_elemSkew u₀ v₀ hne₀] at hsym2
  have hsym₀ : DyadicLieSpan Gen (elemSym u₀ v₀) := DyadicLieSpan.div2 hsym2
  obtain ⟨hE, hH⟩ := cartan_full_expansion hconn u₀ v₀ hne₀ hsym₀
  exact ⟨hE, hH, fun X hX => trace_zero_of_dyadicLieSpan htrace hX⟩

/-- Комбинатор индуктивного шага `n → n + 1` (при `n ≥ 4`): полный каскад `sl` и `su` для коцепи `T_{2,1}`. -/
theorem cohomological_rank_jump_succ_cascade (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v))
    {z₀ : WorkIdx n}
    (heq_low : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (eqLowIdx n (by omega)) (embedLower z₀))
    (heq_high : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (eqHighIdx n (by omega)) (embedUpper z₀))
    (hbridge : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower z₀) (embedUpper z₀))
    (M : Mat (workDim (n + 1))) (hM : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) M)
    (u₀ v₀ : WorkIdx (n + 1)) (hne₀ : u₀ ≠ v₀)
    (hM_iso : ∀ a b : WorkIdx (n + 1),
      (a = u₀ ∨ a = v₀ ∨ b = u₀ ∨ b = v₀) →
      M a b = matSmul 1 (elemSym u₀ v₀) a b) :
    HasFullRankJumpCascade (CompressedGen (slTwistCochain (n + 1))) := by
  have hconn := dyadic_reach_glue_succ n (by omega : 2 ≤ n)
    (compressedGen_nonempty (by omega : 1 ≤ n + 1) (slTwistCochain (n + 1)))
    hlow hup heq_low heq_high hbridge
  have hchev := chevalley_from_isolated_defect hconn M hM u₀ v₀ hne₀ hM_iso
    (fun G hG => by cases hG with
      | left a => exact trace_compressedL_zero (slTwistCochain (n + 1)) a
      | right b => exact trace_compressedR_zero (slTwistCochain (n + 1)) b)
  exact ⟨hchev, unitary_cascade_of_chevalley hchev⟩

-- === [RANKJUMP-BLOCK 22B END] ===
-- === [RANKJUMP-BLOCK 23A START: Индексы дефекта и неассоциативный коммутатор D_n] ===

private theorem sixteen_le_two_pow {n : Nat} (hn : 4 ≤ n) : 16 ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn

def defectU0 (n : Nat) (hn : 4 ≤ n) : WorkIdx n :=
  ⟨2, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩

def defectV0 (n : Nat) (hn : 4 ≤ n) : WorkIdx n :=
  ⟨3, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩

theorem defectU0_ne_defectV0 (n : Nat) (hn : 4 ≤ n) : defectU0 n hn ≠ defectV0 n hn := by
  intro h; have hv := congrArg Fin.val h; dsimp only [defectU0, defectV0] at hv; omega

def defectMat (n : Nat) (hn : 4 ≤ n) : Mat (workDim n) :=
  matComm (compressedR (slTwistCochain n) ⟨2, by omega⟩)
    (matComm (compressedL (slTwistCochain n) ⟨0, by omega⟩)
             (compressedR (slTwistCochain n) ⟨1, by omega⟩))

theorem defectMat_in_span (n : Nat) (hn : 4 ≤ n) :
    DyadicLieSpan (CompressedGen (slTwistCochain n)) (defectMat n hn) := by
  have _ := hn
  dsimp only [defectMat]
  exact DyadicLieSpan.comm
    (DyadicLieSpan.of_gen (CompressedGen.right ⟨2, by omega⟩))
    (DyadicLieSpan.comm
      (DyadicLieSpan.of_gen (CompressedGen.left ⟨0, by omega⟩))
      (DyadicLieSpan.of_gen (CompressedGen.right ⟨1, by omega⟩)))

-- === [RANKJUMP-BLOCK 23A END] ===
-- === [RANKJUMP-BLOCK 23B START: Локализация T_{2,1} на младшие 3 бита] ===

private theorem one_shiftLeft_lt_two_pow_three {a : Nat} (ha : a < 3) : 1 <<< a < 2 ^ 3 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) ha

private theorem xor_lt_eight_of_lt_three {a x : Nat} (ha : a < 3) (hx : x < 8) :
    ((1 <<< a) ^^^ x) < 8 := by
  have _ := hx
  have hlt : ((1 <<< a) ^^^ x) < 2 ^ 3 :=
    Nat.xor_lt_two_pow (one_shiftLeft_lt_two_pow_three ha) (by omega : x < 2 ^ 3)
  omega

private theorem lt_eight_of_xor_lt_eight {a x : Nat} (ha : a < 3) (hxor : ((1 <<< a) ^^^ x) < 8) :
    x < 8 := by
  have _ := hxor
  have h1 : (1 <<< a) ^^^ ((1 <<< a) ^^^ x) = x := by
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hlt : (1 <<< a) ^^^ ((1 <<< a) ^^^ x) < 2 ^ 3 :=
    Nat.xor_lt_two_pow (one_shiftLeft_lt_two_pow_three ha) (by omega : ((1 <<< a) ^^^ x) < 2 ^ 3)
  rw [h1] at hlt
  omega

private theorem testBit_one_succ (m : Nat) : (1 : Nat).testBit (m + 1) = false := by
  have h1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  have hpow : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1
  rw [Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) hpow)]
  rfl

private theorem and_seven_shr_and_one (z s : Nat) (hs : s < 3) :
    ((z &&& 7) >>> s) &&& 1 = (z >>> s) &&& 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and]
  cases k with
  | zero =>
    rw [Nat.add_zero]
    have h7 : (7 : Nat).testBit s = true := by
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> decide
    rw [h7, Bool.and_true]
  | succ m => rw [testBit_one_succ m, Bool.and_false, Bool.and_false]

private theorem slTwistCochain_mod8 {n : Nat} (x y : CubeIdx n) :
    slTwistCochain n x y =
      let x3 := x.val &&& 7
      let y3 := y.val &&& 7
      let b0 := (x3 &&& 1) &&& (y3 &&& 1)
      let b1 := (x3 &&& 1) &&& ((y3 >>> 1) &&& 1) &&& ((y3 >>> 2) &&& 1)
      if (b0 ^^^ b1) = 1 then -1 else 1 := by
  dsimp only [slTwistCochain]
  have hx0 : (x.val &&& 7) &&& 1 = x.val &&& 1 := and_seven_shr_and_one x.val 0 (by omega)
  have hy0 : (y.val &&& 7) &&& 1 = y.val &&& 1 := and_seven_shr_and_one y.val 0 (by omega)
  rw [hx0, hy0, and_seven_shr_and_one y.val 1 (by omega), and_seven_shr_and_one y.val 2 (by omega)]

-- === [RANKJUMP-BLOCK 23C START: Обрезка Fin.foldl до 7 элементов и изоляция блока {0..6}] ===

private theorem foldl_trunc_seven {m : Nat} (hm : 7 ≤ m) (f : Fin m → Int)
    (hz : ∀ k : Fin m, 7 ≤ k.val → f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ := by
  have _ := hm
  let spec : Nat → Int
    | 0 => 0
    | 1 => f ⟨0, by omega⟩
    | 2 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩
    | 3 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩
    | 4 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩
    | 5 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩
    | 6 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩
    | _ + 7 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 = spec lim := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      cases d with
      | zero => exact Int.zero_add _
      | succ d1 =>
        cases d1 with
        | zero => rfl
        | succ d2 =>
          cases d2 with
          | zero => rfl
          | succ d3 =>
            cases d3 with
            | zero => rfl
            | succ d4 =>
              cases d4 with
              | zero => rfl
              | succ d5 =>
                cases d5 with
                | zero => rfl
                | succ d6 =>
                  cases d6 with
                  | zero => rfl
                  | succ d7 =>
                    have hge7 : 7 ≤ (⟨d7 + 7, hl⟩ : Fin m).val := Nat.le_add_left 7 d7
                    rw [hz ⟨d7 + 7, hl⟩ hge7, Int.add_zero]
  have hm7 : m = (m - 7) + 7 := by omega
  have hspec : spec m =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ :=
    congrArg spec hm7
  exact (gen m (Nat.le_refl m)).trans hspec

private theorem compressedL_block7_row_zero {n : Nat} (a : Fin n) (ha : a.val < 3)
    (i k : WorkIdx n) (hi : i.val < 7) (hk : 7 ≤ k.val) :
    compressedL (slTwistCochain n) a i k = 0 := by
  dsimp only [compressedL]; apply ite_eq_right; intro hxor
  have hi7 : i.val < 7 := hi
  have hk7 : 7 ≤ k.val := hk
  have hlt8 : (1 <<< a.val) ^^^ (k.val + 1) < 8 := by rw [hxor]; omega
  have hk8 : k.val + 1 < 8 := lt_eight_of_xor_lt_eight ha hlt8
  omega

private theorem compressedR_block7_row_zero {n : Nat} (b : Fin n) (hb : b.val < 3)
    (i k : WorkIdx n) (hi : i.val < 7) (hk : 7 ≤ k.val) :
    compressedR (slTwistCochain n) b i k = 0 := by
  dsimp only [compressedR]; apply ite_eq_right; intro hxor
  rw [Nat.xor_comm] at hxor
  have hi7 : i.val < 7 := hi
  have hk7 : 7 ≤ k.val := hk
  have hlt8 : (1 <<< b.val) ^^^ (k.val + 1) < 8 := by rw [hxor]; omega
  have hk8 : k.val + 1 < 8 := lt_eight_of_xor_lt_eight hb hlt8
  omega

-- === [RANKJUMP-BLOCK 23D START: Зануление столбцов вне {0..6}, блочная замкнутость и 7x7 проекция] ===

private theorem compressedL_block7_col_zero {n : Nat} (a : Fin n) (ha : a.val < 3)
    (k j : WorkIdx n) (hk : 7 ≤ k.val) (hj : j.val < 7) :
    compressedL (slTwistCochain n) a k j = 0 := by
  dsimp only [compressedL]; apply ite_eq_right; intro hxor
  have hk7 : 7 ≤ k.val := hk
  have hj7 : j.val < 7 := hj
  have hlt8 : (1 <<< a.val) ^^^ (j.val + 1) < 8 :=
    xor_lt_eight_of_lt_three ha (by omega : j.val + 1 < 8)
  rw [hxor] at hlt8
  omega

private theorem compressedR_block7_col_zero {n : Nat} (b : Fin n) (hb : b.val < 3)
    (k j : WorkIdx n) (hk : 7 ≤ k.val) (hj : j.val < 7) :
    compressedR (slTwistCochain n) b k j = 0 := by
  dsimp only [compressedR]; apply ite_eq_right; intro hxor
  rw [Nat.xor_comm] at hxor
  have hk7 : 7 ≤ k.val := hk
  have hj7 : j.val < 7 := hj
  have hlt8 : (1 <<< b.val) ^^^ (j.val + 1) < 8 :=
    xor_lt_eight_of_lt_three hb (by omega : j.val + 1 < 8)
  rw [hxor] at hlt8
  omega

private theorem matMul_block7_row_zero {m : Nat} (A B : Mat m)
    (hAz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → A i k = 0)
    (hBz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → B i k = 0)
    (i k : Fin m) (hi : i.val < 7) (hk : 7 ≤ k.val) :
    matMul A B i k = 0 := by
  dsimp only [matMul]; apply foldl_zero_int; intro r
  by_cases hr : r.val < 7
  · rw [hBz r k hr hk, Int.mul_zero]
  · rw [hAz i r hi (by omega), Int.zero_mul]

private theorem matMul_block7_col_zero {m : Nat} (A B : Mat m)
    (hAz : ∀ k j : Fin m, 7 ≤ k.val → j.val < 7 → A k j = 0)
    (hBz : ∀ k j : Fin m, 7 ≤ k.val → j.val < 7 → B k j = 0)
    (k j : Fin m) (hk : 7 ≤ k.val) (hj : j.val < 7) :
    matMul A B k j = 0 := by
  dsimp only [matMul]; apply foldl_zero_int; intro r
  by_cases hr : r.val < 7
  · rw [hAz k r hk hr, Int.zero_mul]
  · rw [hBz r j (by omega) hj, Int.mul_zero]

private theorem matComm_block7_row_zero {m : Nat} (A B : Mat m)
    (hAz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → A i k = 0)
    (hBz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → B i k = 0)
    (i k : Fin m) (hi : i.val < 7) (hk : 7 ≤ k.val) :
    matComm A B i k = 0 := by
  dsimp only [matComm, matSub]
  rw [matMul_block7_row_zero A B hAz hBz i k hi hk,
      matMul_block7_row_zero B A hBz hAz i k hi hk, Int.sub_self]

private theorem matComm_block7_col_zero {m : Nat} (A B : Mat m)
    (hAz : ∀ k j : Fin m, 7 ≤ k.val → j.val < 7 → A k j = 0)
    (hBz : ∀ k j : Fin m, 7 ≤ k.val → j.val < 7 → B k j = 0)
    (k j : Fin m) (hk : 7 ≤ k.val) (hj : j.val < 7) :
    matComm A B k j = 0 := by
  dsimp only [matComm, matSub]
  rw [matMul_block7_col_zero A B hAz hBz k j hk hj,
      matMul_block7_col_zero B A hBz hAz k j hk hj, Int.sub_self]

-- === [RANKJUMP-BLOCK 23E START: Ограничение умножения и коммутатора на 7x7 блок {0..6}] ===

private theorem matMul_block7_restrict {m : Nat} (hm : 7 ≤ m) (A B : Mat m) (A7 B7 : Mat 7)
    (hAz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → A i k = 0)
    (hA7 : ∀ i j : Fin 7, A ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = A7 i j)
    (hB7 : ∀ i j : Fin 7, B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = B7 i j)
    (i j : Fin 7) :
    matMul A B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = matMul A7 B7 i j := by
  dsimp only [matMul]
  rw [foldl_trunc_seven hm _ (fun k hk => by rw [hAz _ k i.isLt hk, Int.zero_mul])]
  rw [foldl_trunc_seven (Nat.le_refl 7) _ (fun k hk => absurd k.isLt (by omega))]
  rw [hA7 i ⟨0, by decide⟩, hB7 ⟨0, by decide⟩ j, hA7 i ⟨1, by decide⟩, hB7 ⟨1, by decide⟩ j,
      hA7 i ⟨2, by decide⟩, hB7 ⟨2, by decide⟩ j, hA7 i ⟨3, by decide⟩, hB7 ⟨3, by decide⟩ j,
      hA7 i ⟨4, by decide⟩, hB7 ⟨4, by decide⟩ j, hA7 i ⟨5, by decide⟩, hB7 ⟨5, by decide⟩ j,
      hA7 i ⟨6, by decide⟩, hB7 ⟨6, by decide⟩ j]

private theorem matComm_block7_restrict {m : Nat} (hm : 7 ≤ m) (A B : Mat m) (A7 B7 : Mat 7)
    (hAz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → A i k = 0)
    (hBz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → B i k = 0)
    (hA7 : ∀ i j : Fin 7, A ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = A7 i j)
    (hB7 : ∀ i j : Fin 7, B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = B7 i j)
    (i j : Fin 7) :
    matComm A B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = matComm A7 B7 i j := by
  dsimp only [matComm, matSub]
  rw [matMul_block7_restrict hm A B A7 B7 hAz hA7 hB7 i j,
      matMul_block7_restrict hm B A B7 A7 hBz hB7 hA7 i j]

private theorem compressedL_block7_val {n : Nat} (hn : 4 ≤ n) (a : Fin n) (i j : Fin 7) :
    let hm : 7 ≤ workDim n := by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega
    compressedL (slTwistCochain n) a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ =
      if ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1 then
        let x3 := (1 <<< a.val) &&& 7
        let y3 := (j.val + 1) &&& 7
        let b0 := (x3 &&& 1) &&& (y3 &&& 1)
        let b1 := (x3 &&& 1) &&& ((y3 >>> 1) &&& 1) &&& ((y3 >>> 2) &&& 1)
        if (b0 ^^^ b1) = 1 then -1 else 1
      else 0 := by
  intro hm; dsimp only [compressedL]
  by_cases hcond : ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1
  · rw [ite_eq_left hcond, ite_eq_left hcond, slTwistCochain_mod8]; rfl
  · rw [ite_eq_right hcond, ite_eq_right hcond]

private theorem compressedR_block7_val {n : Nat} (hn : 4 ≤ n) (b : Fin n) (i j : Fin 7) :
    let hm : 7 ≤ workDim n := by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega
    compressedR (slTwistCochain n) b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ =
      if ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1 then
        let x3 := (j.val + 1) &&& 7
        let y3 := (1 <<< b.val) &&& 7
        let b0 := (x3 &&& 1) &&& (y3 &&& 1)
        let b1 := (x3 &&& 1) &&& ((y3 >>> 1) &&& 1) &&& ((y3 >>> 2) &&& 1)
        if (b0 ^^^ b1) = 1 then -1 else 1
      else 0 := by
  intro hm; dsimp only [compressedR]
  by_cases hcond : ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1
  · rw [ite_eq_left hcond, ite_eq_left hcond, slTwistCochain_mod8]; rfl
  · rw [ite_eq_right hcond, ite_eq_right hcond]


-- === [RANKJUMP-BLOCK 23F START: Изоляция дефекта D_n (масштаб +1) и критерий Шевалле для n ≥ 4] ===

private def l0Model7 : Mat 7 := fun i j =>
  if ((1 <<< 0) ^^^ (j.val + 1)) = i.val + 1 then
    let x3 := (1 <<< 0) &&& 7; let y3 := (j.val + 1) &&& 7
    if (((x3 &&& 1) &&& (y3 &&& 1)) ^^^ ((x3 &&& 1) &&& ((y3 >>> 1) &&& 1) &&& ((y3 >>> 2) &&& 1))) = 1 then -1 else 1
  else 0

private def r1Model7 : Mat 7 := fun i j =>
  if ((j.val + 1) ^^^ (1 <<< 1)) = i.val + 1 then
    let x3 := (j.val + 1) &&& 7; let y3 := (1 <<< 1) &&& 7
    if (((x3 &&& 1) &&& (y3 &&& 1)) ^^^ ((x3 &&& 1) &&& ((y3 >>> 1) &&& 1) &&& ((y3 >>> 2) &&& 1))) = 1 then -1 else 1
  else 0

private def r2Model7 : Mat 7 := fun i j =>
  if ((j.val + 1) ^^^ (1 <<< 2)) = i.val + 1 then
    let x3 := (j.val + 1) &&& 7; let y3 := (1 <<< 2) &&& 7
    if (((x3 &&& 1) &&& (y3 &&& 1)) ^^^ ((x3 &&& 1) &&& ((y3 >>> 1) &&& 1) &&& ((y3 >>> 2) &&& 1))) = 1 then -1 else 1
  else 0

private def dModel7 : Mat 7 := matComm r2Model7 (matComm l0Model7 r1Model7)

private theorem dModel7_cross_spec (i j : Fin 7)
    (h : i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ ∨ j = ⟨2, by decide⟩ ∨ j = ⟨3, by decide⟩) :
    dModel7 i j = matSmul 1 (elemSym ⟨2, by decide⟩ ⟨3, by decide⟩) i j := by
  have hall : ∀ (a b : Fin 7),
      (a = ⟨2, by decide⟩ ∨ a = ⟨3, by decide⟩ ∨ b = ⟨2, by decide⟩ ∨ b = ⟨3, by decide⟩) →
      dModel7 a b = matSmul 1 (elemSym ⟨2, by decide⟩ ⟨3, by decide⟩) a b := by decide
  exact hall i j h

theorem defectMat_isolated (n : Nat) (hn : 4 ≤ n) :
    ∀ a b : WorkIdx n,
      (a = defectU0 n hn ∨ a = defectV0 n hn ∨ b = defectU0 n hn ∨ b = defectV0 n hn) →
      defectMat n hn a b = matSmul 1 (elemSym (defectU0 n hn) (defectV0 n hn)) a b := by
  have hm : 7 ≤ workDim n := by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega
  let L0 := compressedL (slTwistCochain n) ⟨0, by omega⟩
  let R1 := compressedR (slTwistCochain n) ⟨1, by omega⟩
  let R2 := compressedR (slTwistCochain n) ⟨2, by omega⟩
  have hL0_r := compressedL_block7_row_zero ⟨0, by omega⟩ (by decide)
  have hR1_r := compressedR_block7_row_zero ⟨1, by omega⟩ (by decide)
  have hR2_r := compressedR_block7_row_zero ⟨2, by omega⟩ (by decide)
  have hL0_c := compressedL_block7_col_zero ⟨0, by omega⟩ (by decide)
  have hR1_c := compressedR_block7_col_zero ⟨1, by omega⟩ (by decide)
  have hR2_c := compressedR_block7_col_zero ⟨2, by omega⟩ (by decide)
  have hD_r := matComm_block7_row_zero R2 (matComm L0 R1) hR2_r (matComm_block7_row_zero L0 R1 hL0_r hR1_r)
  have hD_c := matComm_block7_col_zero R2 (matComm L0 R1) hR2_c (matComm_block7_col_zero L0 R1 hL0_c hR1_c)
  have hD_7 : ∀ (i j : Fin 7),
      defectMat n hn ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = dModel7 i j :=
    matComm_block7_restrict hm R2 (matComm L0 R1) r2Model7 (matComm l0Model7 r1Model7)
      hR2_r (matComm_block7_row_zero L0 R1 hL0_r hR1_r)
      (compressedR_block7_val hn ⟨2, by omega⟩)
      (matComm_block7_restrict hm L0 R1 l0Model7 r1Model7 hL0_r hR1_r
        (compressedL_block7_val hn ⟨0, by omega⟩) (compressedR_block7_val hn ⟨1, by omega⟩))
  intro a b hcross
  by_cases ha7 : a.val < 7
  · by_cases hb7 : b.val < 7
    · let af : Fin 7 := ⟨a.val, ha7⟩
      let bf : Fin 7 := ⟨b.val, hb7⟩
      have ha_eq : a = ⟨af.val, Nat.lt_of_lt_of_le af.isLt hm⟩ := Fin.ext rfl
      have hb_eq : b = ⟨bf.val, Nat.lt_of_lt_of_le bf.isLt hm⟩ := Fin.ext rfl
      have hcross7 : af = ⟨2, by decide⟩ ∨ af = ⟨3, by decide⟩ ∨ bf = ⟨2, by decide⟩ ∨ bf = ⟨3, by decide⟩ := by
        rcases hcross with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      rw [ha_eq, hb_eq, hD_7 af bf, dModel7_cross_spec af bf hcross7]
      dsimp only [matSmul, elemSym, matAdd, elemE, defectU0, defectV0, af, bf]
      simp only [Fin.ext_iff]
    · have hb_ge : 7 ≤ b.val := by omega
      have hb_ne_u : b ≠ defectU0 n hn := by
        intro h; have hv := congrArg Fin.val h; dsimp only [defectU0] at hv; omega
      have hb_ne_v : b ≠ defectV0 n hn := by
        intro h; have hv := congrArg Fin.val h; dsimp only [defectV0] at hv; omega
      rw [hD_r a b ha7 hb_ge]; symm; dsimp only [matSmul, elemSym, matAdd, elemE]
      rw [ite_eq_right (fun h => hb_ne_v h.2), ite_eq_right (fun h => hb_ne_u h.2)]
      rfl
  · have ha_ge : 7 ≤ a.val := by omega
    have hb_lt : b.val < 7 := by
      rcases hcross with rfl | rfl | rfl | rfl
      · dsimp only [defectU0] at ha_ge; omega
      · dsimp only [defectV0] at ha_ge; omega
      · dsimp only [defectU0]; omega
      · dsimp only [defectV0]; omega
    have ha_ne_u : a ≠ defectU0 n hn := by
      intro h; have hv := congrArg Fin.val h; dsimp only [defectU0] at hv; omega
    have ha_ne_v : a ≠ defectV0 n hn := by
      intro h; have hv := congrArg Fin.val h; dsimp only [defectV0] at hv; omega
    rw [hD_c a b ha_ge hb_lt]; symm; dsimp only [matSmul, elemSym, matAdd, elemE]
    rw [ite_eq_right (fun h => ha_ne_u h.1), ite_eq_right (fun h => ha_ne_v h.1)]
    rfl

theorem chevalley_of_skew_reach_sl (n : Nat) (hn : 4 ≤ n)
    (hconn : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain n)) u v) :
    HasFullRankJumpCascade (CompressedGen (slTwistCochain n)) := by
  have hchev := chevalley_from_isolated_defect hconn
    (defectMat n hn) (defectMat_in_span n hn)
    (defectU0 n hn) (defectV0 n hn) (defectU0_ne_defectV0 n hn)
    (defectMat_isolated n hn)
    (fun G hG => by cases hG with
      | left a => exact trace_compressedL_zero (slTwistCochain n) a
      | right b => exact trace_compressedR_zero (slTwistCochain n) b)
  exact ⟨hchev, unitary_cascade_of_chevalley hchev⟩

-- === [RANKJUMP-BLOCK 23F END] ===


