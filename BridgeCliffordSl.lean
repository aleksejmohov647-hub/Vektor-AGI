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


-- === [BRIDGE-BLOCK 2 START: Безусловная бесследовость CliffordLieAlg ⊆ sl(2^n - 2)] ===

private theorem foldl_zero (m : Nat) (f : Fin m → Int) (hz : ∀ k : Fin m, f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 = 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), hz ⟨d, hl⟩, Int.zero_add]
  exact gen m (Nat.le_refl m)

private theorem foldl_add (m : Nat) (f g : Fin m → Int) :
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

private theorem foldl_sub (m : Nat) (f g : Fin m → Int) :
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

private theorem xor_two_pow_ne_self (a x : Nat) : 2 ^ a ^^^ x ≠ x := by
  intro h
  have h1 : (2 ^ a ^^^ x) ^^^ x = x ^^^ x := congrArg (· ^^^ x) h
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_self] at h1
  have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
  omega

private theorem xor_two_pow_ne_self_right (x b : Nat) : x ^^^ 2 ^ b ≠ x := by
  rw [Nat.xor_comm]
  exact xor_two_pow_ne_self b x

/-- Сжатый оператор левого умножения `L_a^(F)` имеет строго нулевой след. -/
theorem trace_compressedL_zero {n : Nat} (F : SignCochain n) (a : Fin n) :
    matTrace (compressedL F a) = 0 := by
  dsimp only [matTrace]
  apply foldl_zero; intro k
  dsimp only [compressedL, monomialShift]
  have hne : xorIdx (genIdx a) (embedWork k) ≠ embedWork k := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [xorIdx, genIdx, embedWork] at hv
    exact xor_two_pow_ne_self a.val (k.val + 1) hv
  rw [ite_eq_right hne]

/-- Сжатый оператор правого умножения `R_b^(F)` имеет строго нулевой след. -/
theorem trace_compressedR_zero {n : Nat} (F : SignCochain n) (b : Fin n) :
    matTrace (compressedR F b) = 0 := by
  dsimp only [matTrace]
  apply foldl_zero; intro k
  dsimp only [compressedR, monomialShift]
  have hne : xorIdx (embedWork k) (genIdx b) ≠ embedWork k := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [xorIdx, genIdx, embedWork] at hv
    exact xor_two_pow_ne_self_right (k.val + 1) b.val hv
  rw [ite_eq_right hne]

theorem matTrace_add {m : Nat} (A B : Mat m) :
    matTrace (matAdd A B) = matTrace A + matTrace B :=
  foldl_add m (fun k => A k k) (fun k => B k k)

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
      rw [ih (Nat.le_of_succ_le hl)]
      exact (Int.mul_add c _ _).symm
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
    | zero => intro _; exact foldl_zero m (fun _ => 0) (fun _ => rfl)
    | succ d ih =>
      intro hlJ; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      have hbody : (fun acc i => acc + Fin.foldl (d + 1) (fun acc₂ (j : Fin (d + 1)) =>
          acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0) =
        (fun acc i => acc + (Fin.foldl d (fun acc₂ (j : Fin d) =>
          acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hlJ)⟩) 0 +
          f i ⟨d, hlJ⟩)) := by
        funext acc i; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [hbody, foldl_add m _ _, ih (Nat.le_of_succ_le hlJ)]
  exact gen m (Nat.le_refl m)

theorem matTrace_comm_zero {m : Nat} (A B : Mat m) :
    matTrace (matComm A B) = 0 := by
  dsimp only [matComm, matTrace, matMul]
  rw [foldl_sub, foldl_comm_2d m (fun i k => A i k * B k i)]
  have hfn : (fun acc k => acc + Fin.foldl m (fun acc₁ i => acc₁ + A i k * B k i) 0) =
      (fun acc k => acc + Fin.foldl m (fun acc₁ i => acc₁ + B k i * A i k) 0) := by
    funext acc k
    have hinner : (fun acc₁ i => acc₁ + A i k * B k i) = (fun acc₁ i => acc₁ + B k i * A i k) := by
      funext acc₁ i; rw [Int.mul_comm]
    rw [hinner]
  rw [hfn, Int.sub_self]

/-- **Теорема 1 (Безусловная бесследовость `CliffordLieAlg n F`):**
    Любой оператор из алгебры Ли, порождённой сжатыми генераторами `{L_a^(F), R_b^(F)}`,
    имеет строго нулевой след (`CliffordLieAlg n F ⊆ sl(2^n - 2)`). -/
theorem trace_zero_of_cliffordLieAlg {n : Nat} {F : SignCochain n}
    {X : WorkMat n} (hX : CliffordLieAlg n F X) :
    matTrace X = 0 := by
  induction hX with
  | of_gen hg =>
    cases hg with
    | left a => exact trace_compressedL_zero F a
    | right b => exact trace_compressedR_zero F b
  | add _ _ ihA ihB => rw [matTrace_add, ihA, ihB, Int.add_zero]
  | smul c _ ihA => rw [matTrace_smul, ihA, Int.mul_zero]
  | comm _ _ => exact matTrace_comm_zero _ _

-- === [BRIDGE-BLOCK 2 END] ===

end CliffordOdd.BridgeCliffordSl
