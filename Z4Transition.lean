/-!
# Z4Transition (Part 1): Гиперкуб `𝔽₂ⁿ`, калибровки и 3-кограница
Автономный верифицированный модуль на чистом ядре Lean 4 (`Init`).
-/

namespace CliffordOdd.Z4Transition

abbrev CubeIdx (n : Nat) := Fin (2 ^ n)
def workDim (n : Nat) : Nat := 2 ^ n - 2
abbrev WorkIdx (n : Nat) := Fin (workDim n)

def xorIdx {n : Nat} (x y : CubeIdx n) : CubeIdx n :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

theorem xorIdx_assoc {n : Nat} (x y z : CubeIdx n) :
    xorIdx (xorIdx x y) z = xorIdx x (xorIdx y z) :=
  Fin.ext (Nat.xor_assoc x.val y.val z.val)

def inWorkMask {n : Nat} (x : CubeIdx n) : Bool :=
  decide (0 < x.val ∧ x.val + 1 < 2 ^ n)

def embedWork {n : Nat} (j : WorkIdx n) : CubeIdx n :=
  ⟨j.val + 1, by have hj : j.val < 2 ^ n - 2 := j.isLt; omega⟩

theorem inWorkMask_embedWork {n : Nat} (j : WorkIdx n) : inWorkMask (embedWork j) = true := by
  dsimp [inWorkMask, embedWork]; have hj : j.val < 2 ^ n - 2 := j.isLt
  simp only [decide_eq_true_eq]; omega

theorem embedWork_inj {n : Nat} {i j : WorkIdx n} (h : embedWork i = embedWork j) : i = j :=
  Fin.ext (by have hv := congrArg Fin.val h; dsimp [embedWork] at hv; omega)

def genIdx {n : Nat} (a : Fin n) : CubeIdx n :=
  ⟨2 ^ a.val, Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt⟩

def SignCochain (n : Nat) := CubeIdx n → CubeIdx n → Int
def SignGauge (n : Nat) := CubeIdx n → Int

def IsValidCochain {n : Nat} (F : SignCochain n) : Prop :=
  (∀ x y : CubeIdx n, F x y = 1 ∨ F x y = -1) ∧
  (∀ x : CubeIdx n, F ⟨0, Nat.two_pow_pos n⟩ x = 1 ∧ F x ⟨0, Nat.two_pow_pos n⟩ = 1)

def IsValidGauge {n : Nat} (s : SignGauge n) : Prop :=
  (∀ x : CubeIdx n, s x = 1 ∨ s x = -1) ∧ s ⟨0, Nat.two_pow_pos n⟩ = 1

def applyGauge {n : Nat} (s : SignGauge n) (F : SignCochain n) : SignCochain n :=
  fun x y => s x * s y * s (xorIdx x y) * F x y

def coboundary3 {n : Nat} (F : SignCochain n) (x y z : CubeIdx n) : Int :=
  F y z * F (xorIdx x y) z * F x (xorIdx y z) * F x y

theorem pm_mul {a b : Int} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem pm_sq_one {a : Int} (ha : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases ha with rfl | rfl <;> rfl

theorem coboundary3_pm_one {n : Nat} {F : SignCochain n} (hF : IsValidCochain F)
    (x y z : CubeIdx n) : coboundary3 F x y z = 1 ∨ coboundary3 F x y z = -1 :=
  pm_mul (pm_mul (pm_mul (hF.1 y z) (hF.1 (xorIdx x y) z)) (hF.1 x (xorIdx y z))) (hF.1 x y)

theorem coboundary3_applyGauge {n : Nat} {s : SignGauge n} (hs : IsValidGauge s)
    (F : SignCochain n) (x y z : CubeIdx n) :
    coboundary3 (applyGauge s F) x y z = coboundary3 F x y z := by
  unfold coboundary3 applyGauge
  rw [xorIdx_assoc x y z]
  calc
    (s y * s z * s (xorIdx y z) * F y z) *
    (s (xorIdx x y) * s z * s (xorIdx x (xorIdx y z)) * F (xorIdx x y) z) *
    (s x * s (xorIdx y z) * s (xorIdx x (xorIdx y z)) * F x (xorIdx y z)) *
    (s x * s y * s (xorIdx x y) * F x y)
      = (F y z * F (xorIdx x y) z * F x (xorIdx y z) * F x y) *
        ((s x * s x) * (s y * s y) * (s z * s z) *
         (s (xorIdx x y) * s (xorIdx x y)) *
         (s (xorIdx y z) * s (xorIdx y z)) *
         (s (xorIdx x (xorIdx y z)) * s (xorIdx x (xorIdx y z)))) := by ac_rfl
    _ = (F y z * F (xorIdx x y) z * F x (xorIdx y z) * F x y) * (1 * 1 * 1 * 1 * 1 * 1) := by
      rw [pm_sq_one (hs.1 x), pm_sq_one (hs.1 y), pm_sq_one (hs.1 z),
          pm_sq_one (hs.1 (xorIdx x y)), pm_sq_one (hs.1 (xorIdx y z)),
          pm_sq_one (hs.1 (xorIdx x (xorIdx y z)))]
    _ = F y z * F (xorIdx x y) z * F x (xorIdx y z) * F x y := by simp only [Int.mul_one]

/-!
### Часть 2 (Блок 2.1): Мономиальные операторы сдвига и редукция сумм
-/

def WorkMat (n : Nat) := WorkIdx n → WorkIdx n → Int

def monomialShift {n : Nat} (sh : WorkIdx n → CubeIdx n) (wt : WorkIdx n → Int) : WorkMat n :=
  fun i j => if sh j = embedWork i then wt j else 0

def compressedL {n : Nat} (F : SignCochain n) (a : Fin n) : WorkMat n :=
  monomialShift (fun j => xorIdx (genIdx a) (embedWork j)) (fun j => F (genIdx a) (embedWork j))

def compressedR {n : Nat} (F : SignCochain n) (b : Fin n) : WorkMat n :=
  monomialShift (fun j => xorIdx (embedWork j) (genIdx b)) (fun j => F (embedWork j) (genIdx b))

def matMul {n : Nat} (A B : WorkMat n) : WorkMat n :=
  fun i j => Fin.foldl (workDim n) (fun acc k => acc + A i k * B k j) 0

def matComm {n : Nat} (A B : WorkMat n) : WorkMat n :=
  fun i j => matMul A B i j - matMul B A i j

theorem mask_bounds {n : Nat} {x : CubeIdx n} (hm : inWorkMask x = true) :
    0 < x.val ∧ x.val - 1 < workDim n := by
  dsimp [inWorkMask, workDim] at hm ⊢
  simp only [decide_eq_true_eq] at hm
  omega

def maskToWorkIdx {n : Nat} {x : CubeIdx n} (hm : inWorkMask x = true) : WorkIdx n :=
  ⟨x.val - 1, (mask_bounds hm).2⟩

theorem embedWork_maskToWorkIdx {n : Nat} {x : CubeIdx n} (hm : inWorkMask x = true) :
    embedWork (maskToWorkIdx hm) = x := by
  have hb := (mask_bounds hm).1
  apply Fin.ext
  dsimp [embedWork, maskToWorkIdx]
  omega

private theorem foldl_all_zero (m : Nat) (f : Fin m → Int) (hz : ∀ k : Fin m, f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 = 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), hz ⟨d, hl⟩, Int.zero_add]
  exact gen m (Nat.le_refl m)

private theorem foldl_single_idx (m : Nat) (f : Fin m → Int) (idx : Nat)
    (hz : ∀ k : Fin m, k.val ≠ idx → f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = if h : idx < m then f ⟨idx, h⟩ else 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      if h : idx < lim then f ⟨idx, Nat.lt_of_lt_of_le h hl⟩ else 0 := by
    intro lim; induction lim with
    | zero => intro _; simp [Fin.foldl]
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      by_cases hlast : d = idx
      · subst hlast
        rw [dite_eq_right (Nat.lt_irrefl d), dite_eq_left (Nat.lt_succ_self d), Int.zero_add]
      · rw [hz ⟨d, hl⟩ hlast, Int.add_zero]
        by_cases hp : idx < d
        · rw [dite_eq_left hp, dite_eq_left (Nat.lt_succ_of_lt hp)]
        · rw [dite_eq_right hp, dite_eq_right (by omega : ¬ (idx < d + 1))]
  exact gen m (Nat.le_refl m)

theorem matMul_monomial_right {n : Nat} (A : WorkMat n)
    (sh : WorkIdx n → CubeIdx n) (wt : WorkIdx n → Int) (i j : WorkIdx n) :
    matMul A (monomialShift sh wt) i j =
      if h : inWorkMask (sh j) = true then A i (maskToWorkIdx h) * wt j else 0 := by
  dsimp [matMul, monomialShift]
  by_cases hm : inWorkMask (sh j) = true
  · have hb := (mask_bounds hm).2
    rw [foldl_single_idx (workDim n) (fun k => A i k * (if sh j = embedWork k then wt j else 0)) ((sh j).val - 1)]
    · rw [dite_eq_left hb]
      simp only [hm, ↓reduceDIte]
      change A i (maskToWorkIdx hm) * (if sh j = embedWork (maskToWorkIdx hm) then wt j else 0) = _
      rw [embedWork_maskToWorkIdx hm, ite_eq_left rfl]
    · intro k hne; rw [ite_eq_right, Int.mul_zero]; intro heq
      exact hne (congrArg Fin.val (embedWork_inj (heq.symm.trans (embedWork_maskToWorkIdx hm).symm)))
  · rw [foldl_all_zero]
    · simp only [hm, Bool.false_eq_true, ↓reduceDIte]
    · intro k; rw [ite_eq_right, Int.mul_zero]; intro heq; apply hm; rw [heq]; exact inWorkMask_embedWork k

/-!
### Часть 2 (Блок 2.2а-1): Формулы произведений `L_a R_b` и `R_b L_a`
-/

theorem matMul_LR_entry {n : Nat} (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n) :
    matMul (compressedL F a) (compressedR F b) i j =
      if inWorkMask (xorIdx (embedWork j) (genIdx b)) = true ∧
         xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i then
        F (genIdx a) (xorIdx (embedWork j) (genIdx b)) * F (embedWork j) (genIdx b)
      else 0 := by
  dsimp only [compressedR]
  rw [matMul_monomial_right]
  by_cases hm : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true
  · rw [dite_eq_left hm]
    dsimp only [compressedL, monomialShift]
    by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
    · have hi' : xorIdx (genIdx a) (embedWork (maskToWorkIdx hm)) = embedWork i := by
        rw [embedWork_maskToWorkIdx hm, ← xorIdx_assoc]
        exact hi
      rw [ite_eq_left hi', ite_eq_left ⟨hm, hi⟩, embedWork_maskToWorkIdx hm]
    · have hi' : ¬ (xorIdx (genIdx a) (embedWork (maskToWorkIdx hm)) = embedWork i) := by
        rw [embedWork_maskToWorkIdx hm, ← xorIdx_assoc]
        exact hi
      rw [ite_eq_right hi', ite_eq_right (fun h => hi h.2), Int.zero_mul]
  · rw [dite_eq_right hm, ite_eq_right (fun h => hm h.1)]

/-!
### Часть 2 (Блок 2.2а-2): Формула произведения `R_b L_a`
-/

theorem matMul_RL_entry {n : Nat} (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n) :
    matMul (compressedR F b) (compressedL F a) i j =
      if inWorkMask (xorIdx (genIdx a) (embedWork j)) = true ∧
         xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i then
        F (xorIdx (genIdx a) (embedWork j)) (genIdx b) * F (genIdx a) (embedWork j)
      else 0 := by
  dsimp only [SignCochain, compressedL] at F ⊢
  rw [matMul_monomial_right]
  by_cases hm : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true
  · rw [dite_eq_left hm]
    dsimp only [compressedR, monomialShift]
    by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
    · have hi' : xorIdx (embedWork (maskToWorkIdx hm)) (genIdx b) = embedWork i := by
        rw [embedWork_maskToWorkIdx hm]
        exact hi
      rw [ite_eq_left hi', ite_eq_left ⟨hm, hi⟩, embedWork_maskToWorkIdx hm]
    · have hi' : ¬ (xorIdx (embedWork (maskToWorkIdx hm)) (genIdx b) = embedWork i) := by
        rw [embedWork_maskToWorkIdx hm]
        exact hi
      rw [ite_eq_right hi', ite_eq_right (fun h => hi h.2), Int.zero_mul]
  · rw [dite_eq_right hm, ite_eq_right (fun h => hm h.1)]

/-!
### Часть 2 (Блок 2.2б-1): Глобальная формула коммутатора `[L_a, R_b]`
-/

theorem matComm_LR_entry {n : Nat} (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n) :
    matComm (compressedL F a) (compressedR F b) i j =
      if xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i then
        (if inWorkMask (xorIdx (embedWork j) (genIdx b)) = true then (1 : Int) else 0) *
          (F (genIdx a) (xorIdx (embedWork j) (genIdx b)) * F (embedWork j) (genIdx b)) -
        (if inWorkMask (xorIdx (genIdx a) (embedWork j)) = true then (1 : Int) else 0) *
          (F (xorIdx (genIdx a) (embedWork j)) (genIdx b) * F (genIdx a) (embedWork j))
      else 0 := by
  dsimp only [SignCochain, matComm] at F ⊢
  rw [matMul_LR_entry F a b i j, matMul_RL_entry F a b i j]
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · rw [ite_eq_left hi]
    have hterm2 :
        (if inWorkMask (xorIdx (genIdx a) (embedWork j)) = true ∧
            xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i then
          F (xorIdx (genIdx a) (embedWork j)) (genIdx b) * F (genIdx a) (embedWork j)
        else 0) =
        (if inWorkMask (xorIdx (genIdx a) (embedWork j)) = true then (1 : Int) else 0) *
          (F (xorIdx (genIdx a) (embedWork j)) (genIdx b) * F (genIdx a) (embedWork j)) := by
      by_cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true
      · rw [ite_eq_left ⟨hL, hi⟩, ite_eq_left hL, Int.one_mul]
      · rw [ite_eq_right (fun h => hL h.1), ite_eq_right hL, Int.zero_mul]
    rw [hterm2]
    by_cases hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true
    · rw [ite_eq_left ⟨hR, hi⟩, ite_eq_left hR, Int.one_mul]
    · rw [ite_eq_right (fun h => hR h.1), ite_eq_right hR, Int.zero_mul]
  · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.2), ite_eq_right (fun h => hi h.2),
        Int.sub_self]

/-!
### Часть 2 (Блок 2.2б-2): Факторизация во внутренней области через `1 - ∂F`
-/

theorem matComm_LR_interior_entry {n : Nat} {F : SignCochain n} (hF : IsValidCochain F)
    (a b : Fin n) (i j : WorkIdx n)
    (hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true)
    (hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true) :
    matComm (compressedL F a) (compressedR F b) i j =
      if xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i then
        (F (genIdx a) (xorIdx (embedWork j) (genIdx b)) * F (embedWork j) (genIdx b)) *
          (1 - coboundary3 F (genIdx a) (embedWork j) (genIdx b))
      else 0 := by
  dsimp only [SignCochain] at F ⊢
  rw [matComm_LR_entry F a b i j]
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hR, ite_eq_left hL, Int.one_mul, Int.one_mul]
    let u : Int := F (genIdx a) (xorIdx (embedWork j) (genIdx b)) * F (embedWork j) (genIdx b)
    let p : Int := F (xorIdx (genIdx a) (embedWork j)) (genIdx b) * F (genIdx a) (embedWork j)
    have hcob : coboundary3 F (genIdx a) (embedWork j) (genIdx b) = p * u := by
      unfold coboundary3
      dsimp only [p, u]
      ac_rfl
    have hu : u = 1 ∨ u = -1 :=
      pm_mul (hF.1 (genIdx a) (xorIdx (embedWork j) (genIdx b))) (hF.1 (embedWork j) (genIdx b))
    have hcomm : u * (p * u) = p * (u * u) := by ac_rfl
    change u - p = u * (1 - coboundary3 F (genIdx a) (embedWork j) (genIdx b))
    rw [hcob, Int.mul_sub, Int.mul_one]
    symm
    calc
      u - u * (p * u) = u - p * (u * u) := by rw [hcomm]
      _ = u - p * 1 := by rw [pm_sq_one hu]
      _ = u - p := by rw [Int.mul_one]
  · rw [ite_eq_right hi, ite_eq_right hi]


/-!
### Часть 2 (Блок 2.2б-3): Полный спектр элементов `[L_a, R_b]` в `{0, ±1, ±2}`
-/

theorem matComm_LR_entry_spectrum {n : Nat} {F : SignCochain n} (hF : IsValidCochain F)
    (a b : Fin n) (i j : WorkIdx n) :
    let v := matComm (compressedL F a) (compressedR F b) i j
    v = 0 ∨ v = 1 ∨ v = -1 ∨ v = 2 ∨ v = -2 := by
  dsimp only [SignCochain] at F ⊢
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · by_cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true
    · by_cases hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true
      · rw [matComm_LR_interior_entry hF a b i j hL hR, ite_eq_left hi]
        rcases coboundary3_pm_one hF (genIdx a) (embedWork j) (genIdx b) with hd | hd
        · rw [hd, Int.sub_self, Int.mul_zero]
          exact Or.inl rfl
        · rw [hd]
          rcases pm_mul (hF.1 (genIdx a) (xorIdx (embedWork j) (genIdx b)))
            (hF.1 (embedWork j) (genIdx b)) with hu | hu
          · rw [hu]
            exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
          · rw [hu]
            exact Or.inr (Or.inr (Or.inr (Or.inr (by decide))))
      · rw [matComm_LR_entry F a b i j, ite_eq_left hi, ite_eq_right hR, ite_eq_left hL,
            Int.zero_mul, Int.one_mul, Int.zero_sub]
        rcases pm_mul (hF.1 (xorIdx (genIdx a) (embedWork j)) (genIdx b))
          (hF.1 (genIdx a) (embedWork j)) with hp | hp
        · rw [hp]; exact Or.inr (Or.inr (Or.inl (by decide)))
        · rw [hp]; exact Or.inr (Or.inl (by decide))
    · by_cases hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true
      · rw [matComm_LR_entry F a b i j, ite_eq_left hi, ite_eq_left hR, ite_eq_right hL,
            Int.one_mul, Int.zero_mul, Int.sub_zero]
        rcases pm_mul (hF.1 (genIdx a) (xorIdx (embedWork j) (genIdx b)))
          (hF.1 (embedWork j) (genIdx b)) with hu | hu
        · rw [hu]; exact Or.inr (Or.inl (by decide))
        · rw [hu]; exact Or.inr (Or.inr (Or.inl (by decide)))
      · rw [matComm_LR_entry F a b i j, ite_eq_left hi, ite_eq_right hR, ite_eq_right hL,
            Int.zero_mul, Int.zero_mul, Int.sub_self]
        exact Or.inl rfl
  · rw [matComm_LR_entry F a b i j, ite_eq_right hi]
    exact Or.inl rfl

/-!
### Часть 3: Кубическая коцепь и предикат `HasExactTwoScale` для всех `n ≥ 4`
-/

/-- Точный масштаб `v₂ = 1`: среди коммутаторов `[L_a, R_b]` существует элемент `±2`,
    и все матричные элементы лежат в `{0, ±1, ±2}` (отсутствие кратности 4). -/
def HasExactTwoScale {n : Nat} (F : SignCochain n) : Prop :=
  (∃ (a b : Fin n) (i j : WorkIdx n),
    matComm (compressedL F a) (compressedR F b) i j = 2 ∨
    matComm (compressedL F a) (compressedR F b) i j = -2) ∧
  (∀ (a b : Fin n) (i j : WorkIdx n),
    let v := matComm (compressedL F a) (compressedR F b) i j
    v = 0 ∨ v = 1 ∨ v = -1 ∨ v = 2 ∨ v = -2)

/-- Кубическая 2-коцепь `D_{a,b,c}(x, y) = (-1)^{x_a y_b y_c}`. -/
def cubicCochain {n : Nat} (a b c : Fin n) : SignCochain n :=
  fun x y =>
    if ((x.val >>> a.val) &&& 1) = 1 ∧
       ((y.val >>> b.val) &&& 1) = 1 ∧
       ((y.val >>> c.val) &&& 1) = 1 then -1 else 1

theorem cubicCochain_valid {n : Nat} (a b c : Fin n) :
    IsValidCochain (cubicCochain a b c) := by
  refine ⟨fun x y => ?_, fun x => ⟨?_, ?_⟩⟩
  · dsimp only [cubicCochain]
    by_cases h : ((x.val >>> a.val) &&& 1) = 1 ∧
        ((y.val >>> b.val) &&& 1) = 1 ∧ ((y.val >>> c.val) &&& 1) = 1
    · rw [ite_eq_left h]; exact Or.inr rfl
    · rw [ite_eq_right h]; exact Or.inl rfl
  · dsimp only [cubicCochain]
    have hz : ¬ ((((0 : Nat) >>> a.val) &&& 1) = 1 ∧
        ((x.val >>> b.val) &&& 1) = 1 ∧ ((x.val >>> c.val) &&& 1) = 1) := by
      intro h
      have h0 : (0 : Nat) >>> a.val = 0 := Nat.zero_shiftRight a.val
      have hbit : (((0 : Nat) >>> a.val) &&& 1) = 1 := h.1
      rw [h0] at hbit
      exact absurd hbit (by decide)
    rw [ite_eq_right hz]
  · dsimp only [cubicCochain]
    have hz : ¬ (((x.val >>> a.val) &&& 1) = 1 ∧
        (((0 : Nat) >>> b.val) &&& 1) = 1 ∧ (((0 : Nat) >>> c.val) &&& 1) = 1) := by
      intro h
      have h0 : (0 : Nat) >>> b.val = 0 := Nat.zero_shiftRight b.val
      have hbit : (((0 : Nat) >>> b.val) &&& 1) = 1 := h.2.1
      rw [h0] at hbit
      exact absurd hbit (by decide)
    rw [ite_eq_right hz]

/-- Конструктивное доказательство `HasExactTwoScale` для `cubicCochain ⟨0, _⟩ ⟨1, _⟩ ⟨2, _⟩`
    при всех `n ≥ 4` без  и аксиом. -/
theorem cubicCochain_hasExactTwoScale (n : Nat) (hn : 4 ≤ n) :
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    let e2 : Fin n := ⟨2, by omega⟩
    HasExactTwoScale (cubicCochain e0 e1 e2) := by
  intro e0 e1 e2
  have hF := cubicCochain_valid e0 e1 e2
  refine ⟨?_, fun a b i j => matComm_LR_entry_spectrum hF a b i j⟩
  have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  let i : WorkIdx n := ⟨2, by dsimp [workDim]; omega⟩
  let j : WorkIdx n := ⟨5, by dsimp [workDim]; omega⟩
  refine ⟨e0, e2, i, j, ?_⟩
  have hL_val : (xorIdx (genIdx e0) (embedWork j)).val = 7 := by
    change 2 ^ 0 ^^^ (5 + 1) = 7; decide
  have hR_val : (xorIdx (embedWork j) (genIdx e2)).val = 2 := by
    change (5 + 1) ^^^ 2 ^ 2 = 2; decide
  have hL : inWorkMask (xorIdx (genIdx e0) (embedWork j)) = true := by
    dsimp only [inWorkMask]
    rw [hL_val]
    exact decide_eq_true (by omega)
  have hR : inWorkMask (xorIdx (embedWork j) (genIdx e2)) = true := by
    dsimp only [inWorkMask]
    rw [hR_val]
    exact decide_eq_true (by omega)
  have hi : xorIdx (xorIdx (genIdx e0) (embedWork j)) (genIdx e2) = embedWork i := by
    apply Fin.ext
    change (2 ^ 0 ^^^ (5 + 1)) ^^^ 2 ^ 2 = 2 + 1
    decide
  rw [matComm_LR_interior_entry hF e0 e2 i j hL hR, ite_eq_left hi]
  have hval :
      cubicCochain e0 e1 e2 (genIdx e0) (xorIdx (embedWork j) (genIdx e2)) *
      cubicCochain e0 e1 e2 (embedWork j) (genIdx e2) = 1 := by
    change
      (if ((2 ^ 0 >>> 0) &&& 1) = 1 ∧ (((5 + 1) ^^^ 2 ^ 2) >>> 1 &&& 1) = 1 ∧
          (((5 + 1) ^^^ 2 ^ 2) >>> 2 &&& 1) = 1 then (-1 : Int) else 1) *
      (if (((5 + 1) >>> 0) &&& 1) = 1 ∧ ((2 ^ 2 >>> 1) &&& 1) = 1 ∧
          ((2 ^ 2 >>> 2) &&& 1) = 1 then (-1 : Int) else 1) = 1
    decide
  have hcob : coboundary3 (cubicCochain e0 e1 e2) (genIdx e0) (embedWork j) (genIdx e2) = -1 := by
    change
      (if (((5 + 1) >>> 0) &&& 1) = 1 ∧ ((2 ^ 2 >>> 1) &&& 1) = 1 ∧
          ((2 ^ 2 >>> 2) &&& 1) = 1 then (-1 : Int) else 1) *
      (if (((2 ^ 0 ^^^ (5 + 1)) >>> 0) &&& 1) = 1 ∧ ((2 ^ 2 >>> 1) &&& 1) = 1 ∧
          ((2 ^ 2 >>> 2) &&& 1) = 1 then (-1 : Int) else 1) *
      (if ((2 ^ 0 >>> 0) &&& 1) = 1 ∧ (((5 + 1) ^^^ 2 ^ 2) >>> 1 &&& 1) = 1 ∧
          (((5 + 1) ^^^ 2 ^ 2) >>> 2 &&& 1) = 1 then (-1 : Int) else 1) *
      (if ((2 ^ 0 >>> 0) &&& 1) = 1 ∧ (((5 + 1) >>> 1) &&& 1) = 1 ∧
          (((5 + 1) >>> 2) &&& 1) = 1 then (-1 : Int) else 1) = -1
    decide
  rw [hval, hcob]
  exact Or.inl (by decide)

/-!
### Часть 4 (Шаг 1): Симметрический дефект и элементы `C₁(2,5) = 2`, `C₁(5,2) = -2`
-/

def symDefect {n : Nat} (A : WorkMat n) (i j : WorkIdx n) : Int :=
  A i j + A j i

def IsSkewSym {n : Nat} (A : WorkMat n) : Prop :=
  ∀ i j : WorkIdx n, symDefect A i j = 0

theorem cubic_C1_entries (n : Nat) (hn : 4 ≤ n) :
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    let e2 : Fin n := ⟨2, by omega⟩
    let C1 := matComm (compressedL (cubicCochain e0 e1 e2) e0)
                      (compressedR (cubicCochain e0 e1 e2) e2)
    let i : WorkIdx n := ⟨2, by
      have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
      dsimp [workDim]; omega⟩
    let j : WorkIdx n := ⟨5, by
      have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
      dsimp [workDim]; omega⟩
    C1 i j = 2 ∧ C1 j i = -2 := by
  intro e0 e1 e2 C1 i j
  have hF := cubicCochain_valid e0 e1 e2
  have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  refine ⟨?_, ?_⟩
  · have hL : inWorkMask (xorIdx (genIdx e0) (embedWork j)) = true := by
      have hv : (xorIdx (genIdx e0) (embedWork j)).val = 7 := by change 2 ^ 0 ^^^ (5 + 1) = 7; decide
      dsimp only [inWorkMask]; rw [hv]; exact decide_eq_true (by omega)
    have hR : inWorkMask (xorIdx (embedWork j) (genIdx e2)) = true := by
      have hv : (xorIdx (embedWork j) (genIdx e2)).val = 2 := by change (5 + 1) ^^^ 2 ^ 2 = 2; decide
      dsimp only [inWorkMask]; rw [hv]; exact decide_eq_true (by omega)
    have hij : xorIdx (xorIdx (genIdx e0) (embedWork j)) (genIdx e2) = embedWork i := by
      apply Fin.ext; change (2 ^ 0 ^^^ (5 + 1)) ^^^ 2 ^ 2 = 2 + 1; decide
    have hval :
        cubicCochain e0 e1 e2 (genIdx e0) (xorIdx (embedWork j) (genIdx e2)) *
        cubicCochain e0 e1 e2 (embedWork j) (genIdx e2) = 1 := by
      change
        (if ((2 ^ 0 >>> 0) &&& 1) = 1 ∧ (((5 + 1) ^^^ 2 ^ 2) >>> 1 &&& 1) = 1 ∧
            (((5 + 1) ^^^ 2 ^ 2) >>> 2 &&& 1) = 1 then (-1 : Int) else 1) *
        (if (((5 + 1) >>> 0) &&& 1) = 1 ∧ ((2 ^ 2 >>> 1) &&& 1) = 1 ∧
            ((2 ^ 2 >>> 2) &&& 1) = 1 then (-1 : Int) else 1) = 1
      decide
    have hcob : coboundary3 (cubicCochain e0 e1 e2) (genIdx e0) (embedWork j) (genIdx e2) = -1 := by
      change
        (if (((5 + 1) >>> 0) &&& 1) = 1 ∧ ((2 ^ 2 >>> 1) &&& 1) = 1 ∧
            ((2 ^ 2 >>> 2) &&& 1) = 1 then (-1 : Int) else 1) *
        (if (((2 ^ 0 ^^^ (5 + 1)) >>> 0) &&& 1) = 1 ∧ ((2 ^ 2 >>> 1) &&& 1) = 1 ∧
            ((2 ^ 2 >>> 2) &&& 1) = 1 then (-1 : Int) else 1) *
        (if ((2 ^ 0 >>> 0) &&& 1) = 1 ∧ (((5 + 1) ^^^ 2 ^ 2) >>> 1 &&& 1) = 1 ∧
            (((5 + 1) ^^^ 2 ^ 2) >>> 2 &&& 1) = 1 then (-1 : Int) else 1) *
        (if ((2 ^ 0 >>> 0) &&& 1) = 1 ∧ (((5 + 1) >>> 1) &&& 1) = 1 ∧
            (((5 + 1) >>> 2) &&& 1) = 1 then (-1 : Int) else 1) = -1
      decide
    dsimp only [C1]
    rw [matComm_LR_interior_entry hF e0 e2 i j hL hR, ite_eq_left hij, hval, hcob]
    decide
  · have hL : inWorkMask (xorIdx (genIdx e0) (embedWork i)) = true := by
      have hv : (xorIdx (genIdx e0) (embedWork i)).val = 2 := by change 2 ^ 0 ^^^ (2 + 1) = 2; decide
      dsimp only [inWorkMask]; rw [hv]; exact decide_eq_true (by omega)
    have hR : inWorkMask (xorIdx (embedWork i) (genIdx e2)) = true := by
      have hv : (xorIdx (embedWork i) (genIdx e2)).val = 7 := by change (2 + 1) ^^^ 2 ^ 2 = 7; decide
      dsimp only [inWorkMask]; rw [hv]; exact decide_eq_true (by omega)
    have hji : xorIdx (xorIdx (genIdx e0) (embedWork i)) (genIdx e2) = embedWork j := by
      apply Fin.ext; change (2 ^ 0 ^^^ (2 + 1)) ^^^ 2 ^ 2 = 5 + 1; decide
    have hval :
        cubicCochain e0 e1 e2 (genIdx e0) (xorIdx (embedWork i) (genIdx e2)) *
        cubicCochain e0 e1 e2 (embedWork i) (genIdx e2) = -1 := by
      change
        (if ((2 ^ 0 >>> 0) &&& 1) = 1 ∧ (((2 + 1) ^^^ 2 ^ 2) >>> 1 &&& 1) = 1 ∧
            (((2 + 1) ^^^ 2 ^ 2) >>> 2 &&& 1) = 1 then (-1 : Int) else 1) *
        (if (((2 + 1) >>> 0) &&& 1) = 1 ∧ ((2 ^ 2 >>> 1) &&& 1) = 1 ∧
            ((2 ^ 2 >>> 2) &&& 1) = 1 then (-1 : Int) else 1) = -1
      decide
    have hcob : coboundary3 (cubicCochain e0 e1 e2) (genIdx e0) (embedWork i) (genIdx e2) = -1 := by
      change
        (if (((2 + 1) >>> 0) &&& 1) = 1 ∧ ((2 ^ 2 >>> 1) &&& 1) = 1 ∧
            ((2 ^ 2 >>> 2) &&& 1) = 1 then (-1 : Int) else 1) *
        (if (((2 ^ 0 ^^^ (2 + 1)) >>> 0) &&& 1) = 1 ∧ ((2 ^ 2 >>> 1) &&& 1) = 1 ∧
            ((2 ^ 2 >>> 2) &&& 1) = 1 then (-1 : Int) else 1) *
        (if ((2 ^ 0 >>> 0) &&& 1) = 1 ∧ (((2 + 1) ^^^ 2 ^ 2) >>> 1 &&& 1) = 1 ∧
            (((2 + 1) ^^^ 2 ^ 2) >>> 2 &&& 1) = 1 then (-1 : Int) else 1) *
        (if ((2 ^ 0 >>> 0) &&& 1) = 1 ∧ (((2 + 1) >>> 1) &&& 1) = 1 ∧
            (((2 + 1) >>> 2) &&& 1) = 1 then (-1 : Int) else 1) = -1
      decide
    dsimp only [C1]
    rw [matComm_LR_interior_entry hF e0 e2 j i hL hR, ite_eq_left hji, hval, hcob]
    decide

/-!
### Часть 4 (Шаг 2а): Одноточечная свёртка и граничные элементы `C₁(0,3) = -1`, `C₁(3,0) = 1`
-/

theorem foldl_single_work {m : Nat} (f : Fin m → Int) (k₀ : Fin m)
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
        have hlt1 : ¬ (k₀.val < d) := by rw [← hlast]; exact Nat.lt_irrefl d
        have hlt2 : k₀.val < d + 1 := by rw [← hlast]; exact Nat.lt_succ_self d
        rw [dite_eq_right hlt1, dite_eq_left hlt2, Int.zero_add, hk]
      · have hne : (⟨d, hl⟩ : Fin m) ≠ k₀ := fun h => hlast (congrArg Fin.val h)
        rw [hz ⟨d, hl⟩ hne, Int.add_zero]
        by_cases hp : k₀.val < d
        · rw [dite_eq_left hp, dite_eq_left (Nat.lt_succ_of_lt hp)]
        · rw [dite_eq_right hp, dite_eq_right (by omega : ¬ (k₀.val < d + 1))]
  have hres := gen m (Nat.le_refl m)
  rw [dite_eq_left k₀.isLt] at hres
  exact hres

theorem cubic_C1_aux_entries (n : Nat) (hn : 4 ≤ n) :
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    let e2 : Fin n := ⟨2, by omega⟩
    let C1 := matComm (compressedL (cubicCochain e0 e1 e2) e0)
                      (compressedR (cubicCochain e0 e1 e2) e2)
    let r0 : WorkIdx n := ⟨0, by
      have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
      dsimp [workDim]; omega⟩
    let k : WorkIdx n := ⟨3, by
      have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
      dsimp [workDim]; omega⟩
    C1 r0 k = -1 ∧ C1 k r0 = 1 := by
  intro e0 e1 e2 C1 r0 k
  have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  refine ⟨?_, ?_⟩
  · dsimp only [C1]
    rw [matComm_LR_entry (cubicCochain e0 e1 e2) e0 e2 r0 k]
    have h1 : xorIdx (xorIdx (genIdx e0) (embedWork k)) (genIdx e2) = embedWork r0 := by
      apply Fin.ext; change (2 ^ 0 ^^^ (3 + 1)) ^^^ 2 ^ 2 = 0 + 1; decide
    have hR0 : ¬ (inWorkMask (xorIdx (embedWork k) (genIdx e2)) = true) := by
      have hv : (xorIdx (embedWork k) (genIdx e2)).val = 0 := by
        change (3 + 1) ^^^ 2 ^ 2 = 0; decide
      dsimp only [inWorkMask]; rw [hv, decide_eq_true_eq]; omega
    have hL0 : inWorkMask (xorIdx (genIdx e0) (embedWork k)) = true := by
      have hv : (xorIdx (genIdx e0) (embedWork k)).val = 5 := by
        change 2 ^ 0 ^^^ (3 + 1) = 5; decide
      dsimp only [inWorkMask]; rw [hv]; exact decide_eq_true (by omega)
    have hp0 :
        cubicCochain e0 e1 e2 (xorIdx (genIdx e0) (embedWork k)) (genIdx e2) *
        cubicCochain e0 e1 e2 (genIdx e0) (embedWork k) = 1 := by
      change
        (if (((2 ^ 0 ^^^ (3 + 1)) >>> 0) &&& 1) = 1 ∧ ((2 ^ 2 >>> 1) &&& 1) = 1 ∧
            ((2 ^ 2 >>> 2) &&& 1) = 1 then (-1 : Int) else 1) *
        (if ((2 ^ 0 >>> 0) &&& 1) = 1 ∧ (((3 + 1) >>> 1) &&& 1) = 1 ∧
            (((3 + 1) >>> 2) &&& 1) = 1 then (-1 : Int) else 1) = 1
      decide
    rw [ite_eq_left h1, ite_eq_right hR0, ite_eq_left hL0, Int.zero_mul, Int.one_mul, hp0]
    decide
  · dsimp only [C1]
    rw [matComm_LR_entry (cubicCochain e0 e1 e2) e0 e2 k r0]
    have h1 : xorIdx (xorIdx (genIdx e0) (embedWork r0)) (genIdx e2) = embedWork k := by
      apply Fin.ext; change (2 ^ 0 ^^^ (0 + 1)) ^^^ 2 ^ 2 = 3 + 1; decide
    have hR0 : inWorkMask (xorIdx (embedWork r0) (genIdx e2)) = true := by
      have hv : (xorIdx (embedWork r0) (genIdx e2)).val = 5 := by
        change (0 + 1) ^^^ 2 ^ 2 = 5; decide
      dsimp only [inWorkMask]; rw [hv]; exact decide_eq_true (by omega)
    have hL0 : ¬ (inWorkMask (xorIdx (genIdx e0) (embedWork r0)) = true) := by
      have hv : (xorIdx (genIdx e0) (embedWork r0)).val = 0 := by
        change 2 ^ 0 ^^^ (0 + 1) = 0; decide
      dsimp only [inWorkMask]; rw [hv, decide_eq_true_eq]; omega
    have hu0 :
        cubicCochain e0 e1 e2 (genIdx e0) (xorIdx (embedWork r0) (genIdx e2)) *
        cubicCochain e0 e1 e2 (embedWork r0) (genIdx e2) = 1 := by
      change
        (if ((2 ^ 0 >>> 0) &&& 1) = 1 ∧ (((0 + 1) ^^^ 2 ^ 2) >>> 1 &&& 1) = 1 ∧
            (((0 + 1) ^^^ 2 ^ 2) >>> 2 &&& 1) = 1 then (-1 : Int) else 1) *
        (if (((0 + 1) >>> 0) &&& 1) = 1 ∧ ((2 ^ 2 >>> 1) &&& 1) = 1 ∧
            ((2 ^ 2 >>> 2) &&& 1) = 1 then (-1 : Int) else 1) = 1
      decide
    rw [ite_eq_left h1, ite_eq_left hR0, ite_eq_right hL0, Int.one_mul, Int.zero_mul, hu0]
    decide

/-!
### Часть 4 (Шаг 2б): Выход за пределы `so(W_n)` на втором коммутаторе `C₂ = [[L₀, R₂], L₁]`
-/

private theorem xor_two_eq_three_imp (x : Nat) (h : 2 ^^^ x = 3) : x = 1 := by
  have h1 : 2 ^^^ (2 ^^^ x) = 2 ^^^ 3 := congrArg (2 ^^^ ·) h
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
  have h23 : (2 : Nat) ^^^ 3 = 1 := by decide
  rw [h23] at h1
  exact h1

private theorem xor_two_eq_four_imp (x : Nat) (h : 2 ^^^ x = 4) : x = 6 := by
  have h1 : 2 ^^^ (2 ^^^ x) = 2 ^^^ 4 := congrArg (2 ^^^ ·) h
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
  have h24 : (2 : Nat) ^^^ 4 = 6 := by decide
  rw [h24] at h1
  exact h1

theorem cubicCochain_symDefect_and_escapes_so (n : Nat) (hn : 4 ≤ n) :
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    let e2 : Fin n := ⟨2, by omega⟩
    let F := cubicCochain e0 e1 e2
    let C1 := matComm (compressedL F e0) (compressedR F e2)
    let C2 := matComm C1 (compressedL F e1)
    let i : WorkIdx n := ⟨2, by
      have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
      dsimp [workDim]; omega⟩
    let k : WorkIdx n := ⟨3, by
      have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
      dsimp [workDim]; omega⟩
    symDefect C2 i k = 6 ∧ ¬ IsSkewSym C2 := by
  intro e0 e1 e2 F C1 C2 i k
  have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  let j : WorkIdx n := ⟨5, by dsimp [workDim]; omega⟩
  let r0 : WorkIdx n := ⟨0, by dsimp [workDim]; omega⟩
  have hC1_ij : C1 i j = 2 := (cubic_C1_entries n hn).1
  have hC1_ji : C1 j i = -2 := (cubic_C1_entries n hn).2
  have hC1_r0k : C1 r0 k = -1 := (cubic_C1_aux_entries n hn).1
  have hC1_kr0 : C1 k r0 = 1 := (cubic_C1_aux_entries n hn).2
  have hC2_ik : C2 i k = 3 := by
    dsimp only [C2, matComm]
    have hm1 : matMul C1 (compressedL F e1) i k = 2 := by
      dsimp only [compressedL]; rw [matMul_monomial_right]
      have hmk_val : (xorIdx (genIdx e1) (embedWork k)).val = 6 := by
        change 2 ^ 1 ^^^ (3 + 1) = 6; decide
      have hmk : inWorkMask (xorIdx (genIdx e1) (embedWork k)) = true := by
        dsimp only [inWorkMask]; rw [hmk_val]; exact decide_eq_true (by omega)
      have hidx : maskToWorkIdx hmk = j := by
        apply Fin.ext
        have he := congrArg Fin.val (embedWork_maskToWorkIdx hmk)
        rw [hmk_val] at he
        change (maskToWorkIdx hmk).val + 1 = 6 at he
        change (maskToWorkIdx hmk).val = 5
        omega
      have hFk : F (genIdx e1) (embedWork k) = 1 := by
        change (if ((2 ^ 1 >>> 0) &&& 1) = 1 ∧ (((3 + 1) >>> 1) &&& 1) = 1 ∧
            (((3 + 1) >>> 2) &&& 1) = 1 then (-1 : Int) else 1) = 1; decide
      dsimp only [WorkMat] at C1
      rw [dite_eq_left hmk, hidx, hC1_ij, hFk]; decide
    have hm2 : matMul (compressedL F e1) C1 i k = -1 := by
      dsimp only [matMul, compressedL, monomialShift]
      rw [foldl_single_work _ r0]
      · have hcond : xorIdx (genIdx e1) (embedWork r0) = embedWork i := by
          apply Fin.ext; change 2 ^ 1 ^^^ (0 + 1) = 2 + 1; decide
        have hFr0 : F (genIdx e1) (embedWork r0) = 1 := by
          change (if ((2 ^ 1 >>> 0) &&& 1) = 1 ∧ (((0 + 1) >>> 1) &&& 1) = 1 ∧
              (((0 + 1) >>> 2) &&& 1) = 1 then (-1 : Int) else 1) = 1; decide
        rw [ite_eq_left hcond, hFr0, hC1_r0k]; decide
      · intro r hr
        have hne : xorIdx (genIdx e1) (embedWork r) ≠ embedWork i := by
          intro heq; apply hr; apply Fin.ext
          have hv := congrArg Fin.val heq
          change 2 ^^^ (r.val + 1) = 3 at hv
          have hx := xor_two_eq_three_imp (r.val + 1) hv
          change r.val = 0
          omega
        rw [ite_eq_right hne, Int.zero_mul]
    rw [hm1, hm2]; decide
  have hC2_ki : C2 k i = 3 := by
    dsimp only [C2, matComm]
    have hm1 : matMul C1 (compressedL F e1) k i = 1 := by
      dsimp only [compressedL]; rw [matMul_monomial_right]
      have hmi_val : (xorIdx (genIdx e1) (embedWork i)).val = 1 := by
        change 2 ^ 1 ^^^ (2 + 1) = 1; decide
      have hmi : inWorkMask (xorIdx (genIdx e1) (embedWork i)) = true := by
        dsimp only [inWorkMask]; rw [hmi_val]; exact decide_eq_true (by omega)
      have hidx : maskToWorkIdx hmi = r0 := by
        apply Fin.ext
        have he := congrArg Fin.val (embedWork_maskToWorkIdx hmi)
        rw [hmi_val] at he
        change (maskToWorkIdx hmi).val + 1 = 1 at he
        change (maskToWorkIdx hmi).val = 0
        omega
      have hFi : F (genIdx e1) (embedWork i) = 1 := by
        change (if ((2 ^ 1 >>> 0) &&& 1) = 1 ∧ (((2 + 1) >>> 1) &&& 1) = 1 ∧
            (((2 + 1) >>> 2) &&& 1) = 1 then (-1 : Int) else 1) = 1; decide
      dsimp only [WorkMat] at C1
      rw [dite_eq_left hmi, hidx, hC1_kr0, hFi]; decide
    have hm2 : matMul (compressedL F e1) C1 k i = -2 := by
      dsimp only [matMul, compressedL, monomialShift]
      rw [foldl_single_work _ j]
      · have hcond : xorIdx (genIdx e1) (embedWork j) = embedWork k := by
          apply Fin.ext; change 2 ^ 1 ^^^ (5 + 1) = 3 + 1; decide
        have hFj : F (genIdx e1) (embedWork j) = 1 := by
          change (if ((2 ^ 1 >>> 0) &&& 1) = 1 ∧ (((5 + 1) >>> 1) &&& 1) = 1 ∧
              (((5 + 1) >>> 2) &&& 1) = 1 then (-1 : Int) else 1) = 1; decide
        rw [ite_eq_left hcond, hFj, hC1_ji]; decide
      · intro r hr
        have hne : xorIdx (genIdx e1) (embedWork r) ≠ embedWork k := by
          intro heq; apply hr; apply Fin.ext
          have hv := congrArg Fin.val heq
          change 2 ^^^ (r.val + 1) = 4 at hv
          have hx := xor_two_eq_four_imp (r.val + 1) hv
          change r.val = 5
          omega
        rw [ite_eq_right hne, Int.zero_mul]
    rw [hm1, hm2]; decide
  have hdef : symDefect C2 i k = 6 := by
    dsimp only [symDefect]; rw [hC2_ik, hC2_ki]; decide
  refine ⟨hdef, fun hskew => ?_⟩
  have h0 := hskew i k
  rw [hdef] at h0
  exact absurd h0 (by decide)

-- === [Z4-BLOCK 5.1b START: Прямой выход C₂ и S_{u,v} в gl(W_n) по ненулевому следу] ===

/-!
### Часть 5 (Блок 5.1): Ассоциативное замыкание в `gl(W_n)` через след квадрата дефекта
-/

def workTrace {n : Nat} (A : WorkMat n) : Int :=
  Fin.foldl (workDim n) (fun acc k => acc + A k k) 0

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have heq : x * x = (-x) * (-x) := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq]; exact Int.mul_nonneg (by omega) (by omega)

private theorem int_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  by_cases hp : 0 < x
  · exact Int.mul_pos hp hp
  · have heq : x * x = (-x) * (-x) := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq]; exact Int.mul_pos (by omega) (by omega)

private theorem foldl_ge_single {m : Nat} (f : Fin m → Int) (hnn : ∀ k, 0 ≤ f k) (k₀ : Fin m) :
    f k₀ ≤ Fin.foldl m (fun acc k => acc + f k) 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      (if k₀.val < lim then f k₀ else 0) ≤
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim; induction lim with
    | zero => intro _; rw [ite_eq_right (Nat.not_lt_zero k₀.val)]; exact Int.le_refl 0
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      have hih := ih (Nat.le_of_succ_le hl)
      have hfd := hnn ⟨d, hl⟩
      by_cases hlast : d = k₀.val
      · have hk : (⟨d, hl⟩ : Fin m) = k₀ := Fin.ext hlast
        rw [ite_eq_right (by omega : ¬ k₀.val < d)] at hih
        rw [ite_eq_left (by omega : k₀.val < d + 1), hk]
        omega
      · by_cases hp : k₀.val < d
        · rw [ite_eq_left hp] at hih
          rw [ite_eq_left (by omega : k₀.val < d + 1)]
          omega
        · rw [ite_eq_right hp] at hih
          rw [ite_eq_right (by omega : ¬ k₀.val < d + 1)]
          omega
  have hres := gen m (Nat.le_refl m)
  rw [ite_eq_left k₀.isLt] at hres
  exact hres

/-- **Теорема 1 (Выход произвольного ненулевого симметрического дефекта в `gl(W_n)`):**
    Для любой симметрической матрицы `S` (`S j i = S i j`) с ненулевым элементом `S u v ≠ 0`
    след её квадрата строго положителен (`Tr(S²) > 0`, следовательно `Tr(S²) ≠ 0`). -/
theorem workTrace_sym_sq_pos {n : Nat} {S : WorkMat n}
    (hsym : ∀ i j : WorkIdx n, S j i = S i j) {u v : WorkIdx n} (hne : S u v ≠ 0) :
    0 < workTrace (matMul S S) := by
  have hdiag_nn : ∀ k : WorkIdx n, 0 ≤ matMul S S k k := by
    intro k; dsimp only [matMul]
    have hge := foldl_ge_single (fun j => S k j * S j k)
      (fun j => by rw [hsym j k]; exact int_sq_nonneg (S j k)) k
    rw [hsym k k] at hge
    have hsq := int_sq_nonneg (S k k)
    omega
  have hu_ge : S u v * S u v ≤ matMul S S u u := by
    have hge := foldl_ge_single (fun j => S u j * S j u)
      (fun j => by rw [hsym j u]; exact int_sq_nonneg (S j u)) v
    rw [hsym u v] at hge
    exact hge
  have htr_ge := foldl_ge_single (fun k => matMul S S k k) hdiag_nn u
  have hpos := int_sq_pos hne
  dsimp only [workTrace]
  omega

/-- **Следствие для кубического твиста (`n ≥ 4`):**
    Симметрическая компонента `S₂ = C₂ + C₂ᵀ` второго коммутатора `C₂ = [[L₀, R₂], L₁]`
    имеет строго ненулевой след квадрата `Tr(S₂²) > 0`, выводящий алгебру в `gl(2^n - 2)`. -/
theorem cubic_C2_symPart_trace_sq_ne_zero (n : Nat) (hn : 4 ≤ n) :
    let e0 : Fin n := ⟨0, by omega⟩; let e1 : Fin n := ⟨1, by omega⟩; let e2 : Fin n := ⟨2, by omega⟩
    let C2 := matComm (matComm (compressedL (cubicCochain e0 e1 e2) e0)
                               (compressedR (cubicCochain e0 e1 e2) e2))
                      (compressedL (cubicCochain e0 e1 e2) e1)
    let S2 : WorkMat n := fun i j => symDefect C2 i j
    workTrace (matMul S2 S2) ≠ 0 := by
  intro e0 e1 e2 C2 S2
  have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  let i : WorkIdx n := ⟨2, by dsimp [workDim]; omega⟩
  let k : WorkIdx n := ⟨3, by dsimp [workDim]; omega⟩
  have hdef : S2 i k = 6 := (cubicCochain_symDefect_and_escapes_so n hn).1
  have hpos := workTrace_sym_sq_pos (S := S2)
    (fun a b => Int.add_comm (C2 b a) (C2 a b)) (u := i) (v := k) (by rw [hdef]; decide)
  omega

/-- Элементарная симметрическая матрица `S_{u,v} = E_{u,v} + E_{v,u}` на `W_n`. -/
def workElemSym {n : Nat} (u v : WorkIdx n) : WorkMat n :=
  fun i j => (if i = u ∧ j = v then 1 else 0) + (if i = v ∧ j = u then 1 else 0)

-- === [Z4-BLOCK 5.1b END] ===

-- === [Z4-BLOCK 5.2 START: Гауссовы целые Z[i] и замкнутость унитарной алгебры Ли u(W_n)] ===

/-!
### Часть 5 (Блок 5.2): Комплексификация `ℤ[i]` (`ℤ₄ = {±1, ±i}`) и алгебра Ли `u(2^n - 2)`
-/

/-- Кольцо гауссовых целых `ℤ[i]`. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def gAdd (x y : GaussInt) : GaussInt := ⟨x.re + y.re, x.im + y.im⟩
def gSub (x y : GaussInt) : GaussInt := ⟨x.re - y.re, x.im - y.im⟩
def gNeg (x : GaussInt) : GaussInt := ⟨-x.re, -x.im⟩
def gConj (x : GaussInt) : GaussInt := ⟨x.re, -x.im⟩
def gMul (x y : GaussInt) : GaussInt :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

abbrev CWorkMat (n : Nat) := WorkIdx n → WorkIdx n → GaussInt

def cmatMul {n : Nat} (A B : CWorkMat n) : CWorkMat n :=
  fun i j => Fin.foldl (workDim n) (fun acc k => gAdd acc (gMul (A i k) (B k j))) ⟨0, 0⟩

def cmatComm {n : Nat} (A B : CWorkMat n) : CWorkMat n :=
  fun i j => gSub (cmatMul A B i j) (cmatMul B A i j)

def cworkTrace {n : Nat} (M : CWorkMat n) : GaussInt :=
  Fin.foldl (workDim n) (fun acc k => gAdd acc (M k k)) ⟨0, 0⟩

/-- Предикат косоэрмитовости (`M† = -M`, принадлежность унитарной алгебры Ли `u(2^n - 2)`):
    `M j i = - conj(M i j)`. -/
def IsSkewHermitian {n : Nat} (M : CWorkMat n) : Prop :=
  ∀ i j : WorkIdx n, M j i = gNeg (gConj (M i j))

/-- Прямое вложение вещественных матриц (`so(W_n) ⊂ u(W_n)`). -/
def embedReal {n : Nat} (A : WorkMat n) : CWorkMat n :=
  fun i j => ⟨A i j, 0⟩

/-- Умножение вещественной матрицы на мнимую единицу `i ∈ ℤ₄` (`i • S`). -/
def smulI {n : Nat} (A : WorkMat n) : CWorkMat n :=
  fun i j => ⟨0, A i j⟩

theorem embedReal_isSkewHermitian_of_skew {n : Nat} {A : WorkMat n}
    (hskew : ∀ i j : WorkIdx n, A j i = - A i j) :
    IsSkewHermitian (embedReal A) := by
  intro i j; dsimp only [embedReal, gNeg, gConj]; simp only [hskew i j, Int.neg_zero]

/-- **Теорема 2 (Унитаризация симметрического дефекта и ненулевой мнимый след):**
    Для любой симметрической матрицы `S` оператор `i • S` косоэрмитов (`∈ u(2^n - 2)`),
    а для дефекта `S₂ = C₂ + C₂ᵀ` оператор `i • S₂²` косоэрмитов и имеет ненулевой мнимый след. -/
theorem smulI_isSkewHermitian_of_symm {n : Nat} {S : WorkMat n}
    (hsymm : ∀ i j : WorkIdx n, S j i = S i j) :
    IsSkewHermitian (smulI S) := by
  intro i j; dsimp only [smulI, gNeg, gConj]; simp only [hsymm i j, Int.neg_zero, Int.neg_neg]

theorem matMul_sym_is_sym {n : Nat} {S : WorkMat n}
    (hsymm : ∀ i j : WorkIdx n, S j i = S i j) (i j : WorkIdx n) :
    matMul S S j i = matMul S S i j := by
  dsimp only [matMul]
  have hfn : (fun acc (k : WorkIdx n) => acc + S j k * S k i) =
      (fun acc (k : WorkIdx n) => acc + S i k * S k j) := by
    funext acc k
    rw [← hsymm j k, ← hsymm k i, Int.mul_comm (S k j) (S i k)]
  rw [hfn]

theorem cworkTrace_smulI_im {n : Nat} (A : WorkMat n) :
    (cworkTrace (smulI A)).im = workTrace A := by
  dsimp only [cworkTrace, workTrace, smulI]
  have gen : ∀ (lim : Nat) (hl : lim ≤ workDim n),
      (Fin.foldl lim (fun acc (k : Fin lim) =>
        gAdd acc ⟨0, A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩⟩) ⟨0, 0⟩).im =
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last, gAdd]
      exact congrArg (· + A ⟨d, hl⟩ ⟨d, hl⟩) (ih (Nat.le_of_succ_le hl))
  exact gen (workDim n) (Nat.le_refl _)

/-- Ключевое тождество сопряжения произведения двух косоэрмитовых элементов:
    `(- conj b) * (- conj a) = conj(a * b)`. -/
private theorem gMul_skew_step (a b : GaussInt) :
    gMul (gNeg (gConj b)) (gNeg (gConj a)) = gConj (gMul a b) := by
  dsimp only [gMul, gNeg, gConj]
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  congr 1
  · rw [Int.mul_comm b.re a.re, Int.mul_comm b.im a.im]
  · rw [Int.mul_comm b.re a.im, Int.mul_comm b.im a.re]; omega

/-- **Теорема 3 (Замкнутость унитарной алгебры Ли `u(2^n - 2)`):**
    Коммутатор `[A, B] = A * B - B * A` любых двух косоэрмитовых матриц над `ℤ[i]`
    снова является косоэрмитовой матрицей (`IsSkewHermitian (cmatComm A B)`). -/
theorem cmatComm_isSkewHermitian {n : Nat} {A B : CWorkMat n}
    (hA : IsSkewHermitian A) (hB : IsSkewHermitian B) :
    IsSkewHermitian (cmatComm A B) := by
  intro i j; dsimp only [cmatComm, cmatMul]
  have hfold : ∀ (lim : Nat) (hl : lim ≤ workDim n) (p q : WorkIdx n),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        gAdd acc (gMul (A p ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) (B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ q))) ⟨0, 0⟩ =
      gConj (Fin.foldl lim (fun acc (k : Fin lim) =>
        gAdd acc (gMul (B q ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) (A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ p))) ⟨0, 0⟩) := by
    intro lim; induction lim with
    | zero => intro _ _ _; rfl
    | succ d ih =>
      intro hl p q
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl) p q, hA p ⟨d, hl⟩, hB ⟨d, hl⟩ q, gMul_skew_step]
      dsimp only [gAdd, gConj]; congr 1; omega
  have h1 : Fin.foldl (workDim n) (fun acc k => gAdd acc (gMul (A j k) (B k i))) ⟨0, 0⟩ =
      gConj (Fin.foldl (workDim n) (fun acc k => gAdd acc (gMul (B i k) (A k j))) ⟨0, 0⟩) :=
    hfold (workDim n) (Nat.le_refl _) j i
  have h2 : Fin.foldl (workDim n) (fun acc k => gAdd acc (gMul (A i k) (B k j))) ⟨0, 0⟩ =
      gConj (Fin.foldl (workDim n) (fun acc k => gAdd acc (gMul (B j k) (A k i))) ⟨0, 0⟩) :=
    hfold (workDim n) (Nat.le_refl _) i j
  rw [h1, h2]
  dsimp only [gSub, gNeg, gConj]; congr 1 <;> omega

-- === [Z4-BLOCK 5.2 END] ===

-- === [Z4-BLOCK 5.3 START: Итоговый критерий выхода из su(2^n - 2) в u(2^n - 2)] ===

/-- Итоговая связка: для любого ненулевого симметрического дефекта `S`
    оператор `i • S²` лежит в `u(2^n - 2)` и имеет строго положительный мнимый след
    (тем самым выводя систему из `su(2^n - 2)` в полную унитарную алгебру `u(2^n - 2)`). -/
theorem smulI_sq_in_u_and_nonzero_im_trace {n : Nat} {S : WorkMat n}
    (hsymm : ∀ i j : WorkIdx n, S j i = S i j)
    (htr : 0 < workTrace (matMul S S)) :
    IsSkewHermitian (smulI (matMul S S)) ∧ 0 < (cworkTrace (smulI (matMul S S))).im := by
  refine ⟨smulI_isSkewHermitian_of_symm (matMul_sym_is_sym hsymm), ?_⟩
  rw [cworkTrace_smulI_im]
  exact htr

-- === [Z4-BLOCK 5.3 END] ===

-- === [Z4-BLOCK 5.3 START: Итоговый критерий выхода из su(2^n - 2) в u(2^n - 2)] ===

/-- Симметризация любой рабочей матрицы `M + Mᵀ` симметрична по определению. -/
theorem symm_add_transpose {n : Nat} (M : WorkMat n) (i j : WorkIdx n) :
    (fun p q => M p q + M q p) j i = (fun p q => M p q + M q p) i j :=
  Int.add_comm (M j i) (M i j)

/-- Итоговая связка: для любого ненулевого симметрического дефекта `S`
    оператор `i • S²` лежит в `u(2^n - 2)` и имеет строго положительный мнимый след
    (тем самым выводя систему из `su(2^n - 2)` в полную унитарную алгебру `u(2^n - 2)`). -/
theorem smulI_sq_in_u_and_nonzero_im_trace {n : Nat} {S : WorkMat n}
    (hsymm : ∀ i j : WorkIdx n, S j i = S i j)
    (htr : 0 < workTrace (matMul S S)) :
    IsSkewHermitian (smulI (matMul S S)) ∧ 0 < (cworkTrace (smulI (matMul S S))).im := by
  refine ⟨smulI_isSkewHermitian_of_symm (matMul_sym_is_sym hsymm), ?_⟩
  rw [cworkTrace_smulI_im]
  exact htr

/-- Прямое применение к симметрическому дефекту `S_M = M + Mᵀ` любого коммутатора `M`
    (включая свидетель пробоя `C2` при `n ≥ 4`). -/
theorem smulI_defect_sq_in_u_of_trace_pos {n : Nat} (M : WorkMat n)
    (htr : 0 < workTrace (matMul (fun p q => M p q + M q p) (fun p q => M p q + M q p))) :
    IsSkewHermitian (smulI (matMul (fun p q => M p q + M q p) (fun p q => M p q + M q p))) ∧
    0 < (cworkTrace (smulI (matMul (fun p q => M p q + M q p) (fun p q => M p q + M q p)))).im :=
  smulI_sq_in_u_and_nonzero_im_trace (symm_add_transpose M) htr

-- === [Z4-BLOCK 5.3 END] ===

end CliffordOdd.Z4Transition
