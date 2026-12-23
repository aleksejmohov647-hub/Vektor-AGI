/-!
# SlGeneration: Автономный модуль порождения полного базиса `sl(W_n)` на чистом `Init`
-/

namespace CliffordOdd.SlGeneration

abbrev Mat (m : Nat) := Fin m → Fin m → Int

def matAdd {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j + B i j
def matSub {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j - B i j
def matSmul {m : Nat} (c : Int) (A : Mat m) : Mat m := fun i j => c * A i j
def matTrans {m : Nat} (A : Mat m) : Mat m := fun i j => A j i

def matMul {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => Fin.foldl m (fun acc k => acc + A i k * B k j) 0

def matComm {m : Nat} (A B : Mat m) : Mat m :=
  matSub (matMul A B) (matMul B A)

/-- Элементарная матричная единица `E_{u,v}`. -/
def elemE {m : Nat} (u v : Fin m) : Mat m :=
  fun i j => if i = u ∧ j = v then 1 else 0

/-- Элементарная симметрическая матрица `S_{u,v} = E_{u,v} + E_{v,u}`. -/
def elemSym {m : Nat} (u v : Fin m) : Mat m :=
  matAdd (elemE u v) (elemE v u)

/-- Элементарная кососимметрическая матрица `A_{u,v} = E_{u,v} - E_{v,u}` (`∈ so(m)`). -/
def elemSkew {m : Nat} (u v : Fin m) : Mat m :=
  matSub (elemE u v) (elemE v u)

/-- Картановская диагональ `H_{u,v} = E_{u,u} - E_{v,v}` (`∈ sl(m)`). -/
def elemCartan {m : Nat} (u v : Fin m) : Mat m :=
  matSub (elemE u u) (elemE v v)

/-! ### Базовые свёртки и билинейность `matMul` на чистом `Init` -/

theorem foldl_zero (m : Nat) (f : Fin m → Int) (hz : ∀ k : Fin m, f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 = 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), hz ⟨d, hl⟩, Int.zero_add]
  exact gen m (Nat.le_refl m)

theorem foldl_single (m : Nat) (f : Fin m → Int) (k₀ : Fin m)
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

theorem foldl_add (m : Nat) (f g : Fin m → Int) :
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

theorem foldl_sub (m : Nat) (f g : Fin m → Int) :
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


theorem matMul_add_left {m : Nat} (A B C : Mat m) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  dsimp only [matMul, matAdd]
  have hfn : (fun acc k => acc + (A i k + B i k) * C k j) =
      (fun acc k => acc + (A i k * C k j + B i k * C k j)) := by
    funext acc k; rw [Int.add_mul]
  rw [hfn, foldl_add]

theorem matMul_sub_left {m : Nat} (A B C : Mat m) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  dsimp only [matMul, matSub]
  have hfn : (fun acc k => acc + (A i k - B i k) * C k j) =
      (fun acc k => acc + (A i k * C k j - B i k * C k j)) := by
    funext acc k; rw [Int.sub_mul]
  rw [hfn, foldl_sub]

theorem matMul_add_right {m : Nat} (A B C : Mat m) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  dsimp only [matMul, matAdd]
  have hfn : (fun acc k => acc + A i k * (B k j + C k j)) =
      (fun acc k => acc + (A i k * B k j + A i k * C k j)) := by
    funext acc k; rw [Int.mul_add]
  rw [hfn, foldl_add]

theorem matMul_sub_right {m : Nat} (A B C : Mat m) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  dsimp only [matMul, matSub]
  have hfn : (fun acc k => acc + A i k * (B k j - C k j)) =
      (fun acc k => acc + (A i k * B k j - A i k * C k j)) := by
    funext acc k; rw [Int.mul_sub]
  rw [hfn, foldl_sub]

/-! ### Умножение с матричной единицей `E_{u,v}` -/

theorem matMul_elemE_left {m : Nat} (u v : Fin m) (B : Mat m) (i j : Fin m) :
    matMul (elemE u v) B i j = if i = u then B v j else 0 := by
  dsimp only [matMul, elemE]
  by_cases hiu : i = u
  · rw [ite_eq_left hiu]
    rw [foldl_single m (fun k => (if i = u ∧ k = v then (1 : Int) else 0) * B k j) v]
    · rw [ite_eq_left ⟨hiu, rfl⟩, Int.one_mul]
    · intro k hkv
      rw [ite_eq_right (fun h => hkv h.2), Int.zero_mul]
  · rw [ite_eq_right hiu]
    apply foldl_zero; intro k
    rw [ite_eq_right (fun h => hiu h.1), Int.zero_mul]

theorem matMul_elemE_right {m : Nat} (A : Mat m) (u v : Fin m) (i j : Fin m) :
    matMul A (elemE u v) i j = if j = v then A i u else 0 := by
  dsimp only [matMul, elemE]
  by_cases hjv : j = v
  · rw [ite_eq_left hjv]
    rw [foldl_single m (fun k => A i k * (if k = u ∧ j = v then (1 : Int) else 0)) u]
    · rw [ite_eq_left ⟨rfl, hjv⟩, Int.mul_one]
    · intro k hku
      rw [ite_eq_right (fun h => hku h.1), Int.mul_zero]
  · rw [ite_eq_right hjv]
    apply foldl_zero; intro k
    rw [ite_eq_right (fun h => hjv h.2), Int.mul_zero]

/-! ### Часть 2 (Блок 2а): Скалярная линейность коммутатора и картановская диагональ -/

theorem matMul_smul_left {m : Nat} (c : Int) (A B : Mat m) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j
  dsimp only [matMul, matSmul]
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (c * A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) *
          B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 =
      c * Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
          B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
    intro lim; induction lim with
    | zero => intro _; dsimp only [Fin.foldl]; rw [Int.mul_zero]
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), Int.mul_add, Int.mul_assoc]
  exact gen m (Nat.le_refl m)

theorem matComm_smul_left {m : Nat} (c : Int) (A B : Mat m) :
    matComm (matSmul c A) B = matSmul c (matComm A B) := by
  have hR : matMul B (matSmul c A) = matSmul c (matMul B A) := by
    funext i j
    dsimp only [matMul, matSmul]
    have gen : ∀ (lim : Nat) (hl : lim ≤ m),
        Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + B i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
            (c * A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j)) 0 =
        c * Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + B i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
            A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
      intro lim; induction lim with
      | zero => intro _; dsimp only [Fin.foldl]; rw [Int.mul_zero]
      | succ d ih =>
        intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hl), Int.mul_add]
        have hswap : B i ⟨d, hl⟩ * (c * A ⟨d, hl⟩ j) = c * (B i ⟨d, hl⟩ * A ⟨d, hl⟩ j) := by
          ac_rfl
        rw [hswap]
    exact gen m (Nat.le_refl m)
  funext i j
  dsimp only [matComm]
  rw [matMul_smul_left, hR]
  dsimp only [matSub, matSmul]
  rw [Int.mul_sub]

private theorem matMul_elemE_elemE {m : Nat} (a b c d i j : Fin m) :
    matMul (elemE a b) (elemE c d) i j =
      if b = c then (if i = a ∧ j = d then 1 else 0) else 0 := by
  rw [matMul_elemE_left]
  by_cases hia : i = a
  · rw [ite_eq_left hia]
    dsimp only [elemE]
    by_cases hbc : b = c
    · rw [ite_eq_left hbc]
      by_cases hjd : j = d
      · rw [ite_eq_left ⟨hbc, hjd⟩, ite_eq_left ⟨hia, hjd⟩]
      · rw [ite_eq_right (fun h => hjd h.2), ite_eq_right (fun h => hjd h.2)]
    · rw [ite_eq_right hbc, ite_eq_right (fun h => hbc h.1)]
  · rw [ite_eq_right hia]
    by_cases hbc : b = c
    · rw [ite_eq_left hbc, ite_eq_right (fun h => hia h.1)]
    · rw [ite_eq_right hbc]

/-- **Лемма 1 (Картановская диагональ):** `[S_{u,v}, A_{u,v}] = 2 H_{v,u}` при `u ≠ v`. -/
theorem comm_elemSym_elemSkew_eq_cartan {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemSym u v) (elemSkew u v) = matSmul 2 (elemCartan v u) := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left, matMul_sub_right, matMul_sub_right,
      matMul_sub_left, matMul_add_right, matMul_add_right]
  funext i j
  dsimp only [matAdd, matSub, matSmul, elemCartan]
  rw [matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE]

  dsimp only [elemE]
  by_cases h1 : i = u ∧ j = u
  · by_cases h2 : i = v ∧ j = v
    · exact absurd (h1.1.symm.trans h2.1) huv
    · repeat' split
      all_goals first
        | contradiction
        | exact absurd ‹v = u› (Ne.symm huv)
        | exact absurd ‹u = v› huv
        | decide
  · by_cases h2 : i = v ∧ j = v
    · repeat' split
      all_goals first
        | contradiction
        | exact absurd ‹v = u› (Ne.symm huv)
        | exact absurd ‹u = v› huv
        | decide
    · repeat' split
      all_goals first
        | contradiction
        | exact absurd ‹v = u› (Ne.symm huv)
        | exact absurd ‹u = v› huv
        | decide

/-! ### Часть 2 (Блок 2б): Перенос корня и полная генерация базиса `sl(m)` -/

theorem elemSym_symm {m : Nat} (u v : Fin m) : elemSym u v = elemSym v u := by
  funext i j; dsimp only [elemSym, matAdd]; exact Int.add_comm _ _

/-- **Лемма 2 (Перенос корня по графу индексов):** `[S_{u,v}, A_{v,w}] = S_{u,w}` для попарно различных `u, v, w`. -/
theorem comm_elemSym_elemSkew_transport {m : Nat} (u v w : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    matComm (elemSym u v) (elemSkew v w) = elemSym u w := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left, matMul_sub_right, matMul_sub_right,
      matMul_sub_left, matMul_add_right, matMul_add_right]
  funext i j
  dsimp only [matAdd, matSub]
  rw [matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE,
      matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE]
  dsimp only [elemE]
  by_cases h1 : i = u ∧ j = w
  · by_cases h2 : i = w ∧ j = u
    · exact absurd (h1.1.symm.trans h2.1) huw
    · repeat' split
      all_goals first
        | contradiction
        | exact absurd ‹u = v› huv
        | exact absurd ‹v = u› (Ne.symm huv)
        | exact absurd ‹u = w› huw
        | exact absurd ‹w = u› (Ne.symm huw)
        | exact absurd ‹v = w› hvw
        | exact absurd ‹w = v› (Ne.symm hvw)
        | decide
  · by_cases h2 : i = w ∧ j = u
    · repeat' split
      all_goals first
        | contradiction
        | exact absurd ‹u = v› huv
        | exact absurd ‹v = u› (Ne.symm huv)
        | exact absurd ‹u = w› huw
        | exact absurd ‹w = u› (Ne.symm huw)
        | exact absurd ‹v = w› hvw
        | exact absurd ‹w = v› (Ne.symm hvw)
        | decide
    · repeat' split
      all_goals first
        | contradiction
        | exact absurd ‹u = v› huv
        | exact absurd ‹v = u› (Ne.symm huv)
        | exact absurd ‹u = w› huw
        | exact absurd ‹w = u› (Ne.symm huw)
        | exact absurd ‹v = w› hvw
        | exact absurd ‹w = v› (Ne.symm hvw)
        | decide

/-- **Индуктивное замыкание алгебры Ли**, порождённой множеством кососимметрических матриц `so(m)`
    и начальным симметрическим дефектом `c • S_{u₀, v₀}`. -/
inductive InDefectLieSpan {m : Nat} (c : Int) (u₀ v₀ : Fin m) : Mat m → Prop where
  | defect : InDefectLieSpan c u₀ v₀ (matSmul c (elemSym u₀ v₀))
  | skew (a b : Fin m) : InDefectLieSpan c u₀ v₀ (elemSkew a b)
  | comm {X Y : Mat m} :
      InDefectLieSpan c u₀ v₀ X → InDefectLieSpan c u₀ v₀ Y →
      InDefectLieSpan c u₀ v₀ (matComm X Y)

/-- **Теорема 1 (Порождение всех симметрических корней `c • S_{x, y}`):**
    Из одного ненулевого симметрического дефекта `c • S_{u₀, v₀}` (`u₀ ≠ v₀`)
    порождается `c • S_{x, y}` для **любой** пары `x ≠ y`. -/
theorem all_elemSym_in_span {m : Nat} (c : Int) (u₀ v₀ x y : Fin m)
    (h0 : u₀ ≠ v₀) (hxy : x ≠ y) :
    InDefectLieSpan c u₀ v₀ (matSmul c (elemSym x y)) := by
  have step_second : ∀ (a b z : Fin m), a ≠ b → a ≠ z →
      InDefectLieSpan c u₀ v₀ (matSmul c (elemSym a b)) →
      InDefectLieSpan c u₀ v₀ (matSmul c (elemSym a z)) := by
    intro a b z hab haz hS
    by_cases hbz : b = z
    · rw [← hbz]; exact hS
    · have htr := comm_elemSym_elemSkew_transport a b z hab haz hbz
      have hcomm := InDefectLieSpan.comm hS (InDefectLieSpan.skew b z)
      rw [matComm_smul_left, htr] at hcomm
      exact hcomm
  have step_any : ∀ (a b p q : Fin m), a ≠ b → p ≠ q →
      InDefectLieSpan c u₀ v₀ (matSmul c (elemSym a b)) →
      InDefectLieSpan c u₀ v₀ (matSmul c (elemSym p q)) := by
    intro a b p q hab hpq hS
    by_cases hap : a = p
    · rw [← hap]; exact step_second a b q hab (fun h => hpq (hap.symm.trans h)) hS
    · by_cases haq : a = q
      · have h_ap : InDefectLieSpan c u₀ v₀ (matSmul c (elemSym a p)) :=
          step_second a b p hab hap hS
        have h_pa : InDefectLieSpan c u₀ v₀ (matSmul c (elemSym p a)) := by
          rw [elemSym_symm]; exact h_ap
        rw [← haq]; exact h_pa
      · have h_aq : InDefectLieSpan c u₀ v₀ (matSmul c (elemSym a q)) :=
          step_second a b q hab haq hS
        have h_qa : InDefectLieSpan c u₀ v₀ (matSmul c (elemSym q a)) := by
          rw [elemSym_symm]; exact h_aq
        have h_qp : InDefectLieSpan c u₀ v₀ (matSmul c (elemSym q p)) :=
          step_second q a p (Ne.symm haq) (Ne.symm hpq) h_qa
        rw [elemSym_symm]; exact h_qp
  exact step_any u₀ v₀ x y h0 hxy InDefectLieSpan.defect

/-- **Теорема 2 (Порождение всего картановского подтора `2c • H_{y, x}`):**
    Для любой пары индексов `x ≠ y` картановская диагональ `2c • (E_{y,y} - E_{x,x})`
    лежит в алгебре Ли, порождённой `so(m)` и единственным дефектом `c • S_{u₀, v₀}`. -/
theorem all_elemCartan_in_span {m : Nat} (c : Int) (u₀ v₀ x y : Fin m)
    (h0 : u₀ ≠ v₀) (hxy : x ≠ y) :
    InDefectLieSpan c u₀ v₀ (matSmul (2 * c) (elemCartan y x)) := by
  have hS := all_elemSym_in_span c u₀ v₀ x y h0 hxy
  have hcomm := InDefectLieSpan.comm hS (InDefectLieSpan.skew x y)
  rw [matComm_smul_left, comm_elemSym_elemSkew_eq_cartan x y hxy] at hcomm
  have hsmul : matSmul c (matSmul 2 (elemCartan y x)) = matSmul (2 * c) (elemCartan y x) := by
    funext i j; dsimp only [matSmul]; ac_rfl
  rw [hsmul] at hcomm
  exact hcomm

/-! ### Часть 3 (Блок 3.1): Базовые леммы линейности и коммутатора с `elemSkew` -/

/-- Универсальный коммутатор базисной единицы `E_{a,b}` с кососимметрическим генератором `A_{c,d}`. -/
theorem comm_elemE_elemSkew {m : Nat} (a b c d : Fin m) :
    matComm (elemE a b) (elemSkew c d) =
      matSub
        (matSub (if b = c then elemE a d else fun _ _ => (0 : Int))
                (if b = d then elemE a c else fun _ _ => (0 : Int)))
        (matSub (if d = a then elemE c b else fun _ _ => (0 : Int))
                (if c = a then elemE d b else fun _ _ => (0 : Int))) := by
  dsimp only [matComm, elemSkew]
  rw [matMul_sub_right, matMul_sub_left]
  funext i j
  dsimp only [matSub]
  rw [matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE]
  by_cases hbc : b = c
  · rw [ite_eq_left hbc]
    repeat' split
    all_goals (try dsimp only [elemE]; repeat' split)
    all_goals first | contradiction | omega
  · rw [ite_eq_right hbc]
    repeat' split
    all_goals (try dsimp only [elemE]; repeat' split)
    all_goals first | contradiction | omega

private theorem matComm_add_left {m : Nat} (A B C : Mat m) :
    matComm (matAdd A B) C = matAdd (matComm A C) (matComm B C) := by
  funext i j
  dsimp only [matComm]
  rw [matMul_add_left, matMul_add_right]
  dsimp only [matAdd, matSub]
  omega

private theorem matComm_elemSkew_apply {m : Nat} (X : Mat m) (a b r c : Fin m) :
    matComm X (elemSkew a b) r c =
      (if c = b then X r a else 0) - (if c = a then X r b else 0) -
      ((if r = a then X b c else 0) - (if r = b then X a c else 0)) := by
  dsimp only [matComm, elemSkew]
  rw [matMul_sub_right, matMul_sub_left]
  dsimp only [matSub]
  rw [matMul_elemE_right, matMul_elemE_right, matMul_elemE_left, matMul_elemE_left]

theorem extract_step1_K2_rw {m : Nat} (M : Mat m) (u v w w' c : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (hM_uw' : M u w' = 0) :
    matComm (matComm M (elemSkew u w)) (elemSkew v w') w c =
      matAdd (matSmul (M u v) (elemE w w')) (matSmul (M v u) (elemE w' w)) w c := by
  have hvu := huv.symm; have hwu := huw.symm; have hw'u := huw'.symm
  have hwv := hvw.symm; have hw'v := hvw'.symm; have hw'w := hww'.symm
  rw [matComm_elemSkew_apply, matComm_elemSkew_apply, matComm_elemSkew_apply,
      matComm_elemSkew_apply, matComm_elemSkew_apply]
  dsimp only [matAdd, matSmul, elemE]
  by_cases hcw' : c = w'
  · subst hcw'; simp [*]
  by_cases hcv : c = v
  · subst hcv; simp [*]
  by_cases hcu : c = u
  · subst hcu; simp [*]
  by_cases hcw : c = w
  · subst hcw; simp [*]
  simp [*]

theorem extract_step1_K2_rw' {m : Nat} (M : Mat m) (u v w w' c : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (hM_vw : M v w = 0) :
    matComm (matComm M (elemSkew u w)) (elemSkew v w') w' c =
      matAdd (matSmul (M u v) (elemE w w')) (matSmul (M v u) (elemE w' w)) w' c := by
  have hvu := huv.symm; have hwu := huw.symm; have hw'u := huw'.symm
  have hwv := hvw.symm; have hw'v := hvw'.symm; have hw'w := hww'.symm
  rw [matComm_elemSkew_apply, matComm_elemSkew_apply, matComm_elemSkew_apply,
      matComm_elemSkew_apply, matComm_elemSkew_apply]
  dsimp only [matAdd, matSmul, elemE]
  by_cases hcw : c = w
  · subst hcw; simp [*]
  by_cases hcw' : c = w'
  · subst hcw'; simp [*]
  by_cases hcv : c = v
  · subst hcv; simp [*]
  by_cases hcu : c = u
  · subst hcu; simp [*]
  simp [*]

-- === [SL-BLOCK 1 START: Глобальные алгебраические леммы выделения elemSym] ===

/-- Вспомогательная лемма: вычитание нулевой матрицы справа не меняет матрицу. -/
private theorem matSub_zero_right {m : Nat} (A : Mat m) :
    matSub A (fun _ _ => (0 : Int)) = A := by
  funext i j; dsimp only [matSub]; exact Int.sub_zero (A i j)

/-- Глобальный коммутатор `[E_{w, w'}, A_{w', z}] = E_{w, z}` для попарно различных `w, w', z`. -/
theorem comm_elemE_elemSkew_left {m : Nat} (w w' z : Fin m)
    (hww' : w ≠ w') (hwz : w ≠ z) (hw'z : w' ≠ z) :
    matComm (elemE w w') (elemSkew w' z) = elemE w z := by
  rw [comm_elemE_elemSkew w w' w' z,
      ite_eq_left rfl,
      ite_eq_right hw'z,
      ite_eq_right (Ne.symm hwz),
      ite_eq_right (Ne.symm hww'),
      matSub_zero_right, matSub_zero_right, matSub_zero_right]

/-- Глобальный коммутатор `[E_{w', w}, A_{w', z}] = E_{z, w}` для попарно различных `w, w', z`. -/
theorem comm_elemE_elemSkew_right {m : Nat} (w w' z : Fin m)
    (hww' : w ≠ w') (hwz : w ≠ z) (hw'z : w' ≠ z) :
    matComm (elemE w' w) (elemSkew w' z) = elemE z w := by
  rw [comm_elemE_elemSkew w' w w' z,
      ite_eq_right hww',
      ite_eq_right hwz,
      ite_eq_right (Ne.symm hw'z),
      ite_eq_left rfl]
  funext i j; dsimp only [matSub]; omega

/-- **Глобальное перенесение симметрического блока** `[α • E_{w, w'} + α • E_{w', w}, A_{w', z}] = α • elemSym w z`. -/
theorem transport_symBlock_global {m : Nat} (α : Int) (w w' z : Fin m)
    (hww' : w ≠ w') (hwz : w ≠ z) (hw'z : w' ≠ z) :
    matComm (matAdd (matSmul α (elemE w w')) (matSmul α (elemE w' w))) (elemSkew w' z) =
      matSmul α (elemSym w z) := by
  rw [matComm_add_left, matComm_smul_left, matComm_smul_left,
      comm_elemE_elemSkew_left w w' z hww' hwz hw'z,
      comm_elemE_elemSkew_right w w' z hww' hwz hw'z]
  funext i j; dsimp only [matAdd, matSmul, elemSym]; exact (Int.mul_add α (elemE w z i j) (elemE z w i j)).symm

-- === [SL-BLOCK 1 END] ===

-- === [SL-BLOCK 2 START: Линейность скобки и выделение чистой единицы 2 E_{x,y}] ===

/-- Антикоммутативность матричной скобки Ли: `[B, A] = - [A, B]`. -/
theorem matComm_anticomm {m : Nat} (A B : Mat m) :
    matComm B A = matSmul (-1) (matComm A B) := by
  funext i j; dsimp only [matComm, matSub, matSmul]; omega

/-- Линейность матричной скобки Ли по правому аргументу: `[A, c • B] = c • [A, B]`. -/
theorem matComm_smul_right {m : Nat} (c : Int) (A B : Mat m) :
    matComm A (matSmul c B) = matSmul c (matComm A B) := by
  rw [matComm_anticomm (matSmul c B) A]
  rw [matComm_smul_left c B A]
  rw [matComm_anticomm B A]
  funext i j; dsimp only [matSmul]
  simp only [Int.neg_mul, Int.mul_neg, Int.one_mul]
 

/-- Тождество выделения чистой матричной единицы: `S_{x, y} + A_{x, y} = 2 • E_{x, y}`. -/
theorem elemSym_add_elemSkew_eq_two_elemE {m : Nat} (x y : Fin m) :
    matAdd (elemSym x y) (elemSkew x y) = matSmul 2 (elemE x y) := by
  funext i j
  dsimp only [matAdd, matSub, elemSym, elemSkew, matSmul]
  omega

/-- Двойственное тождество для транспонированной единицы: `S_{x, y} - A_{x, y} = 2 • E_{y, x}`. -/
theorem elemSym_sub_elemSkew_eq_two_elemE {m : Nat} (x y : Fin m) :
    matSub (elemSym x y) (elemSkew x y) = matSmul 2 (elemE y x) := by
  funext i j
  dsimp only [matAdd, matSub, elemSym, elemSkew, matSmul]
  omega

-- === [SL-BLOCK 2 END] ===

-- === [SL-BLOCK 3 START: Сборка леммы extract_step1_K2] ===

/-- Первый шаг редукции `K_2 = [[M, A_{u,w}], A_{v,w'}]`: выделение чистого `2×2` блока
    `M_{u,v} • E_{w,w'} + M_{v,u} • E_{w',w}` по всей матрице `m × m`. -/
theorem extract_step1_K2 {m : Nat} (M : Mat m) (u v w w' : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (hM_row_w : ∀ k : Fin m, M w k = 0)
    (hM_col_w : ∀ k : Fin m, M k w = 0)
    (hM_row_w' : ∀ k : Fin m, M w' k = 0)
    (hM_col_w' : ∀ k : Fin m, M k w' = 0) :
    matComm (matComm M (elemSkew u w)) (elemSkew v w') =
      matAdd (matSmul (M u v) (elemE w w')) (matSmul (M v u) (elemE w' w)) := by
  funext r c
  by_cases hrw : r = w
  · rw [hrw]
    exact extract_step1_K2_rw M u v w w' c huv huw huw' hvw hvw' hww' (hM_col_w' u)
  by_cases hrw' : r = w'
  · rw [hrw']
    exact extract_step1_K2_rw' M u v w w' c huv huw huw' hvw hvw' hww' (hM_col_w v)
  have hvu := huv.symm; have hwu := huw.symm; have hw'u := huw'.symm
  have hwv := hvw.symm; have hw'v := hvw'.symm; have hw'w := hww'.symm
  rw [matComm_elemSkew_apply, matComm_elemSkew_apply, matComm_elemSkew_apply,
      matComm_elemSkew_apply, matComm_elemSkew_apply]
  dsimp only [matAdd, matSmul, elemE]
  simp [*]

-- === [SL-BLOCK 3 END] ===

-- === [SL-BLOCK 4.1 START: След матрицы, единичный оператор и линейность] ===

/-- Единичная матрица `I_m`. -/
def matId (m : Nat) : Mat m :=
  fun i j => if i = j then 1 else 0

/-- След целочисленной матрицы `m × m`. -/
def matTrace {m : Nat} (A : Mat m) : Int :=
  Fin.foldl m (fun acc k => acc + A k k) 0

theorem matTrace_id (m : Nat) :
    matTrace (matId m) = (m : Int) := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + matId m ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 = (lim : Int) := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      have hdiag : matId m ⟨d, hl⟩ ⟨d, hl⟩ = 1 := ite_eq_left rfl
      rw [hdiag]; omega
  exact gen m (Nat.le_refl m)

theorem matTrace_trans {m : Nat} (A : Mat m) :
    matTrace (matTrans A) = matTrace A := rfl

theorem matTrace_add {m : Nat} (A B : Mat m) :
    matTrace (matAdd A B) = matTrace A + matTrace B :=
  foldl_add m (fun k => A k k) (fun k => B k k)

theorem matTrace_sub {m : Nat} (A B : Mat m) :
    matTrace (matSub A B) = matTrace A - matTrace B :=
  foldl_sub m (fun k => A k k) (fun k => B k k)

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
      intro hl
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      exact (Int.mul_add c _ _).symm
  exact gen m (Nat.le_refl m)

-- === [SL-BLOCK 4.1 END] ===

-- === [SL-BLOCK 4.2 START: Перестановка двойной свёртки, tr(AB) = tr(BA) и tr([A, B]) = 0] ===

private theorem foldl_comm_2d (m : Nat) (f : Fin m → Fin m → Int) :
    Fin.foldl m (fun acc i => acc + Fin.foldl m (fun acc₂ j => acc₂ + f i j) 0) 0 =
      Fin.foldl m (fun acc j => acc + Fin.foldl m (fun acc₁ i => acc₁ + f i j) 0) 0 := by
  have step_inner : ∀ (limJ : Nat) (hlJ : limJ ≤ m) (g : Fin m → Int),
      Fin.foldl m (fun acc i => acc + (Fin.foldl limJ (fun acc₂ (j : Fin limJ) =>
        acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0 + g i)) 0 =
      Fin.foldl m (fun acc i => acc + Fin.foldl limJ (fun acc₂ (j : Fin limJ) =>
        acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0) 0 +
      Fin.foldl m (fun acc i => acc + g i) 0 := by
    intro limJ hlJ g
    exact foldl_add m _ _
  have gen : ∀ (limJ : Nat) (hlJ : limJ ≤ m),
      Fin.foldl m (fun acc i => acc + Fin.foldl limJ (fun acc₂ (j : Fin limJ) =>
        acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0) 0 =
      Fin.foldl limJ (fun acc (j : Fin limJ) =>
        acc + Fin.foldl m (fun acc₁ i => acc₁ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0) 0 := by
    intro limJ; induction limJ with
    | zero =>
      intro _
      exact foldl_zero m (fun _ => 0) (fun _ => rfl)
    | succ d ih =>
      intro hlJ
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      have hbody : (fun acc i => acc + Fin.foldl (d + 1) (fun acc₂ (j : Fin (d + 1)) =>
          acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlJ⟩) 0) =
        (fun acc i => acc + (Fin.foldl d (fun acc₂ (j : Fin d) =>
          acc₂ + f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hlJ)⟩) 0 +
          f i ⟨d, hlJ⟩)) := by
        funext acc i
        rw [Fin.foldl_succ_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [hbody, step_inner d (Nat.le_of_succ_le hlJ) (fun i => f i ⟨d, hlJ⟩),
          ih (Nat.le_of_succ_le hlJ)]
  exact gen m (Nat.le_refl m)

/-- Циклическая инвариантность следа произведения матриц: `tr(A * B) = tr(B * A)`. -/
theorem matTrace_mul_comm {m : Nat} (A B : Mat m) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  dsimp only [matTrace, matMul]
  rw [foldl_comm_2d m (fun i k => A i k * B k i)]
  have hfn : (fun acc k => acc + Fin.foldl m (fun acc₁ i => acc₁ + A i k * B k i) 0) =
      (fun acc k => acc + Fin.foldl m (fun acc₁ i => acc₁ + B k i * A i k) 0) := by
    funext acc k
    have hinner : (fun acc₁ i => acc₁ + A i k * B k i) = (fun acc₁ i => acc₁ + B k i * A i k) := by
      funext acc₁ i; rw [Int.mul_comm]
    rw [hinner]
  rw [hfn]

/-- **Фундаментальное тождество следа коммутатора:** `tr([A, B]) = 0` для любых матриц `A, B`. -/
theorem matTrace_comm_zero {m : Nat} (A B : Mat m) :
    matTrace (matComm A B) = 0 := by
  dsimp only [matComm]
  rw [matTrace_sub, matTrace_mul_comm A B, Int.sub_self]

-- === [SL-BLOCK 4.2 END] ===

-- === [SL-BLOCK 4.3 START: Инвариант нулевого следа, отделение центра и сертификат sl(m)] ===

/-- Симметрический генератор `S_{u,v}` (`u ≠ v`) имеет нулевой след. -/
theorem trace_elemSym_zero {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matTrace (elemSym u v) = 0 := by
  apply foldl_zero; intro k
  dsimp only [elemSym, matAdd, elemE]
  by_cases hku : k = u
  · rw [ite_eq_right (fun h => huv (hku.symm.trans h.2)),
        ite_eq_right (fun h => huv (hku.symm.trans h.1))]; rfl
  · rw [ite_eq_right (fun h => hku h.1), ite_eq_right (fun h => hku h.2)]; rfl

/-- Кососимметрический генератор `A_{a,b}` имеет нулевой след. -/
theorem trace_elemSkew_zero {m : Nat} (a b : Fin m) :
    matTrace (elemSkew a b) = 0 := by
  apply foldl_zero; intro k
  dsimp only [elemSkew, matSub, elemE]
  by_cases hka : k = a
  · by_cases hkb : k = b
    · rw [ite_eq_left ⟨hka, hkb⟩, ite_eq_left ⟨hkb, hka⟩]; rfl
    · rw [ite_eq_right (fun h => hkb h.2), ite_eq_right (fun h => hkb h.1)]; rfl
  · rw [ite_eq_right (fun h => hka h.1), ite_eq_right (fun h => hka h.2)]; rfl

/-- **Инвариант бесследовости:** любая матрица из `InDefectLieSpan c u₀ v₀` (`u₀ ≠ v₀`)
    имеет нулевой след (`∈ sl(m)`). -/
theorem trace_zero_of_in_span {m : Nat} (c : Int) (u₀ v₀ : Fin m) (h0 : u₀ ≠ v₀)
    {X : Mat m} (hX : InDefectLieSpan c u₀ v₀ X) :
    matTrace X = 0 := by
  induction hX with
  | defect => rw [matTrace_smul, trace_elemSym_zero u₀ v₀ h0, Int.mul_zero]
  | skew a b => exact trace_elemSkew_zero a b
  | comm _ _ => exact matTrace_comm_zero _ _

/-- **Отделение центра `gl(m)`:** при `m > 0` единичная матрица `I_m` не лежит в `InDefectLieSpan`
    (скачок ранга замыкается строго внутри бесследовой алгебры `sl(m)`). -/
theorem id_not_in_span {m : Nat} (hm : 0 < m) (c : Int) (u₀ v₀ : Fin m) (h0 : u₀ ≠ v₀) :
    ¬ InDefectLieSpan c u₀ v₀ (matId m) := by
  intro hid
  have htr0 := trace_zero_of_in_span c u₀ v₀ h0 hid
  rw [matTrace_id m] at htr0
  omega

/-- При `α ≠ 0` масштабированная матричная единица `α • E_{x,y}` строго ненулевая. -/
theorem matSmul_elemE_ne_zero {m : Nat} (α : Int) (hα : α ≠ 0) (x y : Fin m) :
    matSmul α (elemE x y) ≠ (fun _ _ => (0 : Int)) := by
  intro heq
  have hxy := congrFun (congrFun heq x) y
  dsimp only [matSmul, elemE] at hxy
  rw [ite_eq_left ⟨rfl, rfl⟩, Int.mul_one] at hxy
  exact hα hxy

/-- Выделение чистого симметрического корня из симметрического ребра `M u v = M v u`. -/
theorem extract_symRoot_from_equal_entries {m : Nat} (M : Mat m) (u v w w' z : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (hwz : w ≠ z) (hw'z : w' ≠ z)
    (heq : M u v = M v u)
    (hM_row_w : ∀ k : Fin m, M w k = 0)
    (hM_col_w : ∀ k : Fin m, M k w = 0)
    (hM_row_w' : ∀ k : Fin m, M w' k = 0)
    (hM_col_w' : ∀ k : Fin m, M k w' = 0) :
    matComm (matComm (matComm M (elemSkew u w)) (elemSkew v w')) (elemSkew w' z) =
      matSmul (M u v) (elemSym w z) := by
  rw [extract_step1_K2 M u v w w' huv huw huw' hvw hvw' hww' hM_row_w hM_col_w hM_row_w' hM_col_w']
  rw [← heq]
  exact transport_symBlock_global (M u v) w w' z hww' hwz hw'z

/-- Транзитивность порождения `sl(m)` из любого выделенного симметрического корня `c • S_{u₀, v₀}`. -/
theorem span_transitivity_from_root {m : Nat} (c₀ c : Int) (a₀ b₀ u₀ v₀ : Fin m)
    (huv₀ : u₀ ≠ v₀)
    (hroot : InDefectLieSpan c₀ a₀ b₀ (matSmul c (elemSym u₀ v₀))) :
    (∀ x y : Fin m, x ≠ y → InDefectLieSpan c₀ a₀ b₀ (matSmul c (elemSym x y))) ∧
    (∀ x y : Fin m, x ≠ y → InDefectLieSpan c₀ a₀ b₀ (matSmul (2 * c) (elemCartan y x))) := by
  have lift : ∀ {X : Mat m}, InDefectLieSpan c u₀ v₀ X → InDefectLieSpan c₀ a₀ b₀ X := by
    intro X hX
    induction hX with
    | defect => exact hroot
    | skew a b => exact InDefectLieSpan.skew a b
    | comm _ _ ihX ihY => exact InDefectLieSpan.comm ihX ihY
  exact ⟨fun x y hxy => lift (all_elemSym_in_span c u₀ v₀ x y huv₀ hxy),
         fun x y hxy => lift (all_elemCartan_in_span c u₀ v₀ x y huv₀ hxy)⟩

/-- **Итоговая теорема сертификации `sl(m)` из матричного дефекта `M`:**
    1. Порождает все симметрические корни `M_{u,v} • S_{x,y}` и картановские диагонали `2 M_{u,v} • H_{y,x}`;
    2. Гарантирует невырожденность (ненулевой масштаб `2 M_{u,v} ≠ 0` при `M_{u,v} ≠ 0`);
    3. Гарантирует бесследовость (`tr(X) = 0`) всего порождённого замыкания Ли. -/
theorem full_sl_basis_from_matrix_defect {m : Nat} (c₀ : Int) (a₀ b₀ : Fin m) (ha₀b₀ : a₀ ≠ b₀)
    (M : Mat m) (hM : InDefectLieSpan c₀ a₀ b₀ M)
    (u v w w' z : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (hwz : w ≠ z) (hw'z : w' ≠ z)
    (heq : M u v = M v u)
    (hne : M u v ≠ 0)
    (hM_row_w : ∀ k : Fin m, M w k = 0)
    (hM_col_w : ∀ k : Fin m, M k w = 0)
    (hM_row_w' : ∀ k : Fin m, M w' k = 0)
    (hM_col_w' : ∀ k : Fin m, M k w' = 0) :
    (∀ x y : Fin m, x ≠ y → InDefectLieSpan c₀ a₀ b₀ (matSmul (M u v) (elemSym x y))) ∧
    (∀ x y : Fin m, x ≠ y → InDefectLieSpan c₀ a₀ b₀ (matSmul (2 * M u v) (elemCartan y x))) ∧
    (∀ x y : Fin m, x ≠ y → matSmul (2 * M u v) (elemE x y) ≠ (fun _ _ => (0 : Int))) ∧
    (∀ X : Mat m, InDefectLieSpan c₀ a₀ b₀ X → matTrace X = 0) := by
  have h1 := InDefectLieSpan.comm hM (InDefectLieSpan.skew u w)
  have h2 := InDefectLieSpan.comm h1 (InDefectLieSpan.skew v w')
  have h3 := InDefectLieSpan.comm h2 (InDefectLieSpan.skew w' z)
  rw [extract_symRoot_from_equal_entries M u v w w' z huv huw huw' hvw hvw' hww' hwz hw'z
        heq hM_row_w hM_col_w hM_row_w' hM_col_w'] at h3
  have hspan := span_transitivity_from_root c₀ (M u v) a₀ b₀ w z hwz h3
  have h2ne : 2 * M u v ≠ 0 := by omega
  exact ⟨hspan.1, hspan.2,
         fun x y _ => matSmul_elemE_ne_zero (2 * M u v) h2ne x y,
         fun X hX => trace_zero_of_in_span c₀ a₀ b₀ ha₀b₀ hX⟩

-- === [SL-BLOCK 4.3 END] ===

-- === [SL-BLOCK 5.1 START: Подалгебра Ли InDefectLieAlg, транзитивность и базис Шевалле sl(m)] ===

/-- Подалгебра Ли в `sl(m)`, порождённая `so(m)` и симметрическим дефектом `c • S_{u₀, v₀}`:
    замкнута относительно сложения, скалярного умножения на `ℤ` и скобки Ли `[X, Y]`. -/
inductive InDefectLieAlg {m : Nat} (c : Int) (u₀ v₀ : Fin m) : Mat m → Prop where
  | ofSpan {X : Mat m} : InDefectLieSpan c u₀ v₀ X → InDefectLieAlg c u₀ v₀ X
  | add {X Y : Mat m} :
      InDefectLieAlg c u₀ v₀ X → InDefectLieAlg c u₀ v₀ Y →
      InDefectLieAlg c u₀ v₀ (matAdd X Y)
  | smul (k : Int) {X : Mat m} :
      InDefectLieAlg c u₀ v₀ X →
      InDefectLieAlg c u₀ v₀ (matSmul k X)
  | comm {X Y : Mat m} :
      InDefectLieAlg c u₀ v₀ X → InDefectLieAlg c u₀ v₀ Y →
      InDefectLieAlg c u₀ v₀ (matComm X Y)

/-- Замкнутость `InDefectLieAlg` относительно вычитания матриц `X - Y`. -/
theorem InDefectLieAlg.sub {m : Nat} {c : Int} {u₀ v₀ : Fin m} {X Y : Mat m}
    (hX : InDefectLieAlg c u₀ v₀ X) (hY : InDefectLieAlg c u₀ v₀ Y) :
    InDefectLieAlg c u₀ v₀ (matSub X Y) := by
  have heq : matSub X Y = matAdd X (matSmul (-1) Y) := by
    funext i j; dsimp only [matSub, matAdd, matSmul]; omega
  rw [heq]
  exact InDefectLieAlg.add hX (InDefectLieAlg.smul (-1) hY)

/-- Инвариант бесследовости сохраняется на всей подалгебре Ли `InDefectLieAlg` (`∈ sl(m)`). -/
theorem trace_zero_of_in_alg {m : Nat} (c : Int) (u₀ v₀ : Fin m) (h0 : u₀ ≠ v₀)
    {X : Mat m} (hX : InDefectLieAlg c u₀ v₀ X) :
    matTrace X = 0 := by
  induction hX with
  | ofSpan hs => exact trace_zero_of_in_span c u₀ v₀ h0 hs
  | add _ _ ihX ihY => rw [matTrace_add, ihX, ihY, Int.add_zero]
  | smul k _ ihX => rw [matTrace_smul, ihX, Int.mul_zero]
  | comm _ _ => exact matTrace_comm_zero _ _

/-- **Полный базис Шевалле алгебры Ли `sl(m)` над `ℤ[1/2]`:**
    Из единственного дефекта `c • S_{u₀, v₀}` (`u₀ ≠ v₀`) в подалгебре `InDefectLieAlg`
    порождаются все `m(m-1)` корневых единиц `2c • E_{x,y}` (`x ≠ y`) и все
    картановские диагонали `2c • H_{y,x}` (`x ≠ y`). -/
theorem full_chevalley_basis_in_alg {m : Nat} (c : Int) (u₀ v₀ : Fin m) (h0 : u₀ ≠ v₀) :
    (∀ x y : Fin m, x ≠ y → InDefectLieAlg c u₀ v₀ (matSmul (2 * c) (elemE x y))) ∧
    (∀ x y : Fin m, x ≠ y → InDefectLieAlg c u₀ v₀ (matSmul (2 * c) (elemCartan y x))) := by
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
  · have hS := InDefectLieAlg.ofSpan (all_elemSym_in_span c u₀ v₀ x y h0 hxy)
    have hA : InDefectLieAlg c u₀ v₀ (matSmul c (elemSkew x y)) :=
      InDefectLieAlg.smul c (InDefectLieAlg.ofSpan (InDefectLieSpan.skew x y))
    have hsum := InDefectLieAlg.add hS hA
    have heq : matAdd (matSmul c (elemSym x y)) (matSmul c (elemSkew x y)) =
        matSmul (2 * c) (elemE x y) := by
      have h2 := elemSym_add_elemSkew_eq_two_elemE x y
      funext i j
      have hij := congrFun (congrFun h2 i) j
      dsimp only [matAdd, matSmul] at hij ⊢
      rw [← Int.mul_add, hij, ← Int.mul_assoc, Int.mul_comm c 2]
    rw [heq] at hsum
    exact hsum
  · exact InDefectLieAlg.ofSpan (all_elemCartan_in_span c u₀ v₀ x y h0 hxy)

/-- Транзитивность подалгебры Шевалле: перенос полного базиса из выделенного корня `c • S_{u₀, v₀}`. -/
theorem alg_transitivity_from_root {m : Nat} (c₀ c : Int) (a₀ b₀ u₀ v₀ : Fin m)
    (huv₀ : u₀ ≠ v₀)
    (hroot : InDefectLieSpan c₀ a₀ b₀ (matSmul c (elemSym u₀ v₀))) :
    (∀ x y : Fin m, x ≠ y → InDefectLieAlg c₀ a₀ b₀ (matSmul (2 * c) (elemE x y))) ∧
    (∀ x y : Fin m, x ≠ y → InDefectLieAlg c₀ a₀ b₀ (matSmul (2 * c) (elemCartan y x))) := by
  have lift : ∀ {X : Mat m}, InDefectLieAlg c u₀ v₀ X → InDefectLieAlg c₀ a₀ b₀ X := by
    intro X hX
    induction hX with
    | ofSpan hs =>
      induction hs with
      | defect => exact InDefectLieAlg.ofSpan hroot
      | skew a b => exact InDefectLieAlg.ofSpan (InDefectLieSpan.skew a b)
      | comm _ _ ihX ihY => exact InDefectLieAlg.comm ihX ihY
    | add _ _ ihX ihY => exact InDefectLieAlg.add ihX ihY
    | smul k _ ihX => exact InDefectLieAlg.smul k ihX
    | comm _ _ ihX ihY => exact InDefectLieAlg.comm ihX ihY
  have hbase := full_chevalley_basis_in_alg c u₀ v₀ huv₀
  exact ⟨fun x y hxy => lift (hbase.1 x y hxy),
         fun x y hxy => lift (hbase.2 x y hxy)⟩

-- === [SL-BLOCK 5.1 END] ===


-- === [SL-BLOCK 5.2 START: Существование индексов при m ≥ 5 и финальный сертификат Шевалле] ===

/-- **Конструктивное существование свободных вспомогательных индексов при `m ≥ 5`:**
    Для любого `m ≥ 5` (в частности, для проколотого гиперкуба `W_n` при `n ≥ 3`, где `m = 2^n - 2 ≥ 6`)
    и любых `u, v : Fin m` существуют три попарно различных индекса `w, w', z` вне `{u, v}`. -/
theorem exists_free_triple_ge5 {m : Nat} (hm : 5 ≤ m) (u v : Fin m) :
    ∃ (w w' z : Fin m),
      u ≠ w ∧ u ≠ w' ∧ u ≠ z ∧
      v ≠ w ∧ v ≠ w' ∧ v ≠ z ∧
      w ≠ w' ∧ w ≠ z ∧ w' ≠ z := by
  let ok (x : Nat) : Bool := decide (x ≠ u.val ∧ x ≠ v.val)
  let xs := ([0, 1, 2, 3, 4] : List Nat).filter ok
  have hlen : 3 ≤ xs.length := by
    dsimp [xs, List.filter]
    repeat (split <;> simp_all)
    all_goals omega
  have hsub : ∀ x ∈ xs, x < 5 ∧ x ≠ u.val ∧ x ≠ v.val := by
    intro x hx
    simp only [xs, ok, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hx
    rcases hx with ⟨rfl | rfl | rfl | rfl | rfl, hu, hv⟩ <;> exact ⟨by omega, hu, hv⟩
  have hpair : xs.Pairwise (· < ·) := by
    dsimp [xs, List.filter]
    repeat (first
      | exact List.Pairwise.nil
      | apply List.Pairwise.cons
      | split

      | intro y hy; simp at hy; rcases hy with rfl | rfl | rfl | rfl <;> omega)
  match hxs : xs with
  | a :: b :: c :: _ =>
    have ha := hsub a (hxs ▸ List.Mem.head _)
    have hb := hsub b (hxs ▸ List.Mem.tail _ (List.Mem.head _))
    have hc := hsub c (hxs ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    rw [hxs] at hpair
    have hab : a < b := (List.pairwise_cons.mp hpair).1 b (List.Mem.head _)
    have hac : a < c := (List.pairwise_cons.mp hpair).1 c (List.Mem.tail _ (List.Mem.head _))
    have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 c (List.Mem.head _)
    refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro h; have hv := congrArg Fin.val h; dsimp at hv; omega

  | [] | [_] | [_, _] => simp [hxs] at hlen

/-- **Итоговый монолитный сертификат Фазы 2 (`SlGeneration.lean`):**
    Из любой матрицы дефекта `M ∈ InDefectLieSpan c₀ a₀ b₀` с невырожденным симметрическим ребром
    `M u v = M v u ≠ 0` и изолированными вспомогательными индексами `w, w'` в подалгебре Ли
    `InDefectLieAlg c₀ a₀ b₀` порождается **весь канонический базис Шевалле `sl(m)`** над `ℤ[1/2]`
    (все ненулевые корневые единицы `2 M_{u,v} • E_{x,y}` и картановские диагонали `2 M_{u,v} • H_{y,x}`),
    причём весь подмодуль строго бесследов (`tr(X) = 0`) и не содержит центра `I_m`. -/
theorem full_chevalley_from_matrix_defect {m : Nat} (c₀ : Int) (a₀ b₀ : Fin m) (ha₀b₀ : a₀ ≠ b₀)
    (M : Mat m) (hM : InDefectLieSpan c₀ a₀ b₀ M)
    (u v w w' z : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (hwz : w ≠ z) (hw'z : w' ≠ z)
    (heq : M u v = M v u)
    (hne : M u v ≠ 0)
    (hM_row_w : ∀ k : Fin m, M w k = 0)
    (hM_col_w : ∀ k : Fin m, M k w = 0)
    (hM_row_w' : ∀ k : Fin m, M w' k = 0)
    (hM_col_w' : ∀ k : Fin m, M k w' = 0) :
    (∀ x y : Fin m, x ≠ y → InDefectLieAlg c₀ a₀ b₀ (matSmul (2 * M u v) (elemE x y))) ∧
    (∀ x y : Fin m, x ≠ y → InDefectLieAlg c₀ a₀ b₀ (matSmul (2 * M u v) (elemCartan y x))) ∧
    (∀ x y : Fin m, x ≠ y → matSmul (2 * M u v) (elemE x y) ≠ (fun _ _ => (0 : Int))) ∧
    (∀ X : Mat m, InDefectLieAlg c₀ a₀ b₀ X → matTrace X = 0) := by
  have h1 := InDefectLieSpan.comm hM (InDefectLieSpan.skew u w)
  have h2 := InDefectLieSpan.comm h1 (InDefectLieSpan.skew v w')
  have h3 := InDefectLieSpan.comm h2 (InDefectLieSpan.skew w' z)
  rw [extract_symRoot_from_equal_entries M u v w w' z huv huw huw' hvw hvw' hww' hwz hw'z
        heq hM_row_w hM_col_w hM_row_w' hM_col_w'] at h3
  have halg := alg_transitivity_from_root c₀ (M u v) a₀ b₀ w z hwz h3
  have h2ne : 2 * M u v ≠ 0 := by omega
  exact ⟨halg.1, halg.2,
         fun x y _ => matSmul_elemE_ne_zero (2 * M u v) h2ne x y,
         fun X hX => trace_zero_of_in_alg c₀ a₀ b₀ ha₀b₀ hX⟩

-- === [SL-BLOCK 5.2 END] ===

end CliffordOdd.SlGeneration

#print axioms CliffordOdd.SlGeneration.all_elemSym_in_span
#print axioms CliffordOdd.SlGeneration.all_elemCartan_in_span
#print axioms CliffordOdd.SlGeneration.comm_elemE_elemSkew
#print axioms CliffordOdd.SlGeneration.extract_step1_K2
#print axioms CliffordOdd.SlGeneration.matTrace_id
#print axioms CliffordOdd.SlGeneration.matTrace_mul_comm
#print axioms CliffordOdd.SlGeneration.matTrace_comm_zero
#print axioms CliffordOdd.SlGeneration.trace_zero_of_in_span
#print axioms CliffordOdd.SlGeneration.id_not_in_span
#print axioms CliffordOdd.SlGeneration.trace_zero_of_in_alg
#print axioms CliffordOdd.SlGeneration.full_chevalley_basis_in_alg
#print axioms CliffordOdd.SlGeneration.alg_transitivity_from_root
#print axioms CliffordOdd.SlGeneration.exists_free_triple_ge5
#print axioms CliffordOdd.SlGeneration.full_chevalley_from_matrix_defect
