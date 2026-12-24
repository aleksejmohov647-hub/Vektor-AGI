-- === [TRANSPORT-BLOCK 1 START: Ядро графа вращений so(W_n) и билинейность скобки Ли] ===

/-!
# SkewTransport: Конструктивный вывод транспортного слоя `so(2^n - 2)` из сжатых инверсий
Автономный верифицированный модуль на чистом ядре Lean 4 (`Init`, Zero-Mathlib, Zero-Sorry).
-/

namespace CliffordOdd.SkewTransport

abbrev Mat (m : Nat) := Fin m → Fin m → Int

def matAdd {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j + B i j
def matSub {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j - B i j
def matSmul {m : Nat} (c : Int) (A : Mat m) : Mat m := fun i j => c * A i j
def matMul {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => Fin.foldl m (fun acc k => acc + A i k * B k j) 0
def matComm {m : Nat} (A B : Mat m) : Mat m := matSub (matMul A B) (matMul B A)

def elemE {m : Nat} (u v : Fin m) : Mat m := fun i j => if i = u ∧ j = v then 1 else 0
def elemSkew {m : Nat} (u v : Fin m) : Mat m := matSub (elemE u v) (elemE v u)

/-- Антисимметрия элементарного поворота: `elemSkew v u = -1 • elemSkew u v`. -/
theorem elemSkew_antisymm {m : Nat} (u v : Fin m) :
    elemSkew v u = matSmul (-1) (elemSkew u v) := by
  funext i j; dsimp only [elemSkew, matSub, matSmul]; omega

/-- Нулевой поворот на диагонали: `elemSkew u u = 0`. -/
theorem elemSkew_self {m : Nat} (u : Fin m) :
    elemSkew u u = fun _ _ => (0 : Int) := by
  funext i j; dsimp only [elemSkew, matSub]; omega

private theorem foldl_zero_val (m : Nat) (f : Fin m → Int) (hz : ∀ k : Fin m, f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 = 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), hz ⟨d, hl⟩, Int.zero_add]
  exact gen m (Nat.le_refl m)

private theorem foldl_single_val (m : Nat) (f : Fin m → Int) (k₀ : Fin m)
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

private theorem foldl_sub_elem (m : Nat) (f g : Fin m → Int) :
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

private theorem elemE_term_mul_zero {m : Nat} (a b c d i k j : Fin m)
    (h : ¬(i = a ∧ k = b ∧ k = c ∧ j = d)) :
    (if i = a ∧ k = b then (1 : Int) else 0) * (if k = c ∧ j = d then 1 else 0) = 0 := by
  by_cases h1 : i = a ∧ k = b
  · rw [ite_eq_left h1]
    have h2 : ¬(k = c ∧ j = d) := fun h2 => h ⟨h1.1, h1.2, h2.1, h2.2⟩
    rw [ite_eq_right h2, Int.mul_zero]
  · rw [ite_eq_right h1, Int.zero_mul]

/-- Умножение матричных единиц `elemE a b * elemE c d` при `b ≠ c` даёт нулевую матрицу. -/
private theorem matMul_elemE_ne {m : Nat} (a b c d i j : Fin m) (hbc : b ≠ c) :
    matMul (elemE a b) (elemE c d) i j = 0 := by
  dsimp only [matMul, elemE]
  apply foldl_zero_val; intro k
  exact elemE_term_mul_zero a b c d i k j (fun h => hbc (h.2.1.symm.trans h.2.2.1))

/-- Умножение матричных единиц `elemE a b * elemE b d` даёт `elemE a d`. -/
private theorem matMul_elemE_eq {m : Nat} (a b d i j : Fin m) :
    matMul (elemE a b) (elemE b d) i j = elemE a d i j := by
  dsimp only [matMul, elemE]
  by_cases had : i = a ∧ j = d
  · rw [ite_eq_left had]
    rw [foldl_single_val m _ b (fun k hkb => elemE_term_mul_zero a b b d i k j (fun h => hkb h.2.1))]
    rw [ite_eq_left ⟨had.1, rfl⟩, ite_eq_left ⟨rfl, had.2⟩, Int.one_mul]
  · rw [ite_eq_right had]
    apply foldl_zero_val; intro k
    exact elemE_term_mul_zero a b b d i k j (fun h => had ⟨h.1, h.2.2.2⟩)

private theorem matMul_sub_bilin {m : Nat} (A B C D : Mat m) (i j : Fin m) :
    matMul (matSub A B) (matSub C D) i j =
      matMul A C i j - matMul A D i j - (matMul B C i j - matMul B D i j) := by
  dsimp only [matMul, matSub]
  have h1 : (fun acc k => acc + (A i k - B i k) * (C k j - D k j)) =
      (fun acc k => acc + ((A i k * C k j - A i k * D k j) - (B i k * C k j - B i k * D k j))) := by
    funext acc k
    have hring : (A i k - B i k) * (C k j - D k j) =
        (A i k * C k j - A i k * D k j) - (B i k * C k j - B i k * D k j) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [hring]
  rw [h1, foldl_sub_elem, foldl_sub_elem, foldl_sub_elem]

/-- Строгая склейка рёбер графа вращений без ненадёжного `simp`:
    `[elemSkew a b, elemSkew b c] = elemSkew a c` для попарно различных `a, b, c`. -/
theorem comm_elemSkew_chain {m : Nat} (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    matComm (elemSkew a b) (elemSkew b c) = elemSkew a c := by
  have hba := hab.symm; have hca := hac.symm; have hcb := hbc.symm
  funext i j
  change matMul (matSub (elemE a b) (elemE b a)) (matSub (elemE b c) (elemE c b)) i j -
         matMul (matSub (elemE b c) (elemE c b)) (matSub (elemE a b) (elemE b a)) i j =
         elemE a c i j - elemE c a i j
  rw [matMul_sub_bilin, matMul_sub_bilin,
      matMul_elemE_eq a b c, matMul_elemE_ne a b c b i j hbc,
      matMul_elemE_ne b a b c i j hab, matMul_elemE_ne b a c b i j hac,
      matMul_elemE_ne b c a b i j hca, matMul_elemE_ne b c b a i j hcb,
      matMul_elemE_ne c b a b i j hba, matMul_elemE_eq c b a]
  omega

/-- Билинейность скобки Ли по скалярным множителям (для склейки рёбер с весами `2` и `4`). -/
theorem matComm_smul_both {m : Nat} (c₁ c₂ : Int) (A B : Mat m) :
    matComm (matSmul c₁ A) (matSmul c₂ B) = matSmul (c₁ * c₂) (matComm A B) := by
  funext i j
  dsimp only [matComm, matSub, matMul, matSmul]
  have hgen : ∀ (k₁ k₂ : Int) (X Y : Mat m) (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (k₁ * X i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) *
              (k₂ * Y ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j)) 0 =
      (k₁ * k₂) * Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + X i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
              Y ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
    intro k₁ k₂ X Y lim; induction lim with
    | zero => intro _; exact (Int.mul_zero _).symm
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), Int.mul_add]
      have hassoc : (k₁ * X i ⟨d, hl⟩) * (k₂ * Y ⟨d, hl⟩ j) =
          (k₁ * k₂) * (X i ⟨d, hl⟩ * Y ⟨d, hl⟩ j) := by
        rw [Int.mul_assoc, Int.mul_left_comm (X i ⟨d, hl⟩) k₂, ← Int.mul_assoc]
      rw [hassoc]
  rw [hgen c₁ c₂ A B m (Nat.le_refl m), hgen c₂ c₁ B A m (Nat.le_refl m),
      Int.mul_comm c₂ c₁, Int.mul_sub]

-- === [TRANSPORT-BLOCK 1 END] ===

-- === [TRANSPORT-BLOCK 2 START: Диадическое замыкание Z[1/2] и транзитивность графа вращений] ===

/-- Индуктивное замыкание алгебры Ли над диадическим кольцом `ℤ[1/2]`:
    помимо скобки Ли `comm`, сложения `add` и умножения на скаляр `smul`,
    разрешено сокращение на 2 (`div2`), соответствующее обратимости двойки в `ℤ[1/2]`. -/
inductive DyadicLieSpan {m : Nat} (Gen : Mat m → Prop) : Mat m → Prop where
  | of_gen {A : Mat m} : Gen A → DyadicLieSpan Gen A
  | add {A B : Mat m} : DyadicLieSpan Gen A → DyadicLieSpan Gen B → DyadicLieSpan Gen (matAdd A B)
  | smul (c : Int) {A : Mat m} : DyadicLieSpan Gen A → DyadicLieSpan Gen (matSmul c A)
  | comm {A B : Mat m} : DyadicLieSpan Gen A → DyadicLieSpan Gen B → DyadicLieSpan Gen (matComm A B)
  | div2 {A : Mat m} : DyadicLieSpan Gen (matSmul 2 A) → DyadicLieSpan Gen A

/-- Редукция произвольной степени двойки `2^k • A` к `A` в `DyadicLieSpan`. -/
theorem dyadic_cancel_pow2 {m : Nat} {Gen : Mat m → Prop} (k : Nat) {A : Mat m}
    (h : DyadicLieSpan Gen (matSmul (Int.ofNat (2 ^ k)) A)) :
    DyadicLieSpan Gen A := by
  induction k with
  | zero =>
    have h1 : matSmul (Int.ofNat (2 ^ 0)) A = A := by
      funext i j; dsimp only [matSmul]; change (1 : Int) * A i j = A i j; omega
    rw [h1] at h; exact h
  | succ d ih =>
    apply ih
    apply DyadicLieSpan.div2
    have h2 : matSmul 2 (matSmul (Int.ofNat (2 ^ d)) A) =
        matSmul (Int.ofNat (2 ^ (d + 1))) A := by
      funext i j; dsimp only [matSmul]
      rw [Nat.pow_succ]
      change (2 : Int) * (Int.ofNat (2 ^ d) * A i j) = (Int.ofNat (2 ^ d) * (2 : Int)) * A i j
      rw [Int.mul_comm (Int.ofNat (2 ^ d)) 2, Int.mul_assoc]
    rw [h2]; exact h

/-- Отношение диадической достижимости вершин `u` и `v` элементарным поворотом
    внутри `DyadicLieSpan Gen`. -/
def DyadicSkewReach {m : Nat} (Gen : Mat m → Prop) (u v : Fin m) : Prop :=
  ∃ k : Nat, DyadicLieSpan Gen (matSmul (Int.ofNat (2 ^ k)) (elemSkew u v))

/-- Из диадической достижимости немедленно следует наличие единичного поворота `elemSkew u v`. -/
theorem dyadic_reach_implies_unit {m : Nat} {Gen : Mat m → Prop} {u v : Fin m}
    (h : DyadicSkewReach Gen u v) : DyadicLieSpan Gen (elemSkew u v) := by
  obtain ⟨k, hk⟩ := h
  exact dyadic_cancel_pow2 k hk

/-- Рефлексивность: любая вершина достижима из себя при непустом множестве генераторов. -/
theorem dyadic_reach_refl {m : Nat} {Gen : Mat m → Prop}
    (hne : ∃ G : Mat m, Gen G) (u : Fin m) :
    DyadicSkewReach Gen u u := by
  refine ⟨0, ?_⟩
  obtain ⟨G, hG⟩ := hne
  have h0 : matSmul (Int.ofNat (2 ^ 0)) (elemSkew u u) = matAdd G (matSmul (-1) G) := by
    funext i j; dsimp only [matSmul, elemSkew, matAdd, matSub]
    change (1 : Int) * (elemE u u i j - elemE u u i j) = G i j + (-1) * G i j; omega
  rw [h0]
  exact DyadicLieSpan.add (DyadicLieSpan.of_gen hG) (DyadicLieSpan.smul (-1) (DyadicLieSpan.of_gen hG))

/-- Симметричность: если есть ребро `u ~ v`, то есть и обратное ребро `v ~ u`. -/
theorem dyadic_reach_symm {m : Nat} {Gen : Mat m → Prop} {u v : Fin m}
    (h : DyadicSkewReach Gen u v) : DyadicSkewReach Gen v u := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hflip : matSmul (-1) (matSmul (Int.ofNat (2 ^ k)) (elemSkew u v)) =
      matSmul (Int.ofNat (2 ^ k)) (elemSkew v u) := by
    funext i j; dsimp only [matSmul, elemSkew, matSub]
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega
  rw [← hflip]
  exact DyadicLieSpan.smul (-1) hk

/-- Транзитивность (склейка любого пути в графе вращений):
    из `u ~ v` и `v ~ w` следует `u ~ w` без привязки к одной корневой вершине. -/
theorem dyadic_reach_trans {m : Nat} {Gen : Mat m → Prop}
    (hne : ∃ G : Mat m, Gen G) {u v w : Fin m}
    (huv : DyadicSkewReach Gen u v) (hvw : DyadicSkewReach Gen v w) :
    DyadicSkewReach Gen u w := by
  by_cases heq_uw : u = w
  · rw [heq_uw]; exact dyadic_reach_refl hne w
  by_cases heq_uv : u = v
  · rw [heq_uv]; exact hvw
  by_cases heq_vw : v = w
  · rw [← heq_vw]; exact huv
  obtain ⟨k1, hk1⟩ := huv
  obtain ⟨k2, hk2⟩ := hvw
  refine ⟨k1 + k2, ?_⟩
  have hc := DyadicLieSpan.comm hk1 hk2
  rw [matComm_smul_both, comm_elemSkew_chain u v w heq_uv heq_uw heq_vw] at hc
  have hpow : matSmul (Int.ofNat (2 ^ k1) * Int.ofNat (2 ^ k2)) (elemSkew u w) =
      matSmul (Int.ofNat (2 ^ (k1 + k2))) (elemSkew u w) := by
    funext i j; dsimp only [matSmul]
    rw [Nat.pow_add]; rfl
  rw [hpow] at hc
  exact hc

-- === [TRANSPORT-BLOCK 2 END] ===

-- === [TRANSPORT-BLOCK 4 START: База n = 4 — выделение одиночного ребра 0 ~ 13 за 4 коммутатора] ===

/-- Генераторы левого и правого сдвига для кубической 2-коцепи `D_{0,1,2}` при `n = 4` (`dim = 14`). -/
def L4 (a : Fin 4) : Mat (workDim 4) :=
  compressedL (cubicCochain (by omega)) a

def R4 (b : Fin 4) : Mat (workDim 4) :=
  compressedR (cubicCochain (by omega)) b

theorem L4_in_span (a : Fin 4) :
    DyadicLieSpan (CompressedGen (cubicCochain (by omega))) (L4 a) :=
  DyadicLieSpan.of_gen (CompressedGen.left a)

theorem R4_in_span (b : Fin 4) :
    DyadicLieSpan (CompressedGen (cubicCochain (by omega))) (R4 b) :=
  DyadicLieSpan.of_gen (CompressedGen.right b)

/-- Измеритель асимметрии `Q₀ = L₄(0) - R₄(0) ∈ DyadicLieSpan`:
    локализован строго на секторе `y₁ y₂ = 1`. -/
def Q4_0 : Mat (workDim 4) :=
  matSub (L4 0) (R4 0)

theorem Q4_0_in_span :
    DyadicLieSpan (CompressedGen (cubicCochain (by omega))) Q4_0 :=
  DyadicLieSpan.add (L4_in_span 0) (DyadicLieSpan.smul (-1) (R4_in_span 0))

/-- Двойной коммутатор `[[L4 a, L4 b], [L4 b, L4 c]]` — пересечение двух граничных пар рёбер. -/
def crossComm4 (a b c : Fin 4) : Mat (workDim 4) :=
  matComm (matComm (L4 a) (L4 b)) (matComm (L4 b) (L4 c))

theorem crossComm4_in_span (a b c : Fin 4) :
    DyadicLieSpan (CompressedGen (cubicCochain (by omega))) (crossComm4 a b c) :=
  DyadicLieSpan.comm
    (DyadicLieSpan.comm (L4_in_span a) (L4_in_span b))
    (DyadicLieSpan.comm (L4_in_span b) (L4_in_span c))

/-- **Теорема изоляции одиночного поворота на W₄ (`0 ~ 13` с весом `2 = 2¹`):**
    1. `crossComm4 1 2 3` выделяет антиподальную пару рёбер `- elemSkew 5 7 - elemSkew 8 6`;
    2. `[Q₀, ·]` сдвигает её в `+2 • elemSkew 6 7 - 2 • elemSkew 5 8`;
    3. `[L₃, ·]` полностью поглощает ребро `6 ↔ 7` на полюсах `{0, 15}` и переводит `5 ↔ 8`
       в чистый одиночный поворот `+2 • elemSkew 0 13`. -/
theorem edge4_0_13_isolated :
    DyadicSkewReach (CompressedGen (cubicCochain (by omega))) ⟨0, by omega⟩ ⟨13, by omega⟩ := by
  refine dyadic_reach_of_cert 1 ⟨0, by omega⟩ ⟨13, by omega⟩
    (matComm (L4 3) (matComm Q4_0 (crossComm4 1 2 3)))
    (DyadicLieSpan.comm (L4_in_span 3)
      (DyadicLieSpan.comm Q4_0_in_span (crossComm4_in_span 1 2 3)))
    ?_
  intro i j; revert i j; decide

-- === [TRANSPORT-BLOCK 4 END] ===

end CliffordOdd.SkewTransport
#print axioms CliffordOdd.SkewTransport.edge4_0_13_isolated
