-- === [TRANSPORT-BLOCK 1 START: Исправленное ядро графа вращений so(W_n) с масштабированием] ===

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

/-- Вспомогательная лемма умножения матричных единиц `elemE a b * elemE c d`. -/
private theorem matMul_elemE_entry {m : Nat} (a b c d i j : Fin m) :
    matMul (elemE a b) (elemE c d) i j =
      if b = c ∧ i = a ∧ j = d then 1 else 0 := by
  dsimp only [matMul, elemE]
  by_cases hbc : b = c
  · by_cases hia : i = a
    · rw [foldl_single_val m _ b (fun k hkb => by
            rw [ite_eq_right (fun h => hkb h.2), Int.zero_mul])]
      by_cases hjd : j = d
      · rw [ite_eq_left ⟨hia, rfl⟩, ite_eq_left ⟨hbc, hjd⟩,
            ite_eq_left ⟨hbc, hia, hjd⟩, Int.one_mul]
      · rw [ite_eq_right (fun h => hjd h.2), Int.mul_zero,
            ite_eq_right (fun h => hjd h.2.2)]
    · rw [foldl_zero_val m _ (fun k => by
            rw [ite_eq_right (fun h => hia h.1), Int.zero_mul])]
      rw [ite_eq_right (fun h => hia h.2.1)]
  · rw [foldl_zero_val m _ (fun k => by
          by_cases hkb : k = b
          · rw [ite_eq_right (fun h => hbc (hkb.symm.trans h.1)), Int.mul_zero]
          · rw [ite_eq_right (fun h => hkb h.2), Int.zero_mul])]
    rw [ite_eq_right (fun h => hbc h.1)]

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
  dsimp only [matComm, elemSkew]
  rw [matMul_sub_bilin, matMul_sub_bilin,
      matMul_elemE_entry, matMul_elemE_entry, matMul_elemE_entry, matMul_elemE_entry,
      matMul_elemE_entry, matMul_elemE_entry, matMul_elemE_entry, matMul_elemE_entry]
  dsimp only [matSub, elemE]
  rw [ite_eq_right (fun h => hba h.1), ite_eq_right (fun h => hbc h.1),
      ite_eq_right (fun h => hac h.1), ite_eq_right (fun h => hcb h.1),
      ite_eq_right (fun h => hca h.1), ite_eq_right (fun h => hab h.1)]
  by_cases h1 : b = b ∧ i = a ∧ j = c
  · rw [ite_eq_left h1, ite_eq_left h1.2]
    by_cases h2 : b = b ∧ i = c ∧ j = a
    · exfalso; exact hac (h1.2.1.symm.trans h2.2.1)
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 ⟨rfl, h⟩)]; omega
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨rfl, h⟩)]
    by_cases h2 : b = b ∧ i = c ∧ j = a
    · rw [ite_eq_left h2, ite_eq_left h2.2]; omega
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 ⟨rfl, h⟩)]; omega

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
