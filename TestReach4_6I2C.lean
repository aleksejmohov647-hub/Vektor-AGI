-- Файл: TestReach4_6I2C.lean
-- === [TRANSPORT-BLOCK 6I-2C START: Полное замыкание всех 14 вершин базы n = 4 к корню 12] ===

namespace CliffordOdd.TestReach4_6I2C

open CliffordOdd.SkewTransport

-- 1. Базовые симметрические переносы и замыкание вершин 11, 5, 13, 3, 9:
private theorem elemSym4_13_5_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 13) (wIdx4 5)) :=
  dyadic_sym_transport_left (a := wIdx4 12) (b := wIdx4 5) (c := wIdx4 13)
    (by decide) (by decide) (by decide) elemSym4_12_5_in_span (dyadic_reach_symm reach4_13_12)

private theorem reach4_11_5 : DyadicSkewReach Gen4 (wIdx4 11) (wIdx4 5) :=
  dyadic_reach_of_two_sym (a := wIdx4 11) (b := wIdx4 12) (c := wIdx4 5)
    (by decide) (by decide) (by decide) elemSym4_11_12_in_span elemSym4_12_5_in_span

private theorem reach4_11_12 : DyadicSkewReach Gen4 (wIdx4 11) (wIdx4 12) := by
  have h11_13 : DyadicLieSpan Gen4 (elemSym (wIdx4 11) (wIdx4 13)) :=
    dyadic_sym_transport (a := wIdx4 11) (b := wIdx4 12) (c := wIdx4 13)
      (by decide) (by decide) (by decide) elemSym4_11_12_in_span (dyadic_reach_symm reach4_13_12)
  have h13_5 : DyadicSkewReach Gen4 (wIdx4 13) (wIdx4 5) :=
    (dyadic_triangle_closure_of_two_sym_and_reach_ab
      (a := wIdx4 11) (b := wIdx4 13) (c := wIdx4 5)
      (by decide) (by decide) (by decide)
      h11_13 elemSym4_13_5_in_span reach4_11_5).2.1
  have h12_5 : DyadicSkewReach Gen4 (wIdx4 12) (wIdx4 5) :=
    dyadic_reach_trans gen4_nonempty (dyadic_reach_symm reach4_13_12) h13_5
  have h11_5_sym : DyadicLieSpan Gen4 (elemSym (wIdx4 11) (wIdx4 5)) :=
    dyadic_sym_transport (a := wIdx4 11) (b := wIdx4 12) (c := wIdx4 5)
      (by decide) (by decide) (by decide) elemSym4_11_12_in_span h12_5
  exact (dyadic_triangle_closure_of_two_sym_and_reach_ab
    (a := wIdx4 11) (b := wIdx4 5) (c := wIdx4 12)
    (by decide) (by decide) (by decide)
    h11_5_sym
    (by rw [elemSym_symm]; exact elemSym4_12_5_in_span)
    reach4_11_5).1

private theorem reach4_5_12 : DyadicSkewReach Gen4 (wIdx4 5) (wIdx4 12) :=
  dyadic_reach_trans gen4_nonempty (dyadic_reach_symm reach4_11_5) reach4_11_12

private theorem elemSym4_13_12_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 13) (wIdx4 12)) :=
  dyadic_sym_transport (a := wIdx4 13) (b := wIdx4 5) (c := wIdx4 12)
    (by decide) (by decide) (by decide) elemSym4_13_5_in_span reach4_5_12

private theorem elemSym4_3_12_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 3) (wIdx4 12)) :=
  dyadic_sym_transport (a := wIdx4 3) (b := wIdx4 5) (c := wIdx4 12)
    (by decide) (by decide) (by decide) elemSym4_3_5_in_span reach4_5_12

private theorem elemSym4_1_3_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 1) (wIdx4 3)) :=
  sym4_pole_step 2 (wIdx4 5) (wIdx4 3) (wIdx4 1)
    (dyadic_reach_trans gen4_nonempty reach4_5_12 (dyadic_reach_symm reach4_3_12))

private theorem reach4_9_12 : DyadicSkewReach Gen4 (wIdx4 9) (wIdx4 12) := by
  have h3_7 : DyadicSkewReach Gen4 (wIdx4 3) (wIdx4 7) :=
    dyadic_reach_trans gen4_nonempty reach4_3_12 (dyadic_reach_symm reach4_7_12)
  have h1_7 : DyadicLieSpan Gen4 (elemSym (wIdx4 1) (wIdx4 7)) :=
    dyadic_sym_transport (a := wIdx4 1) (b := wIdx4 3) (c := wIdx4 7)
      (by decide) (by decide) (by decide) elemSym4_1_3_in_span h3_7
  have cl := dyadic_triangle_closure_of_two_sym_and_reach (a := wIdx4 9) (b := wIdx4 1) (c := wIdx4 7)
    (by decide) (by decide) (by decide) elemSym4_9_1_in_span h1_7 reach4_1_7
  exact dyadic_reach_trans gen4_nonempty cl.2.1 reach4_1_12

-- 2. Вершина 8 (x = 9): из elemSym 12 3 по оси a = 2 (v = 3 -> 0, u = 12 -> u' = 8):
private theorem reach4_8_3 : DyadicSkewReach Gen4 (wIdx4 8) (wIdx4 3) := by
  have h12_3 : DyadicLieSpan Gen4 (elemSym (wIdx4 12) (wIdx4 3)) := by
    rw [elemSym_symm]; exact elemSym4_3_12_in_span
  exact dyadic_reach_of_sym_L_pole_same (@cubicCochain 4 (by decide)) 2
    (wIdx4 12) (wIdx4 3) (wIdx4 8) 1 (Or.inl rfl)
    h12_3 (by decide) (by decide) (by decide) (by decide)

private theorem reach4_8_12 : DyadicSkewReach Gen4 (wIdx4 8) (wIdx4 12) :=
  dyadic_reach_trans gen4_nonempty reach4_8_3 reach4_3_12

private theorem elemSym4_8_12_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 8) (wIdx4 12)) := by
  have h12_3 : DyadicLieSpan Gen4 (elemSym (wIdx4 12) (wIdx4 3)) := by
    rw [elemSym_symm]; exact elemSym4_3_12_in_span
  have h8_3 : DyadicLieSpan Gen4 (elemSym (wIdx4 8) (wIdx4 3)) :=
    dyadic_sym_transport_left (a := wIdx4 12) (b := wIdx4 3) (c := wIdx4 8)
      (by decide) (by decide) (by decide) h12_3 (dyadic_reach_symm reach4_8_12)
  exact dyadic_sym_transport (a := wIdx4 8) (b := wIdx4 3) (c := wIdx4 12)
    (by decide) (by decide) (by decide) h8_3 reach4_3_12

-- 3. Вершина 10 (x = 11): из elemSym 8 12 по оси a = 1 (v = 12 -> 15, u = 8 -> u' = 10):
private theorem reach4_10_12 : DyadicSkewReach Gen4 (wIdx4 10) (wIdx4 12) :=
  dyadic_reach_of_sym_L_pole_same (@cubicCochain 4 (by decide)) 1
    (wIdx4 8) (wIdx4 12) (wIdx4 10) 1 (Or.inl rfl)
    elemSym4_8_12_in_span (by decide) (by decide) (by decide) (by decide)

private theorem elemSym4_10_6_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 10) (wIdx4 6)) := by
  have h10_12 : DyadicLieSpan Gen4 (elemSym (wIdx4 10) (wIdx4 12)) :=
    dyadic_sym_transport_left (a := wIdx4 8) (b := wIdx4 12) (c := wIdx4 10)
      (by decide) (by decide) (by decide) elemSym4_8_12_in_span
      (dyadic_reach_trans gen4_nonempty reach4_8_12 (dyadic_reach_symm reach4_10_12))
  exact dyadic_sym_transport (a := wIdx4 10) (b := wIdx4 12) (c := wIdx4 6)
    (by decide) (by decide) (by decide) h10_12 reach4_12_6

-- 4. Вершина 2 (x = 3): из elemSym 10 6 по оси a = 3 (v = 6 -> 15, u = 10 -> u' = 2):
private theorem reach4_2_6 : DyadicSkewReach Gen4 (wIdx4 2) (wIdx4 6) :=
  dyadic_reach_of_sym_L_pole_same (@cubicCochain 4 (by decide)) 3
    (wIdx4 10) (wIdx4 6) (wIdx4 2) 1 (Or.inl rfl)
    elemSym4_10_6_in_span (by decide) (by decide) (by decide) (by decide)

private theorem reach4_2_12 : DyadicSkewReach Gen4 (wIdx4 2) (wIdx4 12) :=
  dyadic_reach_trans gen4_nonempty reach4_2_6 (dyadic_reach_symm reach4_12_6)

private theorem elemSym4_2_12_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 2) (wIdx4 12)) := by
  have h2_6 : DyadicLieSpan Gen4 (elemSym (wIdx4 2) (wIdx4 6)) :=
    dyadic_sym_transport_left (a := wIdx4 10) (b := wIdx4 6) (c := wIdx4 2)
      (by decide) (by decide) (by decide) elemSym4_10_6_in_span
      (dyadic_reach_trans gen4_nonempty reach4_10_12 (dyadic_reach_symm reach4_2_12))
  exact dyadic_sym_transport (a := wIdx4 2) (b := wIdx4 6) (c := wIdx4 12)
    (by decide) (by decide) (by decide) h2_6 (dyadic_reach_symm reach4_12_6)

-- 5. Вершина 0 (x = 1): из elemSym 2 12 по оси a = 1 (v = 12 -> 15, u = 2 -> u' = 0):
private theorem reach4_0_12 : DyadicSkewReach Gen4 (wIdx4 0) (wIdx4 12) :=
  dyadic_reach_of_sym_L_pole_same (@cubicCochain 4 (by decide)) 1
    (wIdx4 2) (wIdx4 12) (wIdx4 0) 1 (Or.inl rfl)
    elemSym4_2_12_in_span (by decide) (by decide) (by decide) (by decide)

-- 6. Вершина 4 (x = 5): из elemSym 0 3 (через 3 ~ 12 и 12 ~ 0) по оси a = 2 (v = 3 -> 0, u = 0 -> u' = 4):
private theorem reach4_4_3 : DyadicSkewReach Gen4 (wIdx4 4) (wIdx4 3) := by
  have h0_3 : DyadicLieSpan Gen4 (elemSym (wIdx4 0) (wIdx4 3)) :=
    dyadic_sym_transport_left (a := wIdx4 12) (b := wIdx4 3) (c := wIdx4 0)
      (by decide) (by decide) (by decide)
      (by rw [elemSym_symm]; exact elemSym4_3_12_in_span)
      (dyadic_reach_symm reach4_0_12)
  exact dyadic_reach_of_sym_L_pole_same (@cubicCochain 4 (by decide)) 2
    (wIdx4 0) (wIdx4 3) (wIdx4 4) 1 (Or.inl rfl)
    h0_3 (by decide) (by decide) (by decide) (by decide)

private theorem reach4_4_12 : DyadicSkewReach Gen4 (wIdx4 4) (wIdx4 12) :=
  dyadic_reach_trans gen4_nonempty reach4_4_3 reach4_3_12

/-- **Тест полной связности графа вращений на базе `n = 4` (`TestReach4_6I2C`):**
    для любых `u, v : WorkIdx 4` выполнено `DyadicSkewReach Gen4 u v`. -/
theorem testReach4_6I2C (u v : WorkIdx 4) : DyadicSkewReach Gen4 u v := by
  have to12 : ∀ w : WorkIdx 4, DyadicSkewReach Gen4 w (wIdx4 12) := by
    intro ⟨k, hk⟩
    dsimp only [workDim] at hk
    match k with
    | 0 => exact reach4_0_12
    | 1 => exact reach4_1_12
    | 2 => exact reach4_2_12
    | 3 => exact reach4_3_12
    | 4 => exact reach4_4_12
    | 5 => exact reach4_5_12
    | 6 => exact dyadic_reach_symm reach4_12_6
    | 7 => exact reach4_7_12
    | 8 => exact reach4_8_12
    | 9 => exact reach4_9_12
    | 10 => exact reach4_10_12
    | 11 => exact reach4_11_12
    | 12 => exact dyadic_reach_refl gen4_nonempty (wIdx4 12)
    | 13 => exact reach4_13_12
    | k + 14 => omega
  exact dyadic_reach_trans gen4_nonempty (to12 u) (dyadic_reach_symm (to12 v))

/-- **Проверка порождения полной алгебры Ли `sl(14, ℤ[1/2])` при `n = 4` (`TestReach4_6I2C`):**
    из 8 сжатых генераторов `Gen4` выводятся все внедиагональные матричные единицы `elemE u v`
    и весь диагональный тор Шевалле `elemDiag u v`. -/
theorem testSl4_6I2C :
    (∀ u v : WorkIdx 4, u ≠ v → DyadicLieSpan Gen4 (elemSym u v)) ∧
    (∀ u v : WorkIdx 4, u ≠ v → DyadicLieSpan Gen4 (elemDiag u v)) ∧
    (∀ u v : WorkIdx 4, u ≠ v → DyadicLieSpan Gen4 (elemE u v)) :=
  cartan_full_expansion testReach4_6I2C (wIdx4 12) (wIdx4 5) (by decide) elemSym4_12_5_in_span

-- === [TRANSPORT-BLOCK 6I-2C END] ===

end CliffordOdd.TestReach4_6I2C
