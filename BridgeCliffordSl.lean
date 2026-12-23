-- === [BRIDGE-BLOCK 1 START: Стыковка Z4Transition (n ≥ 4) и базиса Шевалле sl(2^n - 2)] ===

import CliffordOdd.Z4Transition
import SlGeneration

/-!
# BridgeCliffordSl: Склейка когомологического пробоя на W_n и базиса Шевалле sl(2^n - 2)
Автономный модуль на чистом ядре `Init` (без внешних библиотек).
-/

namespace CliffordOdd.BridgeCliffordSl

open CliffordOdd.Z4Transition
open CliffordOdd.SlGeneration

/-- При `n ≥ 4` размерность рабочего пространства `W_n = 𝔽₂ⁿ \ {0, ω}` удовлетворяет
    `workDim n = 2^n - 2 ≥ 14 ≥ 5`, что автоматически обеспечивает существование трёх
    свободных вспомогательных индексов для экстракции корней Шевалле. -/
theorem workDim_ge_five_of_ge_four {n : Nat} (hn : 4 ≤ n) : 5 ≤ workDim n := by
  have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  dsimp only [workDim]
  omega

/-- Вспомогательная лемма Дирихле: при `m ≥ 5` для любых четырёх индексов `u, v, w, w'`
    существует пятый индекс `z`, отличный от каждого из них. -/
theorem exists_fifth_distinct_ge5 {m : Nat} (hm : 5 ≤ m) (u v w w' : Fin m) :
    ∃ z : Fin m, u ≠ z ∧ v ≠ z ∧ w ≠ z ∧ w' ≠ z := by
  rcases exists_free_triple_ge5 hm u v with
    ⟨z₁, z₂, z₃, huz₁, huz₂, huz₃, hvz₁, hvz₂, hvz₃, hz₁₂, hz₁₃, hz₂₃⟩
  by_cases h1 : w ≠ z₁ ∧ w' ≠ z₁
  · exact ⟨z₁, huz₁, hvz₁, h1.1, h1.2⟩
  · by_cases h2 : w ≠ z₂ ∧ w' ≠ z₂
    · exact ⟨z₂, huz₂, hvz₂, h2.1, h2.2⟩
    · refine ⟨z₃, huz₃, hvz₃, ?_, ?_⟩
      · intro hwz₃; apply h1; refine ⟨?_, ?_⟩
        · intro hwz₁; exact hz₁₃ (hwz₁.symm.trans hwz₃)
        · intro hw'z₁; apply h2; refine ⟨?_, ?_⟩
          · intro hwz₂; exact hz₂₃ (hwz₂.symm.trans hwz₃)
          · intro hw'z₂; exact hz₁₂ (hw'z₁.symm.trans hw'z₂)
      · intro hw'z₃; apply h1; refine ⟨?_, ?_⟩
        · intro hwz₁; apply h2; refine ⟨?_, ?_⟩
          · intro hwz₂; exact hz₁₂ (hwz₁.symm.trans hwz₂)
          · intro hw'z₂; exact hz₂₃ (hw'z₂.symm.trans hw'z₃)
        · intro hw'z₁; exact hz₁₃ (hw'z₁.symm.trans hw'z₃)

/-- **Теорема 1 (Полный базис Шевалле `sl(m)` из чистого коммутаторного дефекта при `m ≥ 5`):**
    Если матрица `M` лежит в коммутаторной оболочке `InDefectLieSpan c₀ a₀ b₀` (`a₀ ≠ b₀`),
    имеет ненулевое симметрическое ребро `M u v = M v u ≠ 0` (`u ≠ v`) и пару изолированных
    нулевых строк/столбцов `w, w'` вне `{u, v}`, то подалгебра Ли `InDefectLieAlg c₀ a₀ b₀`
    порождает **весь базис Шевалле `sl(m)` над `ℤ[1/2]`**. -/
theorem chevalley_alg_from_matrix_defect_ge5 {m : Nat} (hm : 5 ≤ m)
    (c₀ : Int) (a₀ b₀ : Fin m) (ha₀b₀ : a₀ ≠ b₀)
    (M : Mat m) (hM : InDefectLieSpan c₀ a₀ b₀ M)
    (u v w w' : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (heq : M u v = M v u) (hne : M u v ≠ 0)
    (hM_row_w : ∀ k : Fin m, M w k = 0)
    (hM_col_w : ∀ k : Fin m, M k w = 0)
    (hM_row_w' : ∀ k : Fin m, M w' k = 0)
    (hM_col_w' : ∀ k : Fin m, M k w' = 0) :
    (∀ x y : Fin m, x ≠ y → InDefectLieAlg c₀ a₀ b₀ (matSmul (2 * M u v) (elemE x y))) ∧
    (∀ x y : Fin m, x ≠ y → InDefectLieAlg c₀ a₀ b₀ (matSmul (2 * M u v) (elemCartan y x))) ∧
    (∀ x y : Fin m, x ≠ y → matSmul (2 * M u v) (elemE x y) ≠ (fun _ _ => (0 : Int))) ∧
    (∀ X : Mat m, InDefectLieAlg c₀ a₀ b₀ X → matTrace X = 0) := by
  rcases exists_fifth_distinct_ge5 hm u v w w' with ⟨z, _, _, hwz, hw'z⟩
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

-- === [BRIDGE-BLOCK 1 END] ===

end CliffordOdd.BridgeCliffordSl

