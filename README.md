# Vektor-AGI

| CI Status | Core | Dependencies | Axioms | Main Result | Specification |
| :---: | :---: | :---: | :---: | :---: | :---: |
| [🟢 **GitHub Actions**](../../actions) | [🔵 **Lean 4 Init**](./lean-toolchain) | [🟢 **Zero Mathlib**](#verification-standards) | [🟢 **Zero Sorry**](#verification-standards) | [🟡 **Main Theorem**](#main-result-cohomological-phase-transition) | [🟣 **Specification PDF**](./Research_Program_PrePeano_F1_Lean4.pdf) |

> **Repository Navigation:**  
> [🟡 **Main Theorem**](#main-result-cohomological-phase-transition) · [🟢 **Z4Transition.lean**](./Z4Transition.lean) · [🟢 **SlGeneration.lean**](./SlGeneration.lean) · [🟣 **BridgeCliffordSl.lean**](./BridgeCliffordSl.lean) · [🟣 **SkewTransport.lean**](./SkewTransport.lean) · [🔵 **Specification PDF**](./Research_Program_PrePeano_F1_Lean4.pdf) · [⚙️ **lean-toolchain**](./lean-toolchain)

Constructive formalization of non-associative shifted magmas, projective threshold phenomena, and Lie algebra rank-jump cascades in pure Lean 4 (`Init`, without Mathlib or `sorry`).

---

## Main Result: Cohomological Phase Transition

Рассмотрим выколотый булев гиперкуб $`W_n = \mathbb{F}_2^n \setminus \{0, \omega\}`$ ($`\omega = 2^n - 1`$, $`\dim W_n = 2^n - 2`$) с поглощающими граничными полюсами ($`e_0 = e_\omega = 0`$). Для нормализованной 2-коцепи $`F : \mathbb{F}_2^n \times \mathbb{F}_2^n \to \{\pm 1\}`$ ($`F(0,x) = F(x,0) = 1`$) определим сжатые операторы левого и правого сдвига на $`W_n`$:

$$(L_a)_{i,j} = F(e_a, j)\,\delta_{e_a \oplus j,\, i}, \qquad (R_b)_{i,j} = F(j, e_b)\,\delta_{j \oplus e_b,\, i} \qquad (i,j \in W_n).$$

Для порождённой ими алгебры Ли $`\mathfrak{g}_n(F) = \mathrm{Lie}_{\mathbb{Z}[1/2]}\{L_a, R_b\}_{a,b=0}^{n-1}`$ в зависимости от размерности $`n`$ и 3-кограницы $`(\partial F)(x,y,z) = F(y,z)\,F(x\oplus y, z)\,F(x, y\oplus z)\,F(x,y)`$ выполняется следующая дихотомия:

$$\mathfrak{g}_n(F) \begin{cases} \subseteq \mathfrak{so}\!\left(2^n - 2,\, \mathbb{Z}\!\left[\tfrac{1}{2}\right]\right), & \text{если } \partial F \equiv +1 \;\text{ на } W_n \;\text{ или }\; n \le 3 \quad (\text{экранирование: } \mathrm{PG}(2,2) \not\hookrightarrow W_n), \\[8pt] = \mathfrak{sl}\!\left(2^n - 2,\, \mathbb{Z}\!\left[\tfrac{1}{2}\right]\right), & \text{если } F(x,y) = (-1)^{x_0 y_1 y_2}\; (\partial F = -1) \;\text{ и }\; n \ge 4 \quad (\text{порог вложения } \mathrm{PG}(2,2) \hookrightarrow W_n). \end{cases}$$

При $`n \ge 4`$ переход в ассоциативную оболочку (за счёт ненулевого следа квадрата симметрического дефекта $`\mathrm{Tr}(S^2) > 0`$) и расширение скаляров до $`\mathbb{Z}[\tfrac{1}{2}, i]`$ дают полную унитарную алгебру Ли:

$$\mathfrak{so}(2^n - 2) \xrightarrow{\;\partial F = -1,\; n \ge 4\;} \mathfrak{sl}\!\left(2^n - 2, \mathbb{Z}\!\left[\tfrac{1}{2}\right]\right) \xrightarrow{\;\mathrm{Tr}(S^2) > 0\;} \mathfrak{gl}\!\left(2^n - 2, \mathbb{Z}\!\left[\tfrac{1}{2}\right]\right) \xrightarrow{\;\otimes \mathbb{Z}[i]\;} \mathfrak{u}\!\left(2^n - 2, \mathbb{Z}\!\left[\tfrac{1}{2}, i\right]\right)$$

**Основные математические следствия:**
* **Размерностный порог $`n = 4`$:** Проективная плоскость Фано $`\mathrm{PG}(2,2)`$ ($`7`$ точек) не вкладывается в $`W_3`$ ($`\dim W_3 = 6`$), поэтому при $`n \le 3`$ любая неассоциативность гасится поглощающей границей $`\{0, \omega\}`$. При $`n = 4`$ ($`\dim W_4 = 14 = \dim \mathfrak{g}_2`$) $`\mathrm{PG}(2,2)`$ впервые вкладывается в $`W_n`$ без касания полюсов.
* **Линейное число генераторов:** $`2n`$ элементарных побитовых сдвигов $`\{L_a, R_b\}_{a,b=0}^{n-1}`$ при $`F(x,y) = (-1)^{x_0 y_1 y_2}`$ ($`n \ge 4`$) порождают над $`\mathbb{Z}[\tfrac{1}{2}]`$ алгебру Ли размерности $`(2^n - 2)^2 - 1`$.
* **Разрушение инвариантной метрики:** Стандартная евклидова форма на $`W_n`$ инвариантна относительно $`\mathfrak{g}_n(F)`$ тогда и только тогда, когда $`\partial F \equiv +1`$ на $`W_n`$ или $`n \le 3`$.

---

## Overview of the Formalization

Репозиторий объединяет четыре связанных раздела в единую проверяемую цепочку на чистом ядре Lean 4 (**Init**):

1. **Pre-Peano Distinction & Shifted Magmas** (*PreArithCore*, *PeanoLimit*, *ShiftedMagma*):
   * Беспризнаковая (без использования `Nat` в аксиомах) структура различения и вывод аксиом Дедекинда — Пеано в плоском пределе ($`\varepsilon = 0`$).
   * Неассоциативные деформации $`a \circ_\varepsilon b = ab + \varepsilon|a-b|`$ и $`a \star_\varepsilon b = ab + \varepsilon(a-b)`$, диофантова классификация ассоциативных лучей (*primitive_ray_full_assoc*), неприводимых атомов (*atom_shift_classification_pure*) и теоремы запрета глобальной ассоциативизации (*no_global_associative_relabeling*).
2. **Projective Observer Dynamics** (*Chronogenesis*):
   * Дискретная динамика по модулю $`|\mathrm{PG}(2, q)| = q^2 + q + 1`$, вакуумное обнуление истории (*vacuum_absorbs_history*) и сходимость к числам Каталана (*countTreeCharges_eq_cnt*, *linOp_eigenVec_exact*).
3. **Fano Threshold & 3-Cocycle Tomography** (*TwistedCliffordN4*, *GeneralParity*, *GaugeRecovery*, *ProjectiveFano*):
   * Формализация порога $`n = 3`$ против $`n \ge 4`$ без `Mathlib.Data.Finset` (*no_fano_in_W3*, *exists_fano_in_W_ge4*), калибровочная инвариантность $`\partial F`$ и точное восстановление 3-кограницы по матричному коммутатору (*recoverDefect_eq_coboundary3*).
4. **Rank-Jump Cascades** (*RankJump*, *SlGeneration*, *Z4Transition*, *SkewTransport*, *BridgeCliffordSl*):
   * Конструктивное доказательство перехода $`\mathfrak{so}(2^n - 2) \to \mathfrak{sl}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}]) \to \mathfrak{gl}(2^n - 2) \to \mathfrak{u}(2^n - 2, \mathbb{Z}[i])`$.

---

## Verification Standards

> [!NOTE]
> ### 🔵 Pure Lean 4 Init Core & Audit Guarantees
> * **Zero External Dependencies:** No Mathlib, no external packages — every theorem is verified directly against the Lean 4 **Init** kernel specified in [**lean-toolchain**](./lean-toolchain).
> * **Strict CI Gate:** Automated verification checks zero *sorry* / *admit*, zero custom axioms beyond standard *[propext, Classical.choice, Quot.sound]*, and zero linter warnings (*-DwarningAsError=true*).
> * **Local Verification:** Run `lean Z4Transition.lean`, `lean SlGeneration.lean`, `lean BridgeCliffordSl.lean`, or `lean SkewTransport.lean` directly from the repository root.

---

## Modules & Architecture

> [!TIP]
> ### 🟢 [Z4Transition.lean](./Z4Transition.lean) — От кубического пробоя $`\mathfrak{so}(W_n)`$ к унитарной алгебре $`\mathfrak{u}(2^n - 2)`$ над $`\mathbb{Z}[i]`$ · **VERIFIED**
> Автономный модуль на чистом ядре Lean 4 (**Init**, **Zero-Mathlib**, **Zero-Sorry**), формализующий динамический каскад расширения алгебры Ли на $`W_n = \mathbb{F}_2^n \setminus \{0, \omega\}`$ при $`n \ge 4`$:
> 1. **Калибровочная инвариантность и спектр коммутатора** (*coboundary3_applyGauge*, *matComm_LR_entry_spectrum*): Инвариантность $`\partial F`$ относительно знаковых замен базиса и локализация элементов $`[L_a^{(F)}, R_b^{(F)}]`$ в $`\{0, \pm 1, \pm 2\}`$.
> 2. **Пробой $`\mathfrak{so}(2^n - 2)`$ и выход в $`\mathfrak{gl}(2^n - 2)`$** (*cubicCochain_symDefect_and_escapes_so*, *cubic_C2_symPart_trace_sq_ne_zero*): Для $`D_{0,1,2}(x,y) = (-1)^{x_0 y_1 y_2}`$ ($`n \ge 4`$) симметрическая часть $`S_2 = C_2 + C_2^T`$ коммутатора $`C_2 = [[L_0, R_2], L_1]`$ имеет элемент $`S_2(2,3) = 6`$ и $`\mathrm{tr}(S_2^2) > 0`$.
> 3. **Унитаризация над $`\mathbb{Z}[i]`$** (*smulI_isSkewHermitian_of_symm*, *cmatComm_isSkewHermitian*): Вложение $`\mathfrak{so}(W_n) \subset \mathfrak{u}(W_n)`$, косоэрмитовость $`i \cdot S`$ и замкнутость косоэрмитовых матриц относительно скобки Ли над $`\mathbb{Z}[i]`$.
>
> 🔗 **[Открыть код Z4Transition.lean](./Z4Transition.lean)**

> [!TIP]
> ### 🟢 [SlGeneration.lean](./SlGeneration.lean) — Порождение базиса Шевалле $`\mathfrak{sl}(m)`$ из симметрического дефекта · **VERIFIED**
> Автономный модуль на чистом ядре Lean 4 (**Init**, **Zero-Mathlib**, **Zero-Sorry**), формализующий переход от $`\mathfrak{so}(m)`$ к $`\mathfrak{sl}(m, \mathbb{Z}[\tfrac{1}{2}])`$ при наличии ненулевого симметрического дефекта:
> 1. **Экстракция чистого симметрического корня** (*extract_symRoot_from_equal_entries*, *exists_free_triple_ge5*): Для $`m \ge 5`$ и матрицы дефекта $`M`$ с симметрическим ребром $`M_{u,v} = M_{v,u} \ne 0`$ и изолированными индексами $`w, w'` тройной коммутатор с $`\mathfrak{so}(m)`$ выделяет корень $`M_{u,v} \cdot S_{w,z}`$.
> 2. **Базис Шевалле** (*full_chevalley_basis_in_alg*, *full_chevalley_from_matrix_defect*): Подалгебра Ли *InDefectLieAlg* содержит все $`m(m-1)`$ корневых единиц $`2c \cdot E_{x,y}`$ ($`x \ne y`$) и картановские диагонали $`2c \cdot H_{y,x} = 2c(E_{y,y} - E_{x,x})`$.
> 3. **Бесследовость и отделение центра** (*trace_zero_of_in_alg*, *id_not_in_span*): Доказано $`\mathrm{tr}(X) = 0`$ и $`I_m \notin \text{InDefectLieAlg}`$ при $`m > 0`$.
>
> 🔗 **[Открыть код SlGeneration.lean](./SlGeneration.lean)**

> [!IMPORTANT]
> ### 🟣 [BridgeCliffordSl.lean](./BridgeCliffordSl.lean) — Стыковка сжатых операторов с базисом Шевалле $`\mathfrak{sl}(2^n - 2)`$ · **IN PROGRESS**
> Модуль-связка на чистом ядре **Init**, закрывающий критерий максимальности Дынкина $`\mathfrak{so}(m) \subset \mathfrak{sl}(m)`$:
> * **Бесследовость** (*trace_compressedL_zero*, *trace_zero_of_cliffordLieAlg*): Алгебра Ли *CliffordLieAlg n F*, порождённая только сжатыми операторами $`\{L_a^{(F)}, R_b^{(F)}\}`$, лежит строго внутри $`\mathfrak{sl}(2^n - 2)`$.
> * **Текущий этап:** Подключение конструктивного транспортного слоя из *SkewTransport.lean* для замыкания полного базиса Шевалле при всех $`n \ge 4`$.
>
> 🔗 **[Открыть код BridgeCliffordSl.lean](./BridgeCliffordSl.lean)**

> [!IMPORTANT]
> ### 🟣 [SkewTransport.lean](./SkewTransport.lean) — Конструктивный транспорт $`\mathfrak{so}(2^n - 2)`$ и индуктивный подъём $`W_n \hookrightarrow W_{n+1}`$ · **IN PROGRESS**
