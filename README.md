# Non-Peano Boundary Inversion Arithmetic & Universal Lie Algebras

| CI Status | Core | Dependencies | Axioms | License |
| :---: | :---: | :---: | :---: | :---: |
| [🟢 **GitHub Actions**](../../actions) | [🔵 **Lean 4 Init**](lean-toolchain) | [🟢 **Zero Mathlib**](#verification-standards) | [🟢 **Zero Sorry**](#verification-standards) | [⚖️ **MIT License**](LICENSE.txt) |

> **Repository Navigation:**  
> [🟢 **Z4Transition.lean**](Z4Transition.lean) · [🟢 **SlGeneration.lean**](SlGeneration.lean) · [🟢 **SkewTransport.lean**](SkewTransport.lean) · [🟢 **BridgeCliffordSl.lean**](BridgeCliffordSl.lean) · [🟣 **CohomologicalRankJump.lean**](CohomologicalRankJump.lean) · [⚙️ **lean-toolchain**](lean-toolchain)

**Formally verified foundations of Non-Peano Boundary Inversion Arithmetic $`\{0, 1, \bot\}`$ and three-phase dimensional transitions in Lean 4 (Zero-Mathlib, Zero-Sorry).**

**Conceptual Overview:** This project establishes the exact structural mechanism by which boundary absorption and finite projective geometry govern Lie algebra generation over rigid integral and dyadic rings ($`\mathbb{Z}`$, $`\mathbb{Z}[\tfrac{1}{2}]`$, $`\mathbb{Z}[\tfrac{1}{2}, i]`$). Whereas classical Lie theory operates over continuous fields, here discrete geometry exhibits a sharp **dimensional phase transition at $n = 4$**: at $n = 3$ ($`\dim W_3 = 6 < 7`$), every 7-point Fano plane collides with the absorbing boundary poles and locks symmetry inside compact $`\mathfrak{so}(6)`$; at $n \ge 4$ ($`\dim W_4 = 14 = \dim \mathfrak{g}_2`$), an unscreened Fano plane embeds into the interior, activating a non-associative $3$-cocycle whose symmetric defect acts as a constructive generator—breaking orthogonal invariance and cascading into the full Chevalley basis of $`\mathfrak{sl}(2^n - 2)`$ and its unitary extension $`\mathfrak{u}(2^n - 2)`$.

Instead of infinite additive successor chains ($`0 \to S(0) \to S(S(0)) \dots`$), this framework constructs arithmetic and geometry inside a **doubly-punctured boolean hypercube** $`I_n = \mathbb{F}_2^n \setminus \{0, \omega\}`$ ($`\omega = (1,\dots,1)`$, $`|I_n| = 2^n - 2`$) bounded by two absorbing poles—the vacuum $0$ and the antipode $`\omega`$. Elementary acts are **bit-axis inversions** ($`0 \leftrightarrow 1`$) with **boundary absorption** ($`\bot`$) upon hitting the poles, bridging four mathematical domains into a single machine-checked architecture on the pure Lean 4 core (**Init**):

1. **Non-Peano Boundary Inversion Arithmetic & Shifted Magmas** (*ShiftedMagma*, *TriBit*):
   * Three-valued inversion carrier $`\{0, 1, \bot\}`$ ($`\mathbb{Z}_2^0`$) where double inversion is an identity ($`\neg\neg x = x`$) and poles absorb trajectories ($`x \oplus 2^a \in \{0, \omega\} \implies \bot`$).
   * Non-associative deformations $`a \circ_\varepsilon b = ab + \varepsilon|a-b|`$ and mirror magmas $`a \star_\varepsilon b = ab + \varepsilon(a-b)`$, complete Diophantine classification of **associativity islands** (*primitive_ray_full_assoc*), and global linearization No-Go theorems (*no_global_associative_relabeling*).
2. **Projective Horizon Dynamics & Catalan Renormalization** (*Chronogenesis*):
   * Observer dynamics on the punctured projective horizon $`\mathrm{PG}(n-1, 2) \setminus \{\omega\}`$ (and modulo $`|\mathrm{PG}(2, q)| = q^2 + q + 1`$), vacuum history reset (*vacuum_absorbs_history*), and exact Catalan tree charge convergence (*countTreeCharges_eq_cnt*, *linOp_eigenVec_exact*).
3. **Projective Fano Threshold at $n = 4$ & 3-Cocycle Tomography** (*TwistedCliffordN4*, *GeneralParity*, *GaugeRecovery*):
   * **Dimensional Screening ($n = 3$):** Since $`\dim W_3 = 2^3 - 2 = 6 < 7 = |\mathrm{PG}(2, 2)|`$, every 7-point Fano configuration collides with a boundary pole $`\bot`$ (*no_fano_in_W3*).
   * **Dimensional Breakthrough ($n \ge 4$):** At $n = 4$ ($`\dim W_4 = 14 = \dim \mathfrak{g}_2`$), an unscreened Fano plane $`\mathrm{PG}(2, 2)`$ embeds into $I_n$ (*fanoEmbeddingGe4*), unlocking non-associative 3-cocycle tomography (*recoverDefect_eq_coboundary3*).
4. **Three-Phase Cohomological Rank-Jump Cascades & Universal Lie Algebras** (*RankJump*, *SlGeneration*, *Z4Transition*, *SkewTransport*, *BridgeCliffordSl*, *CohomologicalRankJump*):
   * Exact symmetry-breaking hierarchy for the deformed family $`T_{k,\varepsilon}(x,y) = (-1)^{\varepsilon x_0 y_0 + x_0 y_1 \cdots y_k}`$ ($k \ge 2$, $`\varepsilon \in \{0, 1\}`$) and parity form $`D_{x,x} = (-1)^{|x|}`$ ($x \in I_n$) of signature:

$$(p_n, q_n) = \left(2^{n-1} - \frac{3 + (-1)^n}{2},\; 2^{n-1} - \frac{1 - (-1)^n}{2}\right)$$

   * **Phase I (Boundary Screening):** Subcritical regime ($3 \le n \le k+1$ or $`\partial F \equiv +1`$) $`\implies \mathfrak{g}_n^{\mathbb{Q}}(T_{k,0}) = \mathfrak{so}(2^n - 2, \mathbb{Q})`$.
   * **Phase II (Split Pseudo-Orthogonal):** Pure multiplicative twist $`T_{k,0}`$ ($`\varepsilon = 0`$, $n \ge k+2$) preserving $`X^T D + D X = 0`$ $`\implies \mathfrak{g}_n^{\mathbb{Q}}(T_{k,0}) = \mathfrak{so}(p_n, q_n, \mathbb{Q})`$ of dimension $`\binom{2^n-2}{2}`$ (e.g., $`\mathfrak{so}(6, 8)`$ of dimension $91$ at $n = 4, k = 2$).
   * **Phase III (Special Linear & Unitary Cascade):** Parity-breaking twist $`T_{k,1}`$ ($`\varepsilon = 1`$, $n \ge k+2$, e.g., $`T_{2,1}(x,y) = (-1)^{x_0 y_0 + x_0 y_1 y_2}`$) breaking $`X^T D + D X \neq 0`$ $`\implies`$ full Chevalley basis $`\{E_{x,y}\}_{x \neq y} \cup \{E_{y,y} - E_{x,x}\}_{x \neq y}`$ of $`\mathfrak{sl}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}])`$ (dimension $195$ at $n = 4$) and unitary extension over $`\mathbb{Z}[\tfrac{1}{2}, i]`$:

$$\mathfrak{so}(2^n - 2) \xrightarrow{\partial F = -1,\; X^T D + DX = 0} \mathfrak{so}(p_n, q_n) \xrightarrow{X^T D + DX \neq 0} \mathfrak{sl}\!\left(2^n - 2, \mathbb{Z}\!\left[\tfrac{1}{2}\right]\right) \xrightarrow{\mathrm{Tr}(S_{u,v}^2) = 2 > 0} \mathfrak{gl}\!\left(2^n - 2, \mathbb{Z}\!\left[\tfrac{1}{2}\right]\right) \xrightarrow{\mathrm{Sym} \mapsto i\mathrm{Sym}} \mathfrak{u}\!\left(2^n - 2, \mathbb{Z}\!\left[\tfrac{1}{2}, i\right]\right)$$

---

## Verification Standards

> [!NOTE]
> ### 🔵 Pure Lean 4 Init Core & Audit Guarantees
> * **Zero External Dependencies:** No Mathlib, no external packages — every theorem is verified directly against the Lean 4 **Init** kernel specified in [**lean-toolchain**](lean-toolchain).
> * **Strict CI Gate:** Automated verification checks zero *sorry* / *admit*, zero custom axioms beyond standard *[propext, Classical.choice, Quot.sound]*, and zero linter warnings (`-DwarningAsError=true`).
> * **Local Verification:** Run `lean Z4Transition.lean`, `lean SlGeneration.lean`, `lean SkewTransport.lean`, `lean BridgeCliffordSl.lean`, or `lean CohomologicalRankJump.lean` directly from the repository root.

---

## Verified Modules & Architecture

> [!TIP]
> ### 🟢 [Z4Transition.lean](Z4Transition.lean) — От кубического пробоя $`\mathfrak{so}(W_n)`$ к псевдоортогональной $`\mathfrak{so}(p_n, q_n)`$ и унитарной алгебре $`\mathfrak{u}(2^n - 2)`$ над $`\mathbb{Z}[\tfrac{1}{2}, i]`$ · **VERIFIED**
> Автономный модуль на чистом ядре Lean 4 (**Init**, **Zero-Mathlib**, **Zero-Sorry**), формализующий спектр коммутаторов, симметрический дефект и унитарное расширение на выколотом гиперкубе $`I_n = \mathbb{F}_2^n \setminus \{0, \omega\}`$ при $n \ge 4$:
> 1. **Калибровочная инвариантность и спектр коммутатора** (*coboundary3_applyGauge*, *matComm_LR_entry_spectrum*): Доказана инвариантность 3-кограницы $`\partial F`$ относительно произвольных знаковых замен базиса и точная локализация элементов $`[L_a^{(F)}, R_b^{(F)}]`$ в множестве $`\{0, \pm 1, \pm 2\}`$.
> 2. **Конструктивный пробой компактной $`\mathfrak{so}(2^n - 2)`$ и положительный след квадрата дефекта** (*cubicCochain_symDefect_and_escapes_so*, *cubic_C2_symPart_trace_sq_ne_zero*): Для кубического твиста $`T_{2,0}(x,y) = (-1)^{x_0 y_1 y_2}`$ при всех $n \ge 4$ второй коммутатор $`C_2 = [[L_0, R_2], L_1]`$ приобретает ненулевую симметрическую часть $`S_2 = C_2 + C_2^T`$ в антидиагональных блоках чётности с компонентой $`S_2(2,3) = 6`$, выводя алгебру из компактной $`\mathfrak{so}(2^n - 2)`$ в расщеплённую псевдоортогональную форму $`\mathfrak{so}(p_n, q_n)`$ размерности $`\binom{2^n-2}{2}`$ (включая $`\mathfrak{so}(6, 8)`$ размерности $91$ при $n = 4$), а её квадрат в ассоциативной оболочке имеет строго положительный след $`\mathrm{tr}(S_2^2) > 0`$.
> 3. **Унитаризация над $`\mathbb{Z}[\tfrac{1}{2}, i]`$ ($`\mathbb{Z}_4 = \{\pm 1, \pm i\}`$) и замкнутость $`\mathfrak{u}(2^n - 2)`$** (*smulI_isSkewHermitian_of_symm*, *cmatComm_isSkewHermitian*): Доказано вложение $`\mathfrak{so}(W_n) \subset \mathfrak{u}(W_n)`$, косоэрмитовость операторов $`i \cdot S`$ (включая $`i \cdot S_2^2`$ с ненулевым мнимым следом) и замкнутость косоэрмитовых матриц относительно скобки Ли над гауссовыми целыми.
>
> 🔗 **[Z4Transition.lean](Z4Transition.lean)**

> [!TIP]
> ### 🟢 [SlGeneration.lean](SlGeneration.lean) — Порождение базиса Шевалле $`\mathfrak{sl}(m)`$ из симметрического дефекта · **VERIFIED**
> Автономный модуль на чистом ядре Lean 4 (**Init**, **Zero-Mathlib**, **Zero-Sorry**, стандартные аксиомы *[propext, Classical.choice, Quot.sound]*), формализующий переход к полной специальной линейной алгебре $`\mathfrak{sl}(m)`$ при появлении ненулевого симметрического дефекта, нарушающего $D$-инвариантность:
> 1. **Экстракция чистого симметрического корня** (*extract_symRoot_from_equal_entries*, *exists_free_triple_ge5*): Для любой размерности $m \ge 5$ (покрывающей все $I_n$ при $n \ge 3$, где $`m = 2^n - 2 \ge 6`$) и матрицы дефекта $M$ с ненулевым симметрическим ребром $`M_{u,v} = M_{v,u} \ne 0`$ и изолированными строками/столбцами $w, w'$ тройной коммутатор с $`\mathfrak{so}(m)`$ выделяет корень $`M_{u,v} \cdot S_{w,z}`$.
> 2. **Транзитивное замыкание и базис Шевалле** (*full_chevalley_basis_in_alg*, *full_chevalley_from_matrix_defect*): Подалгебра Ли *InDefectLieAlg* содержит все $`m(m-1)`$ корневых единиц $`2c \cdot E_{x,y}`$ ($`x \neq y`$) и картановские диагонали $`2c \cdot H_{y,x} = 2c(E_{y,y} - E_{x,x})`$, порождая над $`\mathbb{Z}[\tfrac{1}{2}]`$ полный базис Шевалле $`\mathfrak{sl}(m, \mathbb{Z}[\tfrac{1}{2}])`$.
> 3. **Строгая бесследовость и отделение центра** (*trace_zero_of_in_alg*, *id_not_in_span*): Доказано $`\mathrm{tr}(X) = 0`$ для всех матриц подалгебры и строгое отделение единичной матрицы $`I_m \notin \mathrm{InDefectLieAlg}`$ при $m > 0$.
>
> 🔗 **[SlGeneration.lean](SlGeneration.lean)**

> [!TIP]
> ### 🟢 [SkewTransport.lean](SkewTransport.lean) & [BridgeCliffordSl.lean](BridgeCliffordSl.lean) — Конструктивный транспорт вращений, экваториальная склейка и мосты генерации $`\mathfrak{sl}(2^n - 2)`$ · **VERIFIED**
> Автономные модули на чистом ядре **Init** (**Zero-Mathlib**, **Zero-Sorry**), закрывающие конструктивный вывод графа вращений и мостов базиса Шевалле непосредственно из граничного поглощения на полюсах $`\{0, \omega\}`$:
> 1. **Полная связность базы $n = 4$ для обеих ветвей ($`\varepsilon = 0`$ и $`\varepsilon = 1`$)** (*reach14_all*, *sl4_reach_all*, *sl4_full_chevalley*): Без внешнего импорта $`\mathfrak{so}(14)`$ доказана диадическая связность всех 14 вершин базы $n = 4$ и порождение полного базиса Шевалле $`E_{x,y}, H_{y,x}`$ для коцепей $`T_{2,0}`$ и $`T_{2,1}`$.
> 2. **Полукубические гомоморфизмы и экваториальная склейка слоёв $`W_n \to W_{n+1}`$** (*liftLower_comm*, *liftUpper_comm*, *equator_low_skew_edge*, *equator_high_skew_edge*, *reach_succ_of_halves_and_diag*): Доказаны изоляция нижнего и верхнего полукубов, сохранение скобки Ли при блочном подъёме и прикрепление экваториальных точек $`2^n - 1, 2^n`$ для произвольного $n \ge 4$.
> 3. **Единичный корень Фазы III и безусловная бесследовость** (*slTwist_breaks_D_invariance*, *comm_R2_elemSkew13_eq_elemSym53*, *slTwist_generates_dyadic_chevalley_basis_for_all_n_ge_4*, *trace_zero_of_cliffordLieAlg*): Доказаны нарушение $D$-инвариантности коцепи $`T_{2,1}`$ при всех $n \ge 4$, точное тождество единичного симметрического корня $`[R_2^{(T_{2,1})}, A_{1,3}] = 1 \cdot S_{5,3}`$ и порождение диадического базиса Шевалле $`2 \cdot E_{x,y}`$ внутри бесследовой алгебры $`\mathfrak{sl}(2^n - 2)`$.
>
> 🔗 **[SkewTransport.lean](SkewTransport.lean)** · **[BridgeCliffordSl.lean](BridgeCliffordSl.lean)**

> [!IMPORTANT]
> ### 🟣 [CohomologicalRankJump.lean](CohomologicalRankJump.lean) — Безусловная теорема о когомологическом фазовом переходе для всех $n \ge 4$ · **IN PROGRESS**
> Финальный автономный модуль на чистом ядре **Init**, объединяющий индуктивный транспорт и мостовую редукцию без условных гипотез:
> * **Индуктивная связность ветви $`\varepsilon = 1`$ ($`n \to n + 1`$):** Перенос экваториальной склейки полукубов *reach_succ_of_halves_and_diag* на коцепь $`T_{2,1}`$ (*slTwistCochainGe4*) для всех $n \ge 4$.
> * **Унификация диадического замыкания ($2^k$):** Согласование масштабов $2^k$ между транспортным слоем вращений и мостом генерации корней для безусловного вывода базиса Шевалле $`\mathfrak{sl}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}])`$ и унитарной оболочки $`\mathfrak{u}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}, i])`$ при любом $n \ge 4$.
>
> 🔗 **[CohomologicalRankJump.lean](CohomologicalRankJump.lean)**

---

## License

This project is licensed under the **[MIT License](LICENSE.txt)** — see below for details:

```text
MIT License

Copyright (c) 2026 Alexander Kritov and Alexey Mokhov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
