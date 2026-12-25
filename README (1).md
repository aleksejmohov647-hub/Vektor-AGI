# Non-Peano Boundary Inversion Arithmetic & Universal Lie Algebras

| CI Status | Core | Dependencies | Axioms |
| :---: | :---: | :---: | :---: |
| [🟢 **GitHub Actions**](../../actions) | [🔵 **Lean 4 Init**](./lean-toolchain) | [🟢 **Zero Mathlib**](#verification-standards) | [🟢 **Zero Sorry**](#verification-standards) |

> **Repository Navigation:**  
> [🟢 **Z4Transition.lean**](./Z4Transition.lean) · [🟢 **SlGeneration.lean**](./SlGeneration.lean) · [🟣 **SkewTransport.lean**](./SkewTransport.lean) · [🟣 **BridgeCliffordSl.lean**](./BridgeCliffordSl.lean) · [⚙️ **lean-toolchain**](./lean-toolchain)

**Formally verified foundations of Non-Peano Boundary Inversion Arithmetic $\lbrace 0, 1, \bot \rbrace$ and three-phase dimensional transitions in Lean 4 (Zero-Mathlib, Zero-Sorry).**

Instead of infinite additive successor chains ($0 \to S(0) \to S(S(0)) \dots$), this framework constructs arithmetic and geometry inside a **doubly-punctured boolean hypercube** $W_n = \mathbb{F}_2^n \setminus \lbrace 0, \omega \rbrace$ bounded by two absorbing poles—the vacuum $0$ and the antipode $\omega = 2^n - 1$. Elementary acts are **bit-axis inversions** ($0 \leftrightarrow 1$) with **boundary absorption** ($\bot$) upon hitting the poles, bridging four mathematical domains into a single machine-checked architecture on the pure Lean 4 core (**Init**):

1. **Non-Peano Boundary Inversion Arithmetic & Shifted Magmas** (*ShiftedMagma*, *TriBit*):
   * Three-valued inversion carrier $\lbrace 0, 1, \bot \rbrace$ ($\mathbb{Z}_2^0$) where double inversion is an identity ($\neg\neg x = x$) and poles absorb trajectories ($x \oplus 2^a \in \lbrace 0, \omega \rbrace \implies \bot$).
   * Non-associative deformations $a \circ_\varepsilon b = ab + \varepsilon|a-b|$ and mirror magmas $a \star_\varepsilon b = ab + \varepsilon(a-b)$, complete Diophantine classification of **associativity islands** (*primitive_ray_full_assoc*), and global linearization No-Go theorems (*no_global_associative_relabeling*).
2. **Projective Horizon Dynamics & Catalan Renormalization** (*Chronogenesis*):
   * Observer dynamics on the punctured projective horizon $\mathrm{PG}(n-1, 2) \setminus \lbrace \omega \rbrace$ (and modulo $|\mathrm{PG}(2, q)| = q^2 + q + 1$), vacuum history reset (*vacuum_absorbs_history*), and exact Catalan tree charge convergence (*countTreeCharges_eq_cnt*, *linOp_eigenVec_exact*).
3. **Projective Fano Threshold at $n = 4$ & 3-Cocycle Tomography** (*TwistedCliffordN4*, *GeneralParity*, *GaugeRecovery*):
   * **Dimensional Screening ($n = 3$):** Since $\dim W_3 = 2^3 - 2 = 6 < 7 = |\mathrm{PG}(2, 2)|$, every 7-point Fano configuration collides with a boundary pole $\bot$ (*no_fano_in_W3*).
   * **Dimensional Breakthrough ($n \ge 4$):** At $n = 4$ ($\dim W_4 = 14 = \dim \mathfrak{g}_2$), an unscreened Fano plane $\mathrm{PG}(2, 2)$ embeds into $W_n$ (*fanoEmbeddingGe4*), unlocking non-associative 3-cocycle tomography (*recoverDefect_eq_coboundary3*).
4. **Three-Phase Cohomological Rank-Jump Cascades & Universal Lie Algebras** (*RankJump*, *SlGeneration*, *Z4Transition*):
   * Exact symmetry-breaking hierarchy governed by 3-coboundary non-triviality ($\partial F \not\equiv +1$) and parity-form invariance ($X^T D + D X = 0$ for $D_{xx} = (-1)^{|x|}$):
     * **Phase I (Compact Orthogonal):** Associative / subcritical regime ($\partial F \equiv +1$ or $n \le k+1$) $\implies \mathfrak{g}_n(F) \subseteq \mathfrak{so}(2^n - 2)$.
     * **Phase II (Split Pseudo-Orthogonal):** Pure multiplicative twist ($F(x,y) = (-1)^{x_0 y_1 \cdots y_k}$, $\varepsilon = 0$, $n \ge k+2$) preserving $X^T D + D X = 0$ $\implies \mathfrak{g}_n(F) = \mathfrak{so}(2^{n-1}-1, 2^{n-1}-1)$ of dimension $\binom{2^n-2}{2}$ (e.g., $\mathfrak{so}(7, 7)$ of dimension $91$ at $n = 4$).
     * **Phase III (Special Linear & Unitary Cascade):** Parity-breaking twist $F_{k,1}(x,y) = (-1)^{\varepsilon x_0 y_0 + x_0 y_1 \cdots y_k}$ with $\varepsilon = 1$ (e.g., $F(x,y) = (-1)^{x_0 y_0 + x_0 y_1 y_2}$ at $k = 2$, $n \ge k+2$) breaking $X^T D + D X = 0$ $\implies$ full Chevalley basis of $\mathfrak{sl}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}])$ and unitary extension over $\mathbb{Z}[i]$:

$$\mathfrak{so}(2^n - 2) \xrightarrow{\partial F = -1,\; X^T D + DX = 0} \mathfrak{so}(2^{n-1}-1, 2^{n-1}-1) \xrightarrow{X^T D + DX \ne 0} \mathfrak{sl}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}]) \xrightarrow{\mathrm{Tr}(S^2) > 0} \mathfrak{gl}(2^n - 2) \xrightarrow{\mathbb{Z}_4} \mathfrak{u}(2^n - 2, \mathbb{Z}[i])$$

---

## Verification Standards

> [!NOTE]
> ### 🔵 Pure Lean 4 Init Core & Audit Guarantees
> * **Zero External Dependencies:** No Mathlib, no external packages — every theorem is verified directly against the Lean 4 **Init** kernel specified in [**lean-toolchain**](./lean-toolchain).
> * **Strict CI Gate:** Automated verification checks zero *sorry* / *admit*, zero custom axioms beyond standard *[propext, Classical.choice, Quot.sound]*, and zero linter warnings (`-DwarningAsError=true`).
> * **Local Verification:** Run `lean Z4Transition.lean`, `lean SlGeneration.lean`, `lean SkewTransport.lean`, or `lean BridgeCliffordSl.lean` directly from the repository root.

---

## Verified Modules & Architecture

> [!TIP]
> ### 🟢 [Z4Transition.lean](./Z4Transition.lean) — От кубического пробоя $\mathfrak{so}(W_n)$ к псевдоортогональной $\mathfrak{so}(2^{n-1}-1, 2^{n-1}-1)$ и унитарной алгебре $\mathfrak{u}(2^n - 2)$ над $\mathbb{Z}[i]$ · **VERIFIED**
> Автономный модуль на чистом ядре Lean 4 (**Init**, **Zero-Mathlib**, **Zero-Sorry**), формализующий спектр коммутаторов, симметрический дефект и унитарное расширение на выколотом гиперкубе $W_n = \mathbb{F}_2^n \setminus \lbrace 0, \omega \rbrace$ при $n \ge 4$:
> 1. **Калибровочная инвариантность и спектр коммутатора** (*coboundary3_applyGauge*, *matComm_LR_entry_spectrum*): Доказана инвариантность 3-кограницы $\partial F$ относительно произвольных знаковых замен базиса и точная локализация элементов $[L_a^{(F)}, R_b^{(F)}]$ в множестве $\lbrace 0, \pm 1, \pm 2 \rbrace$.
> 2. **Конструктивный пробой компактной $\mathfrak{so}(2^n - 2)$ и положительный след квадрата дефекта** (*cubicCochain_symDefect_and_escapes_so*, *cubic_C2_symPart_trace_sq_ne_zero*): Для кубического твиста $D_{0,1,2}(x,y) = (-1)^{x_0 y_1 y_2}$ при всех $n \ge 4$ второй коммутатор $C_2 = [[L_0, R_2], L_1]$ приобретает ненулевую симметрическую часть $S_2 = C_2 + C_2^T$ в антидиагональных блоках чётности с компонентой $S_2(2,3) = 6$, выводя алгебру из компактной $\mathfrak{so}(2^n - 2)$ в максимально расщеплённую псевдоортогональную форму $\mathfrak{so}(2^{n-1}-1, 2^{n-1}-1)$ (размерности $\binom{2^n-2}{2}$), а её квадрат в ассоциативной оболочке имеет строго положительный след $\mathrm{tr}(S_2^2) > 0$.
> 3. **Унитаризация над $\mathbb{Z}[i]$ ($\mathbb{Z}_4 = \lbrace \pm 1, \pm i \rbrace$) и замкнутость $\mathfrak{u}(2^n - 2)$** (*smulI_isSkewHermitian_of_symm*, *cmatComm_isSkewHermitian*): Доказано вложение $\mathfrak{so}(W_n) \subset \mathfrak{u}(W_n)$, косоэрмитовость операторов $i \cdot S$ (включая $i \cdot S_2^2$ с ненулевым мнимым следом) и замкнутость косоэрмитовых матриц относительно скобки Ли над гауссовыми целыми $\mathbb{Z}[i]$.
>
> 🔗 **[Открыть код Z4Transition.lean](./Z4Transition.lean)**

> [!TIP]
> ### 🟢 [SlGeneration.lean](./SlGeneration.lean) — Порождение базиса Шевалле $\mathfrak{sl}(m)$ из симметрического дефекта · **VERIFIED**
> Автономный модуль на чистом ядре Lean 4 (**Init**, **Zero-Mathlib**, **Zero-Sorry**, стандартные аксиомы *[propext, Classical.choice, Quot.sound]*), формализующий переход к полной специальной линейной алгебре $\mathfrak{sl}(m)$ при появлении ненулевого симметрического дефекта, нарушающего $D$-инвариантность:
> 1. **Экстракция чистого симметрического корня** (*extract_symRoot_from_equal_entries*, *exists_free_triple_ge5*): Для любой размерности $m \ge 5$ (покрывающей все $W_n$ при $n \ge 3$, где $m = 2^n - 2 \ge 6$) и матрицы дефекта $M$ с ненулевым симметрическим ребром $M_{u,v} = M_{v,u} \ne 0$ и изолированными строками/столбцами $w, w'$ тройной коммутатор с $\mathfrak{so}(m)$ выделяет корень $M_{u,v} \cdot S_{w,z}$.
> 2. **Транзитивное замыкание и базис Шевалле** (*full_chevalley_basis_in_alg*, *full_chevalley_from_matrix_defect*): Подалгебра Ли *InDefectLieAlg* содержит все $m(m-1)$ корневых единиц $2c \cdot E_{x,y}$ ($x \ne y$) и картановские диагонали $2c \cdot H_{y,x} = 2c(E_{y,y} - E_{x,x})$, порождая над $\mathbb{Z}[1/2]$ полный базис Шевалле $\mathfrak{sl}(m, \mathbb{Z}[1/2])$.
> 3. **Строгая бесследовость и отделение центра** (*trace_zero_of_in_alg*, *id_not_in_span*): Доказано $\mathrm{tr}(X) = 0$ для всех матриц подалгебры и строгое отделение единичной матрицы $I_m \notin \mathrm{InDefectLieAlg}$ при $m > 0$.
>
> 🔗 **[Открыть код SlGeneration.lean](./SlGeneration.lean)**

> [!IMPORTANT]
> ### 🟣 [SkewTransport.lean](./SkewTransport.lean) & [BridgeCliffordSl.lean](./BridgeCliffordSl.lean) — Вывод графа вращений и трёхфазных мостов $\mathfrak{so}(2^{n-1}-1, 2^{n-1}-1) \to \mathfrak{sl}(2^n - 2)$ · **IN PROGRESS**
> Автономные модули на чистом ядре **Init**, закрывающие конструктивный вывод транспортного слоя и мостов генерации непосредственно из граничного поглощения на полюсах $\lbrace 0, \omega \rbrace$:
> * **Связность базы $n = 4$ и экваториальная склейка слоёв** (*reach4_all*, *equator_low_skew_edge*, *equator_high_skew_edge* — **VERIFIED**): Полностью доказана диадическая связность всех 14 вершин базы $n = 4$ и присоединение экваториальных точек $2^n - 1, 2^n$ к нижнему и верхнему полукубам для произвольного $n \ge 4$.
> * **Символьный перенос на полюсе и безусловная бесследовость** (*comm_compressedL_elemSkew_pole*, *trace_zero_of_cliffordLieAlg* — **VERIFIED**): Доказан двусторонний перенос между кососимметрическим и симметрическим секторами вдоль полюсов и вложение *CliffordLieAlg n F* $\subseteq \mathfrak{sl}(2^n - 2)$.
> * **Полукубическая редукция коммутаторов** (*matComm_liftLower_of_supp_isolated*, *matComm_liftUpper_of_supp_isolated* — **VERIFIED**): Доказана редукция матричных коммутаторов при подъёме операторов на нижний и верхний полукубы $W_{n+1}$ с сохранением носителя.
> * **Следующий этап:** Завершение индуктивной склейки оболочки Ли $n \to n + 1$ вдоль оси $0$ и перекрёстного моста $L_n$ для псевдоортогональной ветви $\mathfrak{so}(2^{n-1}-1, 2^{n-1}-1)$ ($\varepsilon = 0$) и добавление блока для коцепи с нарушением $D$-формы ($\varepsilon = 1$, единичный корень $[R_2, A_{1,3}] = S_{5,3}$) для полного замыкания $\mathfrak{sl}(2^n - 2, \mathbb{Z}[1/2])$.
>
> 🔗 **[Открыть код SkewTransport.lean](./SkewTransport.lean)** · **[Открыть код BridgeCliffordSl.lean](./BridgeCliffordSl.lean)**
