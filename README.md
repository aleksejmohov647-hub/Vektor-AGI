# Non-Peano Boundary Inversion Arithmetic & Universal Lie Algebras

| CI Status | Core | Dependencies | Axioms |
| :---: | :---: | :---: | :---: |
| [🟢 **GitHub Actions**](../../actions) | [🔵 **Lean 4 Init**](./lean-toolchain) | [🟢 **Zero Mathlib**](#-verification-standards) | [🟢 **Zero Sorry**](#-verification-standards) |

> **Repository Navigation:**  
> [🟢 **Z4Transition.lean**](./Z4Transition.lean) · [🟢 **SlGeneration.lean**](./SlGeneration.lean) · [🟣 **SkewTransport.lean**](./SkewTransport.lean) · [🟣 **BridgeCliffordSl.lean**](./BridgeCliffordSl.lean) · [⚙️ **lean-toolchain**](./lean-toolchain)

**Formally verified foundations of Non-Peano Boundary Inversion Arithmetic $\lbrace 0, 1, \bot \rbrace$ and dimensional phase transitions in Lean 4 (Zero-Mathlib, Zero-Sorry).**

Instead of infinite additive successor chains ($0 \to S(0) \to S(S(0)) \dots$), this framework constructs arithmetic and geometry inside a **doubly-punctured boolean hypercube** $W_n = \mathbb{F}_2^n \setminus \lbrace 0, \omega \rbrace$ bounded by two absorbing poles—the vacuum $0$ and the antipode $\omega = 2^n - 1$. Elementary acts are **bit-axis inversions** ($0 \leftrightarrow 1$) with **boundary absorption** ($\bot$) upon hitting the poles, bridging four mathematical domains into a single machine-checked architecture on the pure Lean 4 core (**Init**):

1. **Non-Peano Boundary Inversion Arithmetic & Shifted Magmas** (*ShiftedMagma*, *TriBit*):
   * Three-valued inversion carrier $\lbrace 0, 1, \bot \rbrace$ ($\mathbb{Z}_2^0$) where double inversion is an identity ($\neg\neg x = x$) and poles absorb trajectories ($x \oplus 2^a \in \lbrace 0, \omega \rbrace \implies \bot$).
   * Non-associative deformations $a \circ_\varepsilon b = ab + \varepsilon|a-b|$ and mirror magmas $a \star_\varepsilon b = ab + \varepsilon(a-b)$, complete Diophantine classification of **associativity islands** (*primitive_ray_full_assoc*), and global linearization No-Go theorems (*no_global_associative_relabeling*).
2. **Projective Horizon Dynamics & Catalan Renormalization** (*Chronogenesis*):
   * Observer dynamics on the punctured projective horizon $\mathrm{PG}(n-1, 2) \setminus \lbrace \omega \rbrace$ (and modulo $|\mathrm{PG}(2, q)| = q^2 + q + 1$), vacuum history reset (*vacuum_absorbs_history*), and exact Catalan tree charge convergence (*countTreeCharges_eq_cnt*, *linOp_eigenVec_exact*).
3. **Projective Fano Threshold at $n = 4$ & 3-Cocycle Tomography** (*TwistedCliffordN4*, *GeneralParity*, *GaugeRecovery*):
   * **Dimensional Screening ($n = 3$):** Since $\dim W_3 = 2^3 - 2 = 6 < 7 = |\mathrm{PG}(2, 2)|$, every 7-point Fano configuration collides with a boundary pole $\bot$ (*no_fano_in_W3*).
   * **Dimensional Breakthrough ($n \ge 4$):** At $n = 4$ ($\dim W_4 = 14 = \dim \mathfrak{g}_2$), an unscreened Fano plane $\mathrm{PG}(2, 2)$ embeds into $W_n$ (*fanoEmbeddingGe4*), unlocking non-associative 3-cocycle tomography (*recoverDefect_eq_coboundary3*).
4. **Cohomological Rank-Jump Cascades & Universal Lie Algebras** (*RankJump*, *SlGeneration*, *Z4Transition*):
   * Symmetry breaking of the associative Clifford regime ($\mathfrak{so}/\mathfrak{su}$) into full universal Lie algebras over $\mathbb{Z}[\tfrac{1}{2}]$ and $\mathbb{Z}[i]$:

$$\mathfrak{so}(2^n - 2) \xrightarrow{\partial F = -1} \mathfrak{sl}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}]) \xrightarrow{\mathrm{Tr}(S^2) > 0} \mathfrak{gl}(2^n - 2) \xrightarrow{\mathbb{Z}_4} \mathfrak{u}(2^n - 2, \mathbb{Z}[i])$$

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
> ### 🟢 [Z4Transition.lean](./Z4Transition.lean) — От кубического пробоя $\mathfrak{so}(W_n)$ к унитарной алгебре $\mathfrak{u}(2^n - 2)$ над $\mathbb{Z}[i]$ · **VERIFIED**
> Автономный модуль на чистом ядре Lean 4 (**Init**, **Zero-Mathlib**, **Zero-Sorry**), формализующий полный динамический каскад расширения алгебры Ли на выколотом гиперкубе $W_n = \mathbb{F}_2^n \setminus \lbrace 0, \omega \rbrace$ при $n \ge 4$:
> 1. **Калибровочная инвариантность и спектр коммутатора** (*coboundary3_applyGauge*, *matComm_LR_entry_spectrum*): Доказана инвариантность 3-кограницы $\partial F$ относительно произвольных знаковых замен базиса и точная локализация элементов $[L_a^{(F)}, R_b^{(F)}]$ в множестве $\lbrace 0, \pm 1, \pm 2 \rbrace$.
> 2. **Конструктивный пробой $\mathfrak{so}(2^n - 2)$ и выход в $\mathfrak{gl}(2^n - 2)$** (*cubicCochain_symDefect_and_escapes_so*, *cubic_C2_symPart_trace_sq_ne_zero*): Для кубического твиста $D_{0,1,2}(x,y) = (-1)^{x_0 y_1 y_2}$ при всех $n \ge 4$ второй коммутатор $C_2 = [[L_0, R_2], L_1]$ приобретает ненулевую симметрическую часть $S_2 = C_2 + C_2^T$ с компонентой $S_2(2,3) = 6$, а её квадрат имеет строго положительный след $\mathrm{tr}(S_2^2) > 0$.
> 3. **Унитаризация над $\mathbb{Z}[i]$ ($\mathbb{Z}_4 = \lbrace \pm 1, \pm i \rbrace$) и замкнутость $\mathfrak{u}(2^n - 2)$** (*smulI_isSkewHermitian_of_symm*, *cmatComm_isSkewHermitian*): Доказано вложение $\mathfrak{so}(W_n) \subset \mathfrak{u}(W_n)$, косоэрмитовость операторов $i \cdot S$ (включая $i \cdot S_2^2$ с ненулевым мнимым следом) и замкнутость косоэрмитовых матриц относительно скобки Ли над гауссовыми целыми $\mathbb{Z}[i]$.
>
> 🔗 **[Открыть код Z4Transition.lean](./Z4Transition.lean)**

> [!TIP]
> ### 🟢 [SlGeneration.lean](./SlGeneration.lean) — Порождение базиса Шевалле $\mathfrak{sl}(m)$ из симметрического дефекта · **VERIFIED**
> Автономный модуль на чистом ядре Lean 4 (**Init**, **Zero-Mathlib**, **Zero-Sorry**, стандартные аксиомы *[propext, Classical.choice, Quot.sound]*), формализующий переход от ортогональной алгебры $\mathfrak{so}(m)$ к полной специальной линейной алгебре $\mathfrak{sl}(m)$ при появлении ненулевого симметрического дефекта:
> 1. **Экстракция чистого симметрического корня** (*extract_symRoot_from_equal_entries*, *exists_free_triple_ge5*): Для любой размерности $m \ge 5$ (покрывающей все $W_n$ при $n \ge 3$, где $m = 2^n - 2 \ge 6$) и матрицы дефекта $M$ с ненулевым симметрическим ребром $M_{u,v} = M_{v,u} \ne 0$ и изолированными строками/столбцами $w, w'$ тройной коммутатор с $\mathfrak{so}(m)$ выделяет корень $M_{u,v} \cdot S_{w,z}$.
> 2. **Транзитивное замыкание и базис Шевалле** (*full_chevalley_basis_in_alg*, *full_chevalley_from_matrix_defect*): Подалгебра Ли *InDefectLieAlg* содержит все $m(m-1)$ корневых единиц $2c \cdot E_{x,y}$ ($x \ne y$) и картановские диагонали $2c \cdot H_{y,x} = 2c(E_{y,y} - E_{x,x})$, порождая над $\mathbb{Z}[1/2]$ полный базис Шевалле $\mathfrak{sl}(m, \mathbb{Z}[1/2])$.
> 3. **Строгая бесследовость и отделение центра** (*trace_zero_of_in_alg*, *id_not_in_span*): Доказано $\mathrm{tr}(X) = 0$ для всех матриц подалгебры и строгое отделение единичной матрицы $I_m \notin \mathrm{InDefectLieAlg}$ при $m > 0$.
>
> 🔗 **[Открыть код SlGeneration.lean](./SlGeneration.lean)**

> [!IMPORTANT]
> ### 🟣 [SkewTransport.lean](./SkewTransport.lean) & [BridgeCliffordSl.lean](./BridgeCliffordSl.lean) — Вывод графа вращений $\mathfrak{so}(2^n - 2)$ из граничного поглощения · **IN PROGRESS**
> Автономные модули на чистом ядре **Init**, закрывающие конструктивный вывод транспортного слоя *HasFullSkewTransport* (максимальность $\mathfrak{so}(m) \subset \mathfrak{sl}(m)$) непосредственно из граничного поглощения на полюсах $\lbrace 0, \omega \rbrace$:
> * **Символьный перенос на полюсе** (*comm_compressedL_elemSkew_pole*, *comm_compressedQ_elemSym_pole_entry*): Доказан двусторонний перенос между кососимметрическим ($\mathfrak{so}$) и симметрическим ($\mathfrak{p}$) секторами вдоль граничных полюсов куба для произвольной размерности $n$.
> * **Безусловная бесследовость** (*trace_compressedL_zero*, *trace_zero_of_cliffordLieAlg*): Доказано, что алгебра Ли *CliffordLieAlg n F*, порождённая сжатыми инверсиями $\lbrace L_a^{(F)}, R_b^{(F)} \rbrace$, лежит строго внутри $\mathfrak{sl}(2^n - 2)$.
> * **Следующий этап:** Завершение связности 14 вершин базы $n = 4$ и индуктивного подъёма $n \to n + 1$ для полного замыкания $\mathfrak{sl}(2^n - 2, \mathbb{Z}[1/2])$.
>
> 🔗 **[Открыть код SkewTransport.lean](./SkewTransport.lean)** · **[Открыть код BridgeCliffordSl.lean](./BridgeCliffordSl.lean)**
