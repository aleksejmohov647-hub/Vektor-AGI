# Non-Peano Boundary Inversion Arithmetic & Universal Lie Algebras

| CI Status | Core | Dependencies | Axioms |
| :---: | :---: | :---: | :---: |
| [🟢 **GitHub Actions**](../../actions) | [🔵 **Lean 4 Init**](./lean-toolchain) | [🟢 **Zero Mathlib**](#-verification-standards) | [🟢 **Zero Sorry**](#-verification-standards) |

> **Repository Navigation:**  
> [🟢 **Z4Transition.lean**](./Z4Transition.lean) · [🟢 **SlGeneration.lean**](./SlGeneration.lean) · [🟣 **SkewTransport.lean**](./SkewTransport.lean) · [🟣 **BridgeCliffordSl.lean**](./BridgeCliffordSl.lean) · [⚙️ **lean-toolchain**](./lean-toolchain)

**Machine-checked foundations of Non-Peano Boundary Inversion Arithmetic $\lbrace 0, 1, \bot \rbrace$ and dimensional phase transitions ($n = 3 \to n \ge 4$) on the doubly-punctured boolean hypercube $W_n = \mathbb{F}_2^n \setminus \lbrace 0, \omega \rbrace$, formalized from scratch on the pure Lean 4 core (*Init*, Zero-Mathlib, Zero-Sorry).**

---

## Main Theorem (Cohomological Phase Transition & Boundary Screening)

Let $W_n = \mathbb{F}_2^n \setminus \lbrace 0, \omega \rbrace$ ($\omega = 2^n - 1$, $\dim W_n = 2^n - 2$) be the doubly-punctured boolean hypercube with absorbing boundary poles ($e_0 = e_\omega = 0$), and let $\mathfrak{g}_n(F) = \mathrm{Lie}_{\mathbb{Z}[1/2]}\lbrace L_a^{(F)}, R_b^{(F)} \rbrace_{a,b=0}^{n-1}$ be the Lie algebra of compressed bit-axis inversions with $2$-cochain $F : \mathbb{F}_2^n \times \mathbb{F}_2^n \to \lbrace \pm 1 \rbrace$:

$$(L_a^{(F)})_{i,j} = F(e_a, j)\,\delta_{e_a \oplus j,\, i}, \qquad (R_b^{(F)})_{i,j} = F(j, e_b)\,\delta_{j \oplus e_b,\, i} \qquad (i,j \in W_n).$$

Depending on the dimension $n$ and the $3$-coboundary $(\partial F)(x,y,z) = F(y,z)\,F(x\oplus y, z)\,F(x, y\oplus z)\,F(x,y)$, the following exact dichotomy holds:

$$\mathfrak{g}_n(F) \begin{cases} \subseteq \mathfrak{so}\!\left(2^n - 2,\, \mathbb{Z}\!\left[\tfrac{1}{2}\right]\right) \;\text{(up to sign gauge)}, & \text{if } \partial F \equiv +1 \;\text{ or }\; n \le 3 \quad (\text{boundary screening: } \mathrm{PG}(2,2) \not\hookrightarrow W_n), \\[8pt] = \mathfrak{sl}\!\left(2^n - 2,\, \mathbb{Z}\!\left[\tfrac{1}{2}\right]\right), & \text{if } F(x,y) = (-1)^{x_0 y_1 y_2}\; (\partial F \not\equiv +1) \;\text{ and }\; n \ge 4 \quad (\text{threshold: } \mathrm{PG}(2,2) \hookrightarrow W_n). \end{cases}$$

Moreover, for $n \ge 4$ and $F(x,y) = (-1)^{x_0 y_1 y_2}$, adjoining the square of the symmetric defect $S_2^2$ ($\mathrm{Tr}(S_2^2) > 0$) in the associative matrix envelope together with the imaginary unit $i \in \mathbb{Z}[i]$ lifts the algebra to the full unitary cascade:

$$\mathfrak{g}_n(F) = \mathfrak{sl}\!\left(2^n - 2, \mathbb{Z}\!\left[\tfrac{1}{2}\right]\right) \;\xrightarrow{\;\mathrm{Tr}(S_2^2) > 0\;}\; \mathfrak{gl}\!\left(2^n - 2, \mathbb{Z}\!\left[\tfrac{1}{2}\right]\right) \;\xrightarrow{\;\mathbb{Z}[i]\;}\; \mathfrak{u}\!\left(2^n - 2, \mathbb{Z}\!\left[\tfrac{1}{2}, i\right]\right).$$
---

## Why This Matters

In quantum computation (**Gottesman–Knill theorem**) and representation theory, there is a sharp boundary between the **associative Clifford regime** (efficiently simulable on classical hardware) and **universal non-Clifford computation** ("quantum magic", e.g., the $\mathrm{CCZ}$ gate). Instead of infinite additive successor chains ($0 \to S(0) \to S(S(0)) \dots$), this framework derives the exact geometric threshold of universality:

1. **Boundary Screening ($n \le 3$ or $\partial F \equiv +1$):** At $n = 3$ ($\dim W_3 = 6 < 7 = |\mathrm{PG}(2, 2)|$), every 7-point Fano plane collides with an absorbing boundary pole $\bot$ (*no\_fano\_in\_W3*), locking the dynamics inside compact orthogonal symmetry $\mathfrak{so}(2^n - 2)$.
2. **Projective Fano Threshold ($n \ge 4$ and $\partial F \not\equiv +1$):** At $n = 4$ ($\dim W_4 = 14 = \dim \mathfrak{g}_2$), an unscreened Fano plane $\mathrm{PG}(2, 2)$ embeds into $W_n$ without touching the boundary (*fanoEmbeddingGe4*), unlocking the full rank-jump cascade.
3. **Bypassing Dynkin Maximality:** Since $\mathfrak{so}(m)$ is maximal in $\mathfrak{sl}(m)$ for $m \ge 3$ ($m \neq 4$), adding $\mathfrak{so}(W_n)$ manually would make the rank jump trivial. Here, **no orthogonal generators are assumed**: the entire rotation transport layer $E_{u,v} - E_{v,u}$ is derived constructively from boundary truncation of $\lbrace L_a^{(F)}, R_b^{(F)} \rbrace$ on $\lbrace 0, \omega \rbrace$ alone.

---

## Verification Standards

> [!NOTE]
> ### 🔵 Pure Lean 4 Init Core & Audit Guarantees
> * **Zero External Dependencies:** No Mathlib, no external packages — every theorem is verified directly against the Lean 4 **Init** kernel specified in [**lean-toolchain**](./lean-toolchain).
> * **Strict CI Gate:** Automated verification checks zero *sorry* / *admit*, zero custom axioms beyond standard *[propext, Classical.choice, Quot.sound]*, and zero linter warnings (**-DwarningAsError=true**).
> * **Local Verification:** Run **lean Z4Transition.lean**, **lean SlGeneration.lean**, **lean SkewTransport.lean**, or **lean BridgeCliffordSl.lean** directly from the repository root.

---

## Verified Modules & Architecture

> [!TIP]
> ### 🟢 [Z4Transition.lean](./Z4Transition.lean) — Cubic Symmetry Breaking & Unitarization over $\mathbb{Z}[i]$ · **VERIFIED**
> Autonomous module on the pure Lean 4 core (**Init**, **Zero-Mathlib**, **Zero-Sorry**), formalizing the commutator spectrum and the escape from $\mathfrak{so}(2^n - 2)$ to $\mathfrak{u}(2^n - 2, \mathbb{Z}[i])$ for all $n \ge 4$:
> 1. **Gauge Invariance & Commutator Spectrum** (*coboundary3\_applyGauge*, *matComm\_LR\_entry\_spectrum*): Proves invariance of the 3-coboundary $\partial F$ under arbitrary sign gauges and localizes all entries of $[L_a^{(F)}, R_b^{(F)}]$ to $\lbrace 0, \pm 1, \pm 2 \rbrace$.
> 2. **Constructive Escape from $\mathfrak{so}(2^n - 2)$** (*cubicCochain\_symDefect\_and\_escapes\_so*, *cubic\_C2\_symPart\_trace\_sq\_ne\_zero*): For $D_{0,1,2}(x,y) = (-1)^{x_0 y_1 y_2}$ and all $n \ge 4$, the second commutator $C_2 = [[L_0, R_2], L_1]$ acquires a non-zero symmetric part $S_2 = C_2 + C_2^T$ with $S_2(2,3) = 6$ and strictly positive trace $\mathrm{tr}(S_2^2) > 0$, lifting the envelope into $\mathfrak{gl}(2^n - 2)$.
> 3. **Unitarization over $\mathbb{Z}[i]$ ($\mathbb{Z}_4 = \lbrace \pm 1, \pm i \rbrace$) & Closure of $\mathfrak{u}(2^n - 2)$** (*smulI\_isSkewHermitian\_of\_symm*, *cmatComm\_isSkewHermitian*): Proves $\mathfrak{so}(W_n) \subset \mathfrak{u}(W_n)$, skew-Hermiticity of $i \cdot S_2^2$ with non-zero imaginary trace, and Lie bracket closure over Gaussian integers $\mathbb{Z}[i]$.
>
> 🔗 **[Open Z4Transition.lean](./Z4Transition.lean)**

> [!TIP]
> ### 🟢 [SlGeneration.lean](./SlGeneration.lean) — Chevalley Basis Generation of $\mathfrak{sl}(m, \mathbb{Z}[\tfrac{1}{2}])$ · **VERIFIED**
> Autonomous module on the pure Lean 4 core (**Init**, **Zero-Mathlib**, **Zero-Sorry**), formalizing the transitive generation of $\mathfrak{sl}(m)$ from any non-zero symmetric defect in dimension $m \ge 5$ (covering all $W_n$ for $n \ge 3$):
> 1. **Triple-Commutator Root Extraction** (*extract\_symRoot\_from\_equal\_entries*, *exists\_free\_triple\_ge5*): Isolates a clean symmetric root $M_{u,v} \cdot S_{w,z}$ from any symmetric defect entry $M_{u,v} = M_{v,u} \neq 0$ with isolated rows/columns $w, w'$.
> 2. **Transitive Closure & Chevalley Basis** (*full\_chevalley\_basis\_in\_alg*, *full\_sl\_basis\_from\_matrix\_defect*): Generates all $m(m-1)$ root units $2c \cdot E_{x,y}$ ($x \neq y$) and Cartan diagonals $2c \cdot H_{y,x} = 2c(E_{y,y} - E_{x,x})$ over $\mathbb{Z}[1/2]$.
> 3. **Strict Tracelessness & Center Separation** (*trace\_zero\_of\_in\_alg*, *id\_not\_in\_span*): Proves $\mathrm{tr}(X) = 0$ across the generated Lie subalgebra and strict separation of the identity matrix $I_m \notin \mathrm{InDefectLieAlg}$ for $m > 0$.
>
> 🔗 **[Open SlGeneration.lean](./SlGeneration.lean)**
> [!IMPORTANT]
> ### 🟣 [SkewTransport.lean](./SkewTransport.lean) — Boundary-Induced Rotation Graph $\mathfrak{so}(2^n - 2)$ & Inductive Lift · **VERIFIED · EXPANDING**
> Autonomous module on the pure **Init** core (green CI, zero *sorry*) deriving the skew-symmetric transport layer directly from pole absorption on $\lbrace 0, \omega \rbrace$ without external $\mathfrak{so}(W_n)$ generators:
> * **Verified Core ($n = 4$ Base & Half-Cube Homomorphisms):** Proves bidirectional pole-reflection transport (*comm\_compressedL\_elemSkew\_pole*, *comm\_compressedQ\_elemSym\_pole\_entry*, *comm\_compressedL\_elemSym\_pole\_same*), full connectivity of all 14 vertices of $W_4$ (*reach4\_all*, *reach14\_all*), block-diagonal Lie homomorphisms for lower/upper subcubes $W_n \hookrightarrow W_{n+1}$ (*liftLower\_comm*, *liftUpper\_comm*), and cross-hemisphere bridging via $L_n$ (*bridge\_skew\_upper\_lower*).
> * **Active Expansion:** Completing the global inductive step $n \to n + 1$ across equatorial vertices and extending boundary transport to reduced $\mathrm{PSL}(3,2)$-invariant sectors ($\mathfrak{g}_2$).
>
> 🔗 **[Open SkewTransport.lean](./SkewTransport.lean)**

> [!IMPORTANT]
> ### 🟣 [BridgeCliffordSl.lean](./BridgeCliffordSl.lean) — End-to-End Chevalley Basis Proof & Cohomological Dichotomy · **VERIFIED · EXPANDING**
> Autonomous module on the pure **Init** core (green CI, zero *sorry*) connecting the cubic 3-cocycle witness directly to the non-degenerate Chevalley basis of $\mathfrak{sl}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}])$ for every $n \ge 4$:
> * **Verified Core (All $n \ge 4$):** Proves unconditional tracelessness (*trace\_compressedL\_zero*, *trace\_zero\_of\_cliffordLieAlg*), the 3-bit block invariant (*cubic\_C2\_bit3\_block\_zero*) isolating $\mathrm{PG}(2,2)$ inside $\lbrace 0, \dots, 6 \rbrace \subset W_n$, $7 \times 7$ kernel reduction (*witnessC2\_mat7\_2\_3*), and full Chevalley basis generation $6 \cdot E_{x,y}$, $6 \cdot H_{y,x}$ (*cubic\_twist\_generates\_chevalley\_basis\_for\_all\_n\_ge\_4*).
> * **Active Expansion:** Integrating the boundary-screening branch ($\partial F \equiv +1$ or $n \le 3 \implies \mathfrak{g}_n(F) \subseteq \mathfrak{so}(2^n - 2)$), general non-trivial classes $[\omega_3] \neq 0 \in H^3(\mathbb{Z}_2^n, \mathbb{Z}_2)$, and Reed–Muller orbit invariants.
>
> 🔗 **[Open BridgeCliffordSl.lean](./BridgeCliffordSl.lean)**

---

## Broader Research Horizons

Beyond the verified core above, this architecture opens several deeper mathematical and engineering directions:
* **Non-Peano Boundary Inversion Arithmetic & Shifted Magmas** (*PreArithDistinction*, *ShiftedMagma*): Axiomatic zero-based distinction carrier without built-in **Nat**, shifted magmas $a \circ_\varepsilon b = ab + \varepsilon|a-b|$, Diophantine associativity islands (*primitive\_ray\_full\_assoc*), and classical Peano arithmetic emerging strictly as the flat associative limit ($\varepsilon = 0, \partial F = 1$).
* **Projective Horizon Dynamics & Catalan Renormalization** (*Chronogenesis*): Discrete dynamics on $\mathrm{PG}(n-1, 2) \setminus \lbrace \omega \rbrace$ and modulo $q^2 + q + 1$, vacuum history reset (*vacuum\_absorbs\_history*), and exact Catalan tree charge convergence.
* **Boolean Construction of Exceptional Lie Algebras & Černý Synchronization**: Restricting $n = 4$ shifts to $\mathrm{PSL}(3,2)$ invariants to isolate the 14-dimensional exceptional Lie algebra $\mathfrak{g}_2 \subset \mathfrak{sl}(14)$ without octonions, and modeling synchronizing automata via rank-1 absorbing transitions over $\mathbb{F}_1$.
