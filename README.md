<h1 align="center">Six-term relations for the chromatic<br>symmetric functions of trees</h1>

<p align="center">
  <strong>Shuhao Yan</strong> · Nankai University, Tianjin, China<br>
  December 30, 2026 · v1.0.0
</p>

<p align="center">
  <a href="main.pdf"><img src="assets/pdf.svg" alt="Preprint PDF · 19 pages"></a>
  <a href="https://github.com/top-ace/stanley-tree-six-term/releases/tag/v1.0.0"><img src="assets/version.svg" alt="Release · v1.0.0"></a>
  <a href="https://orcid.org/0009-0002-6707-6889"><img src="assets/orcid.svg" alt="ORCID · 0009-0002-6707-6889"></a><br>
  <a href="lean/VerifyInterface.lean"><img src="assets/lean.svg" alt="Lean 4.36 · 100% Verified (0 sorry, 109/109 + Nanoda)"></a>
  <a href="code/README.md"><img src="assets/checks.svg" alt="C++17 &amp; Python · Order 16 · 7/7 Checks"></a><br>
  <a href="https://doi.org/10.5281/zenodo.25787869"><img src="assets/doi.svg" alt="Zenodo DOI · 10.5281/zenodo.25787869"></a>
  <a href="https://creativecommons.org/licenses/by/4.0/"><img src="assets/paper-license.svg" alt="Paper · CC BY 4.0"></a>
  <a href="LICENSE"><img src="assets/code-license.svg" alt="Code · MIT"></a>
</p>

<p align="center">
  <a href="main.pdf"><strong>Read the paper</strong></a> ·
  <a href="lean/VerifyInterface.lean"><strong>19 pure-Mathlib theorems in Lean</strong></a> ·
  <a href="VALIDATION.md">Verification record</a> ·
  <a href="main.tex">LaTeX</a> ·
  <a href="code/README.md">C++17 &amp; Python</a> ·
  <a href="#citation">Cite</a>
</p>

## Main Results

> Over the rationals, the local six-term tree relation $R(a,b,c)$ generates all linear relations among the chromatic symmetric functions of unlabelled trees. Over any unital commutative ring $R$ in formal cut coordinates, the quotient of the kernel by the six-term span is $(R/2R)^{d_n}$, with an exact partition formula for $d_n$ and a uniform eight-term correcting basis supported on caterpillars.

$$
K_n(R) / J_n(R) \simeq (R / 2R)^{d_n}, \qquad
d_n = p(n-1) - p(n-2) + p\bigl((n-2)/2\bigr) - 1 - \binom{\lfloor n/2 \rfloor}{2} \quad (n \ge 2).
$$

<p align="center">
  <img src="assets/six-term.svg" alt="The six-term local tree relation R(a,b,c) decomposed into three signed path-swap pairs">
</p>

**Lean 4.36.0 proves all four main theorems and Corollaries 2.5 and 4.2–4.4 directly at the finite-graph level with zero `sorry`.** All 109 library modules pass two independent Lean kernel replays ([`lean/REPLAY.txt`](lean/REPLAY.txt)) and strict external [Nanoda](lean/NANODA.txt) verification using only `propext`, `Classical.choice`, and `Quot.sound` ([`lean/AXIOMS.txt`](lean/AXIOMS.txt)). Every statement in [`lean/VerifyInterface.lean`](lean/VerifyInterface.lean) uses **only Lean and Mathlib constants** (zero project-specific constants). Seven independent [C++17 and Python suites](code/README.md) verify exact ranks through order 16 (19,320 unrooted trees) and dual tests through order 26.

## Four theorems

Let $\mathcal{T}_n$ be the free module on isomorphism classes of unweighted unrooted trees on $n$ vertices, and let $K_n(R)$ be the kernel of the formal component-size cut polynomial $U_T$ over a unital commutative ring $R$. Over $\mathbb{Q}$, substituting $x_j \mapsto (-1)^{j-1} p_j$ identifies $U_T$ with the ordinary chromatic symmetric function $X_T$, so both have the same rational and integral relations.

### 1. Integral and ring presentation (Theorem 1.1)

Write $ab$ for identifying the roots of rooted trees $a, b$, $\iota$ for the singleton, $Ma$ for attaching a new root adjacent only to the old root, $s = M\iota$, $h(a) = Ma - sa$, and $\pi$ for forgetting the root. Write $[a,b,c]$ for the unrooted tree joining the root of $b$ to the roots of $a$ and $c$. Let $J_n(R)$ be the $R$-span of

$$
R(a,b,c) = [c,a,b] - [a,c,b] - [c,\iota,ab] + [\iota,c,ab] + [bc,\iota,a] - [bc,a,\iota]
$$

over actual rooted trees with $\lvert a\rvert+\lvert b\rvert+\lvert c\rvert = n$, and put $B(a,b) = h(a)h^2(b) - h(b)h^2(a)$. For every $n \ge 1$ and every unital commutative ring $R$,

$$
2 K_n(R) \subseteq J_n(R) \subseteq K_n(R), \qquad
K_n(R) = J_n(R) + \langle \pi(cB(a,b)) : \lvert a\rvert+\lvert b\rvert+\lvert c\rvert+1 = n \rangle_R.
$$

Whenever $2$ is a unit in $R$ (in particular over $\mathbb{Q}$ and every field of characteristic $\neq 2$), the six-term family $R(a,b,c)$ alone generates $K_n(R)$.

### 2. Exact index formula and Smith factors (Theorem 1.2, Corollaries 4.2–4.3)

Here $p$ is the partition function, with $p(0) = 1$ and $p(x) = 0$ for negative or nonintegral $x$, and $d_1 = 0$. The integer $d_n$ vanishes for $n \le 9$, satisfies $d_{10} = 2$ (giving index $4$ over $\mathbb{Z}$), and is strictly positive for every $n \ge 10$. Over $\mathbb{Z}$, the nonzero Smith invariant factors of the six-term matrix on $t_n$ trees consist of $d_n$ copies of $2$ and $t_n - p(n) + n - 1 - d_n$ copies of $1$.

| Order $n$ | Trees $t_n$ | Cut rank $p(n)-n+1$ | Kernel rank | Six-term binary rank | Exact defect $d_n$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 11 | 9 | 2 | 2 | **0** |
| 8 | 23 | 15 | 8 | 8 | **0** |
| 9 | 47 | 22 | 25 | 25 | **0** |
| 10 | 106 | 33 | 73 | 71 | **2** |
| 11 | 235 | 46 | 189 | 188 | **1** |
| 12 | 551 | 66 | 485 | 480 | **5** |
| 13 | 1,301 | 89 | 1,212 | 1,207 | **5** |
| 14 | 3,159 | 122 | 3,037 | 3,024 | **13** |
| 15 | 7,741 | 162 | 7,579 | 7,567 | **12** |
| 16 | 19,320 | 216 | 19,104 | 19,077 | **27** |

### 3. Linear proper-subtree statistics (Theorem 1.3)

Fix $3 \le k < n$ and a rational score $f$ on unrooted $k$-vertex trees, and set

```math
N_f(T) = \sum_{\substack{S \subseteq V(T),\ \lvert S \rvert = k \\ T[S]\text{ connected}}} f(T[S]).
```

There exists a rational linear functional $\ell$ with $N_f(T) = \ell(X_T)$ for all $n$-vertex trees $T$ **if and only if** $f$ depends only on the number of leaves of the $k$-vertex subtree. The recoverable space has dimension $k - 2$. Moreover, $f \mapsto N_f$ is injective on the entire score space: the counts of all individual $k$-vertex shapes are linearly independent as functions on $n$-vertex trees. At the full-tree endpoint $k = n$, the recoverable dimension is instead $p(n) - n + 1$.

### 4. Uniform eight-term caterpillar basis and optimal binary tests (Theorem 1.4, Corollary 4.4)

Let $L(a) = sa$ attach a leaf at the current root, let words in $M, L$ act on $\iota$ from right to left, and write $[w] = \pi(w\iota)$ (a caterpillar). For words $u, v$, define

$$
Q_{u,v} = \bigl[u(M - L)(LM - ML)(M - L)v\bigr].
$$

Each $Q_{u,v}$ is an integral relation supported on **at most eight caterpillars** after collecting isomorphism classes. For each order $n \ge 1$, one can choose $d_n$ pairs $(u_i, v_i)$ once and for all—independently of the coefficient ring—whose classes form a basis of $K_n(R)/J_n(R)$ over $R/2R$ for every unital commutative ring $R$. At $n = 10$, this compresses the two original representatives (24 and 44 trees) to two 8-caterpillar relations. **Over the integers, both the number $d_n$ of additional rows and the number $d_n$ of additive binary membership tests (Corollary 4.4) are optimal.**

> [!NOTE]
> These theorems classify linear relations in the tree space and linear readouts of proper-subtree scores; **Stanley's conjecture on distinguishing individual trees remains open here.** Reductions modulo $2$ and arbitrary-ring statements are formulated in the formal cut coordinates $x_j$ (not modulo $p$ power sums).

## 19 pure-Mathlib Lean entry points

Every declaration in [`lean/VerifyInterface.lean`](lean/VerifyInterface.lean) (namespace `Referee`) is self-contained and starts directly from `SimpleGraph.IsTree` and graph isomorphism quotients. Its elaborated type uses **only Lean 4 and Mathlib constants** (331 distinct direct constants, 11,287 in the recursive closure, **0 project constants**). See [`lean/STATEMENT_AUDIT.md`](lean/STATEMENT_AUDIT.md) and [`lean/PAPER_MAP.md`](lean/PAPER_MAP.md).

| No. | Paper reference | Mathematical statement | Referee declaration |
| ---: | :--- | :--- | :--- |
| 1 | Graph bridge | Rooted polynomial keys classify rooted trees up to isomorphism | [`Referee.GraphNames`](lean/VerifyInterface.lean#L31) |
| 2 | Graph bridge | Rooted product identifies roots without extra edges | [`Referee.RootProduct`](lean/VerifyInterface.lean#L57) |
| 3 | Graph bridge | Operator $M$ attaches a new pendant root vertex | [`Referee.NewParent`](lean/VerifyInterface.lean#L82) |
| 4 | Theorem 1.1 | Ring & integral presentation: $2K_n \subseteq J_n$, $K_n = J_n + \langle \pi(cB)\rangle$ | [`Referee.Presentation`](lean/VerifyInterface.lean#L107) |
| 5 | Theorem 1.1 | Field form of formal cut-coordinate generation | [`Referee.OverFields`](lean/VerifyInterface.lean#L161) |
| 6 | Theorem 1.1 | Ordinary chromatic symmetric function $X_T$ over $\mathbb{Q}$ and $\mathbb{Z}$ | [`Referee.OrdinaryCSF`](lean/VerifyInterface.lean#L215) |
| 7 | Corollary 2.5 | Cut-image cokernel is free on $n - 1$ coordinates over any ring | [`Referee.FreeCokernel`](lean/VerifyInterface.lean#L268) |
| 8 | Corollary 2.5 | Numerical cut rank $p(n) - n + 1$ over integral domains | [`Referee.CutRank`](lean/VerifyInterface.lean#L292) |
| 9 | Theorem 1.2 | Exact index $K_n/J_n \simeq (\mathbb{Z}/2)^{d_n}$ with the partition formula for $d_n$ | [`Referee.Index`](lean/VerifyInterface.lean#L315) |
| 10 | Corollary 4.2 | Primitive ambient summand, saturation, and Smith invariant factors | [`Referee.Smith`](lean/VerifyInterface.lean#L369) |
| 11 | Corollary 4.3 | Root-independent integral membership criterion in $J_n$ | [`Referee.Membership`](lean/VerifyInterface.lean#L428) |
| 12 | Theorem 1.3 | Proper $k$-subtree linear readout iff leaf count; shape independence | [`Referee.ProperSubtrees`](lean/VerifyInterface.lean#L491) |
| 13 | Theorem 1.2 | Arbitrary commutative ring quotient $K_n(R)/J_n(R) \simeq (R/2R)^{d_n}$ | [`Referee.CoefficientChange`](lean/VerifyInterface.lean#L527) |
| 14 | Corollary 4.4 | Uniform family of $d_n$ ring-independent binary membership tests | [`Referee.UniformTests`](lean/VerifyInterface.lean#L580) |
| 15 | Corollary 4.4 | Minimality of $d_n$ additive binary tests over $\mathbb{Z}$ | [`Referee.TestMinimum`](lean/VerifyInterface.lean#L648) |
| 16 | Theorem 1.3 | Full-tree endpoint $k = n$ dimension $p(n) - n + 1$ | [`Referee.WholeTree`](lean/VerifyInterface.lean#L700) |
| 17 | Theorem 1.4 | Uniform $d_n$-element basis of eight-term caterpillar words $Q_{u,v}$ | [`Referee.WordBasis`](lean/VerifyInterface.lean#L731) |
| 18 | Theorem 1.4 | Optimality of $d_n$ additional integral rows even for containment | [`Referee.RowMinimum`](lean/VerifyInterface.lean#L808) |
| 19 | Theorem 1.4 | Support bound $\le 8$ and explicit induced-path caterpillar certificate | [`Referee.CaterpillarSupport`](lean/VerifyInterface.lean#L860) |

## Verification and finite checks

| Check | Scope and recorded result | Record |
| :--- | :--- | :--- |
| **Lean 4.36.0 build** | 109 modules, 12,713 lines, **1,217 explicit theorems** (2,144 kernel theorem declarations, 2,729 total project declarations), 0 errors, 0 warnings, **0 `sorry` / `admit` / `native_decide`** | [`lean/BUILD.txt`](lean/BUILD.txt) · [`lean/THEOREMS.md`](lean/THEOREMS.md) |
| **Axiom audit** | Every project constant depends only on `propext`, `Classical.choice`, and `Quot.sound` | [`lean/AXIOMS.txt`](lean/AXIOMS.txt) |
| **Pure-Mathlib interface** | 19 graph statements elaborate standalone without project imports; 0 project-specific constants in types | [`lean/INTERFACE.txt`](lean/INTERFACE.txt) · [`lean/STANDALONE.txt`](lean/STANDALONE.txt) |
| **Double kernel replay** | `leanchecker` **109/109** + clean-directory rebuild & `leanchecker-paranoid` **109/109**; all 327 `.olean` parts match byte for byte | [`lean/REPLAY.txt`](lean/REPLAY.txt) · [`lean/RECOMPILE.tsv`](lean/RECOMPILE.tsv) |
| **External verifier (Nanoda)** | Strict Nanoda accepts all 2,729 root declarations and 21,074 transitive theorem declarations; rejects when `Classical.choice` is disallowed | [`lean/NANODA.txt`](lean/NANODA.txt) |
| **C++17 & Python checks** | 7 independent transcripts: order-16 binary rank on **19,320 unrooted trees** (235,381 rooted types, six-term rank 19,077, supplemented 19,104, cut rank 216, defect 27); edge subsets & subtree fibers through order 12; dual tests through order 26; integral lifts through order 13; eight-term word selection through order 16 | [`code/README.md`](code/README.md) · [`VALIDATION.md`](VALIDATION.md) |
| **Standalone LaTeX PDF** | 19 pages built cleanly from `main.tex` alone with cached Tectonic 0.17.0 (0 errors, 0 warnings, 0 overfull boxes, 22 embedded fonts) | [`main.pdf`](main.pdf) · [`VALIDATION.md`](VALIDATION.md) |

## Reproduce the results

### 1. Finite C++17 and Python checks (standard library + GCC/Clang)

```sh
cd code
python3 -I -B trees.py cuts 12 > new-cuts.txt && diff -u cuts12.txt new-cuts.txt
python3 -I -B trees.py mod2 15 > new-binary.txt && diff -u mod2-15.txt new-binary.txt
python3 -I -B differential.py 26 > new-differential.txt && diff -u differential26.txt new-differential.txt
python3 -I -B membership.py > new-membership.txt && diff -u membership.txt new-membership.txt
python3 -I -B probes.py --through 26 --lifts 13 > new-probes.txt && diff -u probes26.txt new-probes.txt
python3 -I -B word_rows.py 16 > new-words.txt && diff -u words16.txt new-words.txt
g++ -std=c++17 -O3 -march=native -Wall -Wextra -Werror rank16.cpp -o rank16
./rank16 > new-rank16.txt && diff -u rank16.txt new-rank16.txt
```

### 2. Lean 4.36.0 build, audits, kernel replay, and Nanoda

Requires Lean `4.36.0` (pinned in [`lean/lean-toolchain`](lean/lean-toolchain)) and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` ([`lean/lake-manifest.json`](lean/lake-manifest.json)). See [`lean/README.md`](lean/README.md) for cached-package setup.

```sh
cd lean
sha256sum -c SOURCE_SHA256.txt
LEAN_NUM_THREADS=2 lake build
python3 -I -B tools/interfaces.py
lake env lean -j1 tools/Axioms.lean > live-axioms.txt && cmp AXIOMS.txt live-axioms.txt
lake env lean -j1 tools/InterfaceAudit.lean > live-types.txt && cmp INTERFACE.txt live-types.txt
lake env python3 -I -B tools/standalone.py
LEAN_NUM_THREADS=1 lake env python3 -I -B tools/replay.py leanchecker > live-replay.txt
lake env python3 -I -B tools/nanoda.py AXIOMS.txt
```

### 3. Manuscript PDF and release checksums

```sh
SOURCE_DATE_EPOCH=1798588800 TZ=UTC tectonic -C --untrusted --keep-logs -k --color never main.tex
sha256sum -c SHA256SUMS.txt
```

### Release files (`v1.0.0`)

| File | Contents |
| :--- | :--- |
| `main.pdf` | 19-page standalone preprint with proofs, tables, and references |
| `paper-six-term-source.zip` | Complete public source tree (PDF, LaTeX, Lean, verification code, and audit records) |
| `paper-six-term-latex.zip` | Standalone LaTeX source (`main.tex`) and build instructions |
| `lean-six-term-v1.zip` | Complete Lean 4.36.0 project, referee interface, theorem inventory, and replay/Nanoda logs |
| `verification-code.zip` | Standalone C++17 and Python verification suite with reference transcripts |
| `SHA256SUMS.txt` | SHA-256 digests for the five core release artifacts |

## Citation

```bibtex
@misc{yan2026six_term_trees,
  author    = {Shuhao Yan},
  title     = {Six-term relations for the chromatic symmetric functions of trees},
  year      = {2026},
  month     = dec,
  version   = {1.0.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25787869},
  url       = {https://doi.org/10.5281/zenodo.25787869}
}
```

- **Version 1.0.0 DOI:** [10.5281/zenodo.25787869](https://doi.org/10.5281/zenodo.25787869)
- **All-versions Concept DOI:** [10.5281/zenodo.25787868](https://doi.org/10.5281/zenodo.25787868)
- Machine-readable metadata: [`CITATION.cff`](CITATION.cff)

### Companion preprints (all 100% Lean 4.36.0 verified, 0 `sorry`)

| Preprint | Version | Version DOI | Concept DOI | Repository |
| :--- | :---: | :--- | :--- | :--- |
| *Reconstructing trees with at least three edges of maximum split size* (incl. HFT, 100 pp.) | v3.0.0 | [10.5281/zenodo.25651282](https://doi.org/10.5281/zenodo.25651282) | [10.5281/zenodo.25514130](https://doi.org/10.5281/zenodo.25514130) | [`stanley-tree-m3`](https://github.com/top-ace/stanley-tree-m3) |
| *Four structural reductions for the chromatic symmetric function of a tree* (23 pp.) | v1.0.0 | [10.5281/zenodo.25647288](https://doi.org/10.5281/zenodo.25647288) | [10.5281/zenodo.25647287](https://doi.org/10.5281/zenodo.25647287) | [`stanley-tree-reductions`](https://github.com/top-ace/stanley-tree-reductions) |
| *Trees of diameter seven are determined by their chromatic symmetric functions* (75 pp.) | v2.0.0 | [10.5281/zenodo.25654164](https://doi.org/10.5281/zenodo.25654164) | [10.5281/zenodo.25647818](https://doi.org/10.5281/zenodo.25647818) | [`stanley-tree-diameter7`](https://github.com/top-ace/stanley-tree-diameter7) |

## Roles, license, and contact

The author selected the problems, organized the research, directed changes of approach, and evaluated the results. OpenAI ChatGPT and Codex tools contributed substantially to mathematical derivations, checks, literature review, Lean implementation, verification code, and manuscript preparation (see Section 7 of the paper). This preprint has not undergone external peer review.

The paper, LaTeX sources, and documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [Lean proofs](lean/LICENSE) and [C++17 / Python verification programs](code/LICENSE) are licensed under the MIT License. See [`LICENSE`](LICENSE).

**Shuhao Yan** · Nankai University, Tianjin, China · [ORCID 0009-0002-6707-6889](https://orcid.org/0009-0002-6707-6889)  
[topaace@gmail.com](mailto:topaace@gmail.com) · [2612088@mail.nankai.edu.cn](mailto:2612088@mail.nankai.edu.cn)
