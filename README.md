# Six-term relations for the chromatic symmetric functions of trees

**Shuhao Yan** · Nankai University, Tianjin, China  
v1.0.0 · December 30, 2026 · [ORCID 0009-0002-6707-6889](https://orcid.org/0009-0002-6707-6889) · [DOI 10.5281/zenodo.25787869](https://doi.org/10.5281/zenodo.25787869) ([All versions](https://doi.org/10.5281/zenodo.25787868))

[Read the paper](main.pdf) · [LaTeX](main.tex) · [Lean project](lean/README.md) · [Finite checks](code/README.md) · [Verification record](VALIDATION.md)

## Which relations suffice?

Take the free module on isomorphism classes of unweighted trees of order $n$. Let $K_n$ be the kernel of the ordinary component-size cut polynomial. For the rational chromatic symmetric function this is the same kernel after extension of scalars. Write $[a,b,c]$ for the unrooted tree joining three rooted trees in that order by two new edges. Juxtaposition identifies roots and $\iota$ is the singleton. The six-term rows are

$$
[c,a,b]-[a,c,b]-[c,\iota,ab]+[\iota,c,ab]+[bc,\iota,a]-[bc,a,\iota].
$$

Their span $J_n$ is the whole rational kernel. Over a commutative ring $R$ the quotient in **formal cut coordinates** is $(R/2R)^{d_n}$. The defect is zero through order nine, has dimension two over the binary field at ten and remains nonzero over that field at every larger order. For $n\ge2$,

$$
d_n=p(n-1)-p(n-2)+p((n-2)/2)-1-\binom{\lfloor n/2\rfloor}{2}.
$$

Here $d_1=0$. The partition function vanishes at negative and nonintegral arguments.

**A single correction rule.** On rooted trees let $M$ add a parent and $L$ add a leaf at the current root. Read a word from right to left starting at the singleton, then forget the root. The signed expansion of

$$
u(M-L)(LM-ML)(M-L)v
$$

has at most eight caterpillars in its support. In order $n$ a choice of exactly $d_n$ such rows works simultaneously over every coefficient ring. The classes are a basis over $R/2R$. At least $d_n$ additional integral vectors are necessary even if the augmented span need only contain $K_n$. Sections 3 and 4 also give the Smith factors and a root-independent membership test.

**Proper subtrees.** For each $3\le k<n$, sum a rational score over all connected induced $k$-vertex sets. A single rational linear functional of the ordinary chromatic symmetric function recovers that statistic exactly when the score depends only on the induced leaf count. The space of recoverable statistics has dimension $k-2$. All the individual shape counts are linearly independent as functions on the ambient trees. The result concerns linear readout. Stanley's question about distinguishing individual trees remains open in this work.

## Inspect and reproduce

* The [graph statements](lean/VerifyInterface.lean) use only Lean and Mathlib constants in their types. Their proofs are included. The [statement audit](lean/STATEMENT_AUDIT.md) explains the quantifiers and the [proof map](lean/PAPER_MAP.md) gives the dependency chain.
* [Verification instructions](lean/README.md) cover the pinned Lean 4.36.0 project, the statement and axiom checks, two module replays and a separate Nanoda replay.
* [Finite checks](code/README.md) give the C++17 and Python commands, the independent order-16 ranks, and the algorithms for selecting binary tests and actual correcting rows.
* The PDF builds from `main.tex` alone. The cached Tectonic command and the scope of byte comparisons are recorded in [VALIDATION.md](VALIDATION.md). Check the files in this directory with `sha256sum -c SHA256SUMS.txt`.

## Related preprints

| Preprint | Version DOI | Concept DOI |
|---|---|---|
| Reconstructing trees with at least three edges of maximum split size, including the homogeneous factor theorem | [v3.0.0](https://doi.org/10.5281/zenodo.25651282) | [All versions](https://doi.org/10.5281/zenodo.25514130) |
| Four structural reductions for the chromatic symmetric function of a tree | [v1.0.0](https://doi.org/10.5281/zenodo.25647288) | [All versions](https://doi.org/10.5281/zenodo.25647287) |
| Trees of diameter seven are determined by their chromatic symmetric functions | [v2.0.0](https://doi.org/10.5281/zenodo.25654164) | [All versions](https://doi.org/10.5281/zenodo.25647818) |

## Citation, roles and licenses

Please cite Shuhao Yan, *Six-term relations for the chromatic symmetric functions of trees*, v1.0.0, December 30, 2026, DOI [10.5281/zenodo.25787869](https://doi.org/10.5281/zenodo.25787869) (concept DOI [10.5281/zenodo.25787868](https://doi.org/10.5281/zenodo.25787868)). [CITATION.cff](CITATION.cff) has the machine-readable citation metadata. The official repository is [https://github.com/top-ace/stanley-tree-six-term](https://github.com/top-ace/stanley-tree-six-term).

The author selected the problems, organized the research, directed changes of approach and evaluated the results. ChatGPT and Codex contributed mathematical arguments, checks, literature searches, Lean implementation, verification programs and manuscript preparation. Section 7 records the scope of the formal proofs and this assistance. This preprint has not undergone external peer review.

The paper and documentation use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code and Lean proofs use the MIT license. See [LICENSE](LICENSE).

[topaace@gmail.com](mailto:topaace@gmail.com) · [2612088@mail.nankai.edu.cn](mailto:2612088@mail.nankai.edu.cn)
