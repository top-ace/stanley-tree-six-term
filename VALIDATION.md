# Verification record · v1.0.0

Six-term relations for the chromatic symmetric functions of trees  
Shuhao Yan · Nankai University, Tianjin, China · December 30, 2026

## Scope

Theorems 1.1–1.4 and Corollaries 2.5 and 4.2–4.4 have graph-level Lean proofs. The manuscript also contains examples, alternative derivations and finite computations. See `lean/STATEMENT_AUDIT.md` for the precise scope and `lean/PAPER_MAP.md` for the proof routes. In the separate Lean archive the prefix `lean/` is omitted. The checks below do not imply external peer review.

| Independent requirement | Result |
|---|---|
| Source scan | Zero occurrences of `sorry`, `admit` or `native_decide` in the Lean sources. No local axiom declarations. |
| Clean build | Lean 4.36.0, 109 modules, zero errors and zero warnings. The pinned dependencies were already built. |
| Proof audit | 2,729 distinct project declarations, including 2,144 theorem-kind constants. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. |
| Statements | All 19 referee statements use only Lean and Mathlib constants. There are 331 distinct direct constants and 11,287 in the recursive closure, with no project references. Their propositions elaborate without the project, then all 19 original proofs check at those types. |
| Kernel replay | 109 of 109 modules with `leanchecker`, then 109 of 109 with `leanchecker-paranoid` after recompilation in another directory. Each pass starts one process per module with its imported environment. Both are Lean-kernel checks. |
| External verifier | The strict Nanoda check accepts the export of all 2,729 root declarations and their transitive dependencies. There are 21,074 theorem declarations including dependencies. Removing permission for choice causes rejection of the identical export. |
| Rebuild from source | The proof input manifest covers 109 modules and three project inputs. A clean reconstruction from those files reproduces the declaration, axiom and statement audits. It uses the same pinned compiler and external package cache. |
| Byte comparison | All 327 exported, server and private module data files match byte for byte. The 109 files of each of the four additional kinds `.ilean`, `.ir`, `.ir.sig` and generated C also match. Their Lake hash sidecars agree. |

The theorem index identifies **1,217 explicit theorem declarations** at source locations in **12,713 lines** including comments and blank lines. The larger kernel total includes generated theorems. The modules comprise 21 supporting graph modules, 87 modules and entry points under Six, and one referee file. Standalone checking drivers are excluded. The formal sources are covered by the MIT license.

## Reproducibility boundary

The environment was Linux x86-64 for Lean and the finite checks. The original and independent compilations were compared file by file. There are 1,744 files under the two corresponding Lake build trees. Of these 1,530 match byte for byte. The differing files consist of 105 setup files and 109 trace files with absolute project paths. Thirty of the traces also have JSON line wrapping differences. After replacing the respective project roots in memory and comparing parsed JSON, no other differences remained. Both original digests and a reason are in `RECOMPILE.tsv`. No module object was edited. The result is specific to these builds and does not imply byte reproducibility across operating systems or toolchain revisions.

The Lean evidence includes `BUILD.txt`, `AXIOMS.txt`, `INTERFACE.txt`, `STANDALONE.txt`, `REPLAY.txt`, `NANODA.txt`, `RECOMPILE.tsv`, `SOURCE_SHA256.txt` and `THEOREMS.md`. The Lean README gives rerun commands. The sources are distributed without a dependency cache or generated module objects.

## Finite checks

Python 3.12.3 and GCC 13.3.0 were used. The C++17 program measured the rank of the cuts at 216 on 19,320 unrooted types in order 16. The binary row ranks were 19,077 for the six-term family and 19,104 with supplements. Their difference is 27. The two ranks 19,104 and 216 sum to 19,320. The program checks every generated row against the cut data before elimination. A separate Python implementation uses centroids through order 15. The literal edge-subset check and the projected ranks extend through order 12.

The differential and dual-test checks extend through order 26. The integral minor lifts extend through order 13, and the actual word-row selections through order 16. The order-ten examples have support sizes 24 and 44 for the original representatives and 8 each for the two word representatives. Expected outputs and rerun commands are in the code directory and the separate verification archive.

## Manuscript

The 19-page PDF builds from `main.tex` alone with Tectonic 0.17.0+20260731. The TeX engine used cached resources only. The log contains no warnings, unresolved references, missing glyphs or overfull or underfull boxes. All 22 embedded font resources were checked. The version date is fixed for repeated builds.

```sh
SOURCE_DATE_EPOCH=1798588800 TZ=UTC tectonic -C --untrusted --keep-logs -k --color never main.tex
```

The manuscript, this record and other documentation use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This v1.0.0 preprint is published at [https://doi.org/10.5281/zenodo.25787869](https://doi.org/10.5281/zenodo.25787869) (concept DOI [10.5281/zenodo.25787868](https://doi.org/10.5281/zenodo.25787868)) with code repository [https://github.com/top-ace/stanley-tree-six-term](https://github.com/top-ace/stanley-tree-six-term). The frozen v1.0.0 release archives preserve the pre-publication wording verbatim.
