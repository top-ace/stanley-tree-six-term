# Six-term relations for the chromatic symmetric functions of trees

**Lean proofs · Shuhao Yan · v1.0.0 · December 30, 2026**

The [referee file](VerifyInterface.lean) contains the graph statements with proofs. For the generators read `Presentation` and `OrdinaryCSF`. For the integral index start at `Index`, then `Smith` and `Membership`. For the proper-subtree classification read `ProperSubtrees`. The additional assertions `WordBasis`, `RowMinimum` and `CaterpillarSupport` give a common list of eight-term corrections, its optimal length and the graph structure of every supported class.

[Paper map](PAPER_MAP.md) · [Statement audit](STATEMENT_AUDIT.md) · [Theorem index](THEOREMS.md) · [Source origins](PROVENANCE.tsv)

## Build and check

Use Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) with the included Lake manifest. The mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The archive contains the full project sources. As usual for Lean it requires the pinned compiler and dependency packages. These third-party installations are external. Run the commands at the directory containing `lakefile.toml` in a Linux shell. Use a fresh build directory. Run memory-intensive checks one at a time.

```sh
sha256sum -c SOURCE_SHA256.txt
export LEAN_NUM_THREADS=2
lake build
python3 -I -B tools/interfaces.py
lake env lean -j1 tools/Axioms.lean > live-axioms.txt
cmp AXIOMS.txt live-axioms.txt
lake env lean -j1 tools/InterfaceAudit.lean > live-types.txt
cmp INTERFACE.txt live-types.txt
python3 -I -B tools/inventory.py live-axioms.txt > live-index.md
cmp THEOREMS.md live-index.md
lake env python3 -I -B tools/standalone.py
```

The dependency cache used for verification was prebuilt and protected against writes. To repeat in that setting link the prepared package directory at `.lake/packages` in a freshly unpacked tree. The following preflight checks the actual dependency targets without rebuilding them. Use a matching cache and the same toolchain. The project build itself can then be run with `lake --no-cache --fail-fast build`.

```sh
math=$(grep -hE '^public import Mathlib\.' $(find Six StanleyM3 -name '*.lean') | awk '{print $3}' | sort -u)
lake --no-cache --no-build build $math
```

## Replay

The Lean 4.36.0 distribution used here provides the module checker as `leanchecker`. These drivers need the named binaries on the toolchain path. The Python programs use the standard library. The recorded checks used Python 3.12.

```sh
export LEAN_NUM_THREADS=1
lake env python3 -I -B tools/replay.py leanchecker > live-a.txt
# In a second, independently compiled copy
lake env python3 -I -B tools/replay.py leanchecker-paranoid > live-b.txt
# In either copy with the checked axiom inventory
lake env python3 -I -B tools/nanoda.py AXIOMS.txt
```

[REPLAY.txt](REPLAY.txt) records both module passes. The driver verifies the source set and all three object parts for each module. It invokes the checker once per module with its imports and requires the checker to report exactly that module. For the root module, which shares a prefix with its children, the driver uses hash-checked copies of the root parts and symlinks to the unchanged imports. Ordinary and paranoid modes both use the Lean kernel. They do not claim to reconstruct the entire external mathlib environment from scratch.

[NANODA.txt](NANODA.txt) records a separate external check. The driver sends every project declaration by name to `leanexport`, checks the proof fields and names in the resulting dependency closure, and runs Nanoda with three allowed axioms. A second invocation removes permission for choice and must reject that same export. `tools/Export.lean` is an alternative exporter that obtains roots directly from the environment. The supplied report uses the command-line exporter.

[RECOMPILE.tsv](RECOMPILE.tsv) records the two SHA-256 values of every Lake build artifact. Compare two fresh build directories with `python3 -I -B tools/compare.py FIRST SECOND`, passing their project roots. This checks original bytes. For differing setup or trace metadata it also diagnoses absolute project paths and JSON layout. These are distinct results.

## Reading the audits

* [AXIOMS.txt](AXIOMS.txt) covers all project constants, including generated and private ones. Each theorem must have a body. The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`.
* [INTERFACE.txt](INTERFACE.txt) inspects actual elaborated statement expressions, including implicit arguments and instances, and follows types and bodies recursively. Separately, `standalone.py` elaborates the propositions with only standard imports after removing the project from the search path. It then checks the actual project proofs at those types.
* [BUILD.txt](BUILD.txt) is the clean compilation record. [SOURCE_SHA256.txt](SOURCE_SHA256.txt) identifies the 109 library and referee modules and the three project lock and layout inputs. The drivers in `tools/` serve as external checks and are excluded from the module and theorem totals.
* [PROGRESS.md](PROGRESS.md) records development milestones. [CHECKPOINT.md](CHECKPOINT.md) gives the restart point. These files and the source map describe the implementation. No finite table is assumed.

The code is licensed under MIT. The documentation is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE).
