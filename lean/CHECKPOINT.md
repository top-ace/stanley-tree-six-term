# Rebuild checkpoint

The proof input for v1.0.0 consists of the entries in [SOURCE_SHA256.txt](SOURCE_SHA256.txt). Its SHA-256 digest is `9cf7161c4fe01ccae14215e3aada74c6fb9604dcd1228a1adf8fd2ff3a45b556`. It identifies 109 modules plus `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

1. Verify that input list before building. Start in the directory of this file and use the pinned Lean and mathlib versions.
2. Follow the [build and verification instructions](README.md) with a matching external dependency cache. No saved project objects, editor state or executable binaries are needed from this archive.
3. For inspection start at [the graph-level statements](VerifyInterface.lean). To locate the underlying proofs use [PAPER_MAP.md](PAPER_MAP.md) and [THEOREMS.md](THEOREMS.md).
4. Check [STATEMENT_AUDIT.md](STATEMENT_AUDIT.md) for the ranges and the distinction between formalized claims, alternate written proofs and finite computations.

The project uses the unrooted graph quotient. A rooted name is an encoding of a graph with a chosen vertex. No theorem assumes the ordinary chromatic symmetric function distinguishes all trees.
