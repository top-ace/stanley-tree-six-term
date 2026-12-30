# Proof development milestones

All entries describe the v1.0.0 proofs. The release evidence is in [BUILD.txt](BUILD.txt), [INTERFACE.txt](INTERFACE.txt), [AXIOMS.txt](AXIOMS.txt), [NANODA.txt](NANODA.txt), [REPLAY.txt](REPLAY.txt) and [RECOMPILE.tsv](RECOMPILE.tsv).

| Milestone | Mathematical or verification result |
|---|---|
| M0 | Fix all orders, coefficient rings, cut and coloring conventions, proper-subtree scores and the integral lattices. Specify endpoints separately. |
| M1 | Realize actual finite simple graphs, identify the rerooting quotient, compare ordinary colorings with integral and rational cuts. |
| M2 | Establish generation, doubling and fixed-order projection. Extend formal-coordinate results to commutative rings. |
| M3 | Compute the exact image of the Hankel ideal in the linear derivative quotient. Check all partition arguments, the signed formula and positivity at every order from ten on. |
| M4 | Split off the integral kernel, obtain the Smith factors, and prove membership and root independence for arbitrary choices. |
| M5 | Identify the fixed-order subtree projection and the leaf equivalence classes. Prove the classification in both directions, the dimensions and injectivity on all shape scores. |
| M6 | Compute the defect after arbitrary change of coefficients. Choose universal binary tests and prove their minimal length. Identify a correcting basis from the path-word relation and prove its support bound on actual caterpillars. Check the external types separately from their proofs. |
| M7 | Package the source inputs and verification records for separate inspection. |

The final graph statements add the commutative-ring quotient, uniform tests and correcting basis to the initial integer, field and rational conclusions. [STATEMENT_AUDIT.md](STATEMENT_AUDIT.md) explains the equivalences and the different proof routes.
