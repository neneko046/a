# Symbolic residual coverage alternative

Replaces the bounded Cartesian enumeration in LayerCoverage.lean with a symbolic first-value/diagonal argument. The public interface is unchanged. For q >= 5 and p >= 4, the first residual value is max 6 (p+n-1), supplied by the successor with left endpoint 2. Any larger required value is supplied by the diagonal, whose early-layer condition is invariant under (q,p,n) -> (q-1,p-1,n+1). The p=3 and q=4 boundaries are handled separately.

Leanlab WASM 4.36.0, Node 24.11.1, check-only with imports cached: previous 97 lines / 39.15 s / 1943540 KiB; symbolic 156 lines / 36.74 s / 1926476 KiB, exit 0, no reported warnings. Single runs are not a statistically reliable performance comparison. The new proof removes explicit Cartesian enumeration but adds 59 source lines; not an unqualified improvement. Previous version remains available at be854c8. Full native build, lint, and comparator for this revision not yet verified.

Additional numerical sweep checked 31,846 required residual witnesses over q=4..14, p=2..500, n=1..4. The Lean proof, not the finite sweep, establishes correctness on the required domain.
