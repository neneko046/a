# Ridge invariants

Experimental alternative based on be854c8. Neither the original formula nor the challenge statements are modified.

For q >= 4, p >= 2 and 1 <= n <= 4, use S=p+n and T=q+n. For S >= 7 the ridge is S plus a single parity bit with phase determined by T. For S <= 6 the formula is affine with a single notch. A diagonal move preserves S,T and increments n, changing the value by exactly one (when both endpoints belong to the ridge domain). The shared normal form is used by both layer proofs; above the first residual threshold, the unit-step lemma and an upper bound supply the remaining witness.

WASM Lean 4.36.0, Node 24.11.1, single-run check-only benchmarks with imports cached:

| Module | Lines | Seconds | Exit |
|---|---:|---:|---:|
| RidgeInvariant | 59 | 26.94 | 0 |
| LayerExclusion | 90 | 26.79 | 0 |
| LayerCoverage | 126 | 28.67 | 0 |
| Total | 275 | 82.40 | |

Compared with compact be854c8 (200 lines, 70.72 s), the shared invariant increases the total source and check time despite reducing the costs of the individual consumer modules. Compared with original NoHit + Witness (297 lines, 60.54 s), it is shorter but slower. These are single-run wall-clock measurements including WASM startup. Integrated ChordMex build compiled both consumers and ChordMex in 76.60 s, with RidgeInvariant already cached; exit 0. Full native CI and comparator not yet verified.

Numerical sweep: 387,612 labels over q=4..100, p=2..1000, n=1..4, also checking the unit-step property on valid diagonal transitions. The general proof is machine-checked, not based on the sweep.
