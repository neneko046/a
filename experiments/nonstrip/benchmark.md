# Low-quotient non-strip proof experiment

Based directly on main at 157301c, independent of the strip experiments.

The two separate exclusion proofs for source quotient 0 and 1 are replaced by low_no_hit. It resolves move geometry first, uses the target's possible smaller quotients 0, 1, 2, and needs only nonnegativity of the high-strip offset. The shared bottom_witness theorem handles both source quotients when the upper quotient is 1. The quotient-one coverage for v>=2 and the general parity case are unchanged, as are all public theorem statements and formula definitions.

Local Leanlab WASM Lean 4.36.0 with Node 24.11.1, check-only, eight dependencies cached, serial single runs:
| Version | Lines | Wall clock (s) | Peak RSS (KiB) | Exit |
| --- | ---: | ---: | ---: | ---: |
| Original NonStrip | 303 | 47.91 | 2119808 | 0 |
| Geometry-first rewrite | 249 | 53.38 | 2154436 | 0 |

The candidate checked in a temporary module named NonStripGeometry before replacing the original source; byte-identical source blob f2220d089a53738198c70a80df84ca5211e1c5dd. No warnings or errors reported. Timing includes WASM startup and is not a repeated native benchmark. An initial direct unfolded proof failed at the default heartbeat limit and left impossible conditionals unreduced. The geometry-first proof needs no heartbeat increase.

Numerical validation: python3 experiments/nonstrip/test_low_blocks.py; k=1..16, u=0..1, u<=v<=20, every remainder pair. 61336 positions, 2019600 legal transitions (arbitrary nonnegative strip offsets abstracted by a lower bound), 12308 bounded witnesses at v=1. The finite checks are supplementary; Lean establishes correctness for arbitrary valid parameters.

Full native build, lint and comparator are pending for this commit.
