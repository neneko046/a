# Generalized truncated-image experiment

LayerExclusion and LayerCoverage replace the imports of NoHit and Witness in ChordMex on this experimental branch. The original files and the earlier exact-image experiments are retained for comparison. No public challenge statements or formula definitions were changed.

Scope: exclusion for q >= 3 and coverage for 3 <= q <= 8, matching the original layer interface.

Single-run WASM check-only benchmark (Lean 4.36.0, Node 24.11.1, Chord and dependencies cached, serial execution):

| Module | Lines | Elapsed (s) | Max RSS (KiB) | Exit |
| --- | ---: | ---: | ---: | ---: |
| NoHit | 171 | 29.67 | 1855388 | 0 |
| Witness | 126 | 30.87 | 1993952 | 0 |
| LayerExclusion | 103 | 31.57 | 2008108 | 0 |
| LayerCoverage | 97 | 39.15 | 1943540 | 0 |

Totals: 297 -> 200 lines, 60.54 -> 70.72 seconds. Includes WASM startup, not a native elaboration-only benchmark.

Integrated WASM build: CastleNim.Strip.ChordMex (LayerExclusion, LayerCoverage, ChordMex compiled; four dependencies cached), exit 0, elapsed 95.24 s.

The direct unfolded exclusion attempt did not finish within 200 seconds. The successful replacement retains the coarse ValueCases partition but combines the geometric exclusion arguments. Coverage isolates a small bounded residual region and proves the remaining unbounded region symbolically.

Python witness sweep: q=3..8, k=5..50, 1,586,421 witnesses checked. Run python3 experiments/strip-successor-images/test_layers.py.

Native full build, lint, and comparator are not yet verified for the integrated version.
