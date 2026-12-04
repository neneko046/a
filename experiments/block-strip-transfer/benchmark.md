# Block-to-strip transfer experiment

Based on main, independent of the non-strip PR. A high-valued legal successor from a strip source (q>=3) has the geometry of one of the two strip successor families and automatically satisfies the source height bound. The converse witness construction and the two-bit low-witness selection give an exact decomposition of the successor-value image into {0,1,2,3} and four plus the strip-offset image. Mex transfer then follows directly. Existing public formula and mex theorem statements unchanged.

Numerical geometry sweep: k=2..50, q=3..14, all 0<=s<r<k; 249900 sources, 37734900 distinct legal transitions (per source), 9246300 high transitions, 999600 low witnesses. All high-target coordinate sets matched the mapped strip geometry and every high target obeyed the cap. Run python3 experiments/block-strip-transfer/test_geometry.py.

Leanlab WASM Lean 4.36.0 / Node 24.11.1, nine cached dependencies, serial single check-only runs:
| Version | Lines | Seconds | Peak RSS (KiB) | Exit |
| --- | ---: | ---: | ---: | ---: |
| Original | 114 | 26.58 | 1846288 | 0 |
| First image transfer | 132 | 25.96 | 1860028 | 0 |
| Geometry-first | 135 | 23.77 | 1820840 | 0 |
| Compact | 122 | 26.26 | 2094416 | 0 |
| Final | 110 | 26.97 | 1809688 | 0 |

The first attempt had substitution-name errors, corrected before the first image transfer measurement. Final module checked as BlockMexTransfer.lean, verified blob 930b6edd448fac39af32d157f83af52b28c7ccb9. No errors or warnings. Times include WASM startup; not a demonstrated performance improvement. Native CI and comparator pending.
