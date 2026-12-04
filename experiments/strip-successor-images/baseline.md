# Baseline and localized corrections

The ordinary label is zero at p=0, n-5 at n>5, n at p=1 and q>=3, and n+max(0,h-5) otherwise. For q>=2, p>=0, h>=2, n>=1, baseline_eq establishes equality outside the exceptional region. For q>=4, p>=2, h>=6, n<=4 the exceptional region is h=6 or p=2 and h+n<11. The non-ridge correction is exactly 6. The exceptional envelope and ordinary baseline replace the previous five-way classification with two classes; overlap and noHit retain their interfaces. The original formula and challenge are unchanged.

Numerical tests: 1,445,850 label combinations, 4,654 differing from the baseline (4,576 ridge and 78 non-ridge); 301,952 chords and 13,675,760 transitions, all 1,872 overlaps ridge diagonals.

Single-run Lean WASM check-only measurements with imports cached, Node 24.11.1 (wall clock includes startup):
- Previous five-class proof: 95 lines, 34.18 s.
- Baseline plus five-class proof: 84 lines, 42.81 s, exit 0.
- Two-class proof with broad exceptional region: 80 lines, 49.70 s, exit 0 with unused variable warning; warning-fixed rerun 53.49 s, exit 0.
- Two-class proof with narrowed exceptional region (committed): 80 lines, 50.68 s, 2461288 KiB peak RSS, exit 0, no warnings.

The conceptual reduction does not improve measured checking time. The previous commit passed both native Lean CI and comparator; this revision has only been checked locally as a standalone module with cached dependencies. Full native CI and comparator pending.
