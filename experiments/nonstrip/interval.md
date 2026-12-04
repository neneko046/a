# Interval-first witnesses for quotient pair (1,2)

For 2 <= m < F, first use the (1,1) successor with t=m-2 whenever s+2 <= m <= k+1. Otherwise the reversed (2,1) successor with t=s if m=2, t=0 if m=k+2, and t=m-1 otherwise works. This replaces the composite cross-case test and auxiliary source classification. Values 0 and 1 and all other quotient cases are unchanged.

Numerical sweep k=1..100 over all remainder pairs: 338350 positions, 4592776 witnesses, interval/cross cases [661750,161700,4950,3764376].

Leanlab WASM Lean 4.36.0, Node 24.11.1, check-only with eight dependencies cached, exit 0, no warnings. Original main module 303 lines / 47.91 s; preceding geometry-first experiment 249 lines / 53.38 s; interval-first module 245 lines / 52.67 s / 2189520 KiB peak RSS. Single runs include startup and are not statistically reliable speed comparisons. The new source was checked under the temporary filename NonStripInterval.lean (blob 9f0958e158431c4f9069491acb95e89a53bfd061).

Public statements and formula unchanged. Full native CI and comparator not yet verified for this revision.
