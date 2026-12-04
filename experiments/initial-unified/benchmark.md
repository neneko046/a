# Unified initial-layer witness

Based on main after PRs #7, #8 and #9 (5335d62). Replaces the separate small-width and large-width witness proofs by one private theorem initial_witness, with cap max s (if k<=3 then 1 else 2). All existing public theorem statements, formula definitions and exclusion proofs are unchanged.

The witness selects a low-valued target, a quotient-one target, or a reversed initial-layer target. Width-specific conditions remain in the witness coordinates, but not separate proof trees.

Numerical test: k=2..100, all 166650 source positions, 4894318 required witnesses. Every witness is legal, bounded and has the requested formula value. Run python3 experiments/initial-unified/test_witness.py.

Small widths genuinely change the labels: e.g. k=2,r=1,s=0 has value 4 instead of the large-width expression 5, and k=4,r=2,s=1 has value 7 instead of 6. Thus the small-width formula exceptions cannot simply be discarded.

Leanlab WASM Lean 4.36.0, Node 24.11.1, check-only, eight dependencies cached, single serial timed runs:
| Version | Lines | Wall time (s) | Peak RSS (KiB) | Exit |
| --- | ---: | ---: | ---: | ---: |
| Original | 239 | 37.32 | 1960372 | 0 |
| Unified | 222 | 39.89 | 2048776 | 0 |

No reported errors or warnings. Candidate checked under temporary filename InitialUnified.lean; identical blob ba93fcc9de5d098cd8417261d410435826dcd7e6. Timings include WASM startup and are not statistically reliable native elaboration benchmarks. Native CI and comparator pending for this revision.
