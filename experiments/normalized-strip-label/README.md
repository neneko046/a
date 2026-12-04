# Shared normalized strip label

Based on PR #14 head cbbd87c. Define normalizedLayerOffset in Formula.lean with the surrogate raw coordinate q-2-p and the normalized exceptional label (k,q,p,g)=(4,2,1,3). Prove that the original stripOffset equals normalization followed by this label for all valid strip positions with q>=2. The original stripOffset definition is refactored through its existing helpers with definitional equality to the old expression, including outside the valid strip domain.

Define the common layerOffset using this formula directly. Small and large chord charts remain derived evaluation views for their existing mex proofs, and agree on all ordered representatives under the appropriate width and layer hypotheses, including degenerate pairs. Generalize the large-width evaluation lemma to gap >=0. Remove the two old width-specific strip-to-chord correspondences. The common strip-to-chord correspondence follows by normalizing the common formula. Intermediate helper interfaces change; the final correctness statements and closed formula values do not change.

Production lines: Formula 234 -> 259; Chord 390 -> 347; ChordMex 335 -> 336. Total 959 -> 942 (17 net lines removed). This is partial formula unification, not elimination of the stationary and transient band evaluation views. No speed improvement claimed.

Numerical test: python3 experiments/normalized-strip-label/test_formula.py. 1,050,010 original strip comparisons and 1,274,650 ordered representative comparisons, all passed, for widths 2..40 and layers 2..3*k+8. Includes all ordered representative pairs.

Local Leanlab WASM 4.36.0: Formula build completed, exit 0 (30.01s). Chord and its dependencies compiled, then an initial ChordMex check failed at the final congruence after unfolding normalizeStrip; adding dsimp only repaired it. The patched ChordMex compiled in the second build, which was rebuilding downstream dependencies when the experiment was saved. Local Formula and Chord blobs are identical to the remote files; the changed ChordMex tail is byte-identical (437cc83d2c56d34a26d623a76325b4e137c2da14), but the prefix uses older NoHit/Witness dependencies. Full native CI and comparator verification required.

## Direct small-width evaluation

Remove smallOrderedOffset and smallChordOffset. The finite certificates now check the shared layerOffset directly, and a pointwise evaluation theorem supplies small-width stationarity and same-layer equality. ChordMex.lean decreases from 336 to 328 lines; total affected production lines relative to PR #14 decrease from 959 to 934 (25 net removed). The large-width band evaluation view is retained because the exclusion and coverage proofs use its explicit cases.

Local Leanlab WASM 4.36.0 integrated build CastleNim.Strip.Mex completed successfully (2 compiled, 14 cached, elapsed 51.97s, RSS 1908576 KiB, exit 0, no reported warnings). The changed ChordMex tail is byte-identical to the tested source (53ab8a5e1392098a53efd16bbb004652dedf663c); the local prefix still uses older NoHit/Witness dependencies. Previous local downstream build for f5dad96 also completed (175.62s, exit 0). Native re-verification required; no speed comparison claimed.
