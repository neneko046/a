# Direct boundary successor image

Replace the intermediate HitsStripValue relation by a direct theorem hitsBlockValue_iff_stripValueImage. StripValueImage has the original interval and two outliers. The forward proof classifies the legal block moves by quotient pair; the inverse chooses one of four coordinate rules, sharing the quotient-one inverse for both outliers and the remaining interval values. The existing locality simplification is retained. Remove Boundary/Strip.lean; the production mex and formula statements are unchanged, but the intermediate helper relation and its theorems are removed.

Numerical sweep: python3 experiments/boundary-locality/test_direct_image.py. All k=2..100, c=0,1 (including c=1 for k=2,3), all 0<=s<=c, s<r<k. 14751 sources, 2514105 distinct per-source transitions, 539743 distinct per-source image witnesses; all exact image and witness assertions passed.

Leanlab WASM Lean 4.36.0, Node 24.11.1, check-only on BoundaryDirect.lean using nine cached dependencies, byte-identical blob 12f48efcae341100551c86ab9a11423ccabb5aa6. Elapsed 34.84 s, peak RSS 2063052 KiB, exit 0, no reported warnings or errors. Original Block+Strip: 268 lines; locality revision: 253; direct revision: 179. No comparable total baseline timing, so no speed claim. Native CI and comparator pending for direct revision.
