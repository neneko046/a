# Readable strip specification experiment

The candidate separates the initial layer (q=2, evaluated directly in board remainders), ordinary circular bands, and the short transient gap-six ridge. For later layers use the two circular endpoints directly, ordered by min/max. Widths two through four retain their simple special rules. The long-gap baseline g+n-5 receives a ridge correction only for q>=4, p>=2, n<=4 and either g=6 or p=2. The gap-six transition window is q<=p+1 and q+n<=7; after layer six it is stationary.

The experiment adds an alternative closed formula and proofs of equivalence on the legal strip domain and the public infinite and finite formulas for every positive k (all natural coordinates and board sizes). It does not assert equivalence at k=0 or arbitrary invalid integer strip arguments. The original specification and comparator configuration are unchanged. The two new modules are imported by the experimental root so native CI checks them. No production simplification or speed improvement is claimed.

Numerical sweep: python3 experiments/readable-spec/test_formula.py, widths 2..50, 1,790,950 legal strip positions. The decomposed strip proof compiled in the local Leanlab WASM 4.36.0 environment; the first public proof build reached only a final Nat-to-Int coercion equality in finiteFormula_eq. The current revision adds rfl there and drops an unused ridge hypothesis; full local/native re-verification is required. Earlier local attempts hit a timeout and tactic rewrite errors. Local Formula.lean uses the definitionally equivalent helper-based stripOffset rather than the exact restored challenge definition on main. New module blob hashes match the local source.

This is an additive research experiment, not a proposal to change Challenge.lean yet.
