# Readable closed-form specification

The experiment has been integrated into `Challenge.lean` and `CastleNim/ClosedForm.lean`. The formula separates the two opening layers (q=2,3), ordinary circular bands, and the short transient gap-six ridge. Later layers use sorted circular endpoints; widths two through four have small special rules. The ridge is stationary from layer seven onward.

`CastleNim/ClosedFormProof.lean` connects the public formula to the existing mex certificates on the legal strip domain and on all natural-coordinate infinite and finite boards for positive k. These internal equivalences are not additional challenge requirements. The five original game-theoretic claims are preserved; the comparator configuration is unchanged.

Run the independent Python translation of the old and final strip formulas with:

```sh
python3 experiments/readable-spec/test_formula.py
```

The sweep covers 1,790,950 legal strip positions (widths 2–50 and multiple layer periods). This finite sweep is a supplementary regression, not a substitute for Lean's universal proofs. Native Lean CI and the paranoid comparator passed on the integration fix commit aeee7f4.
