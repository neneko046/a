# Unified strip-layer transfer

Use the normalized chord chart for every q >= 2 at k >= 5. The original early-layer conversion proof extends to later layers because both raw-coordinate correction tests are then false, so the raw coordinate can be replaced by q-2-p. The layer mex theorem is extended from q=3..8 to all q >= 3 by stationarity at q >= 7. Same-layer comparison uses the existing early lemma or exact stationarity. At small widths the positive offset equals the margin, and only the isolated k=4 initial correction must be excluded.

Remove the separate periodic transfer and keep the small-width conversion private in Small.lean. Original five modules: 842 lines; replacement four modules: 785 lines (-57). No change to Formula.lean or the final correctness/challenge statements. Three internal theorem hypotheses are generalized (and layerMexAt too); obsolete periodic-transfer helper definitions and theorem are removed. The original stationary certificate remains. Experimental FormulaChart/AllLayerChart modules are not imported or added.

Verification: the modified Chord.lean compiled locally with Leanlab WASM 4.36.0; its blob matches the current-main candidate. The local dependency tree is older than main, so native CI must verify the exact integrated revision. No performance improvement is claimed. The native branch is based on main after PR #11 and excludes PR #12 changes.

## CI repair

Both native workflows for 583a2b9 failed at Small.lean:13 because rewrite was looking for onRepresentatives while the target still contained Stationary.offset. Explicitly unfold offset before rewriting, prove the small-width base equals the margin directly, and prefix the unused private hypothesis with an underscore. The small-width module built locally after the proof repair (one unused-hypothesis warning, subsequently addressed). The fixed Small.lean blob is 1db78649ee046cb65eebefbf3c7a720bcc399fb6. The current production reduction is 53 lines rather than 57. Native re-verification is necessary; the local ChordMex dependency is an older implementation.
