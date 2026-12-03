import CastleNim.Formula.Value
import CastleNim.Arithmetic

namespace CastleNim.AdjacentStrip.Early

-- The initial layer can be evaluated directly, without the old transient case framework.
theorem stripOffset_quotient_two (k r s : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    stripOffset k 2 r s = if s ≤ 4 then max (r-3) (s+1) else s-4 := by
  rw [stripOffset_eq_normalized]
  unfold normalizeStrip
  dsimp only
  rw [emod_negative (k+2) (2-s-3) (by omega) (by omega)]
  rw [if_neg (show ¬ 2-s-3+(k+2)<r-s+1 by omega)]
  simp (disch := omega) only [stripOffsetFromNormalized, if_neg, if_false, false_and,
    stripPositiveOffset, positiveStripOffset, if_pos, or_true, stripBaseOffset]
  repeat' first | omega | split

end CastleNim.AdjacentStrip.Early
