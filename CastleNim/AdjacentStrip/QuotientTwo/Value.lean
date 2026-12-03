import CastleNim.AdjacentStrip.Early.Value
import CastleNim.Block.Value

namespace CastleNim.AdjacentStrip.QuotientTwo

def value (r s : Int) : Int :=
  if s ≤ 4 then max (s+5) (r+1) else s

private theorem infiniteGrundyFormulaInt_boundary (k r s : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    infiniteGrundyFormulaInt k (2*k+r) (3*k+s) = value r s := by
  rw [Block.infiniteGrundyFormulaInt_eq_blockValue k 2 3 r s (by omega) (by omega) (by omega)]
  simp [Block.blockValue, orderedBlockValue, adjacentStripValue, hrs]
  rw [CastleNim.AdjacentStrip.Early.stripOffset_quotient_two k r s hk hs hrs hrk]
  unfold value
  repeat' first | omega | split

open Block

theorem boundary_block_value (k r s : Int) (hk : 5 ≤ k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) :
    blockValue k 2 3 r s = if s < r then value r s else 1 := by
  by_cases h : s < r
  · rw [ite_eq_left h, ← infiniteGrundyFormulaInt_eq_blockValue k 2 3 r s (by omega) hr hs]
    exact infiniteGrundyFormulaInt_boundary k r s hk hs.1 h hr.2
  · simp [blockValue, orderedBlockValue, h, quotientParity]

def smallKValue (k r s : Int) : Int :=
  if r ≤ s then 1 else
  if k = 2 then 4 else if k = 3 then (if s = 1 then 6 else 4)
  else if s = 0 then 5 else if s = 1 then 7 else 6

theorem small_boundary_value (k r s : Int) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) :
    blockValue k 2 3 r s = smallKValue k r s := by
  by_cases h : r ≤ s
  · simp [blockValue, orderedBlockValue, quotientParity, smallKValue, h, show ¬ s < r by omega]
  · have hc : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hc with rfl | rfl | rfl <;>
      simp [blockValue, orderedBlockValue, adjacentStripValue, smallKValue, stripOffset_eq_normalized, normalizeStrip, stripOffsetFromNormalized, stripPositiveOffset, positiveStripOffset, ridgeOffset, stripBaseOffset, h, show s < r by omega] <;>
      (repeat' first | omega | split)

theorem block_value (k r s : Int) (hk : 2 ≤ k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) :
    blockValue k 2 3 r s =
      if k ≤ 4 then smallKValue k r s else
        if s < r then value r s else 1 := by
  by_cases h : k ≤ 4
  · rw [ite_eq_left h, small_boundary_value k r s hk h hr hs]
  · rw [ite_eq_right h, boundary_block_value k r s (by omega) hr hs]

end CastleNim.AdjacentStrip.QuotientTwo
