import Init

namespace CastleNim.AdjacentStrip

def HitsOffset (k h : Int) (first second : Int → Int) (m : Int) : Prop :=
  (∃ j : Int, 2 ≤ j ∧ j ≤ h ∧ first j = m) ∨
  (∃ j : Int, h ≤ j ∧ j ≤ k ∧ second j = m)

-- Mex of strip offsets, not full game values.
def OffsetMex (k h n : Int) (first second : Int → Int) : Prop :=
  (∀ j : Int, 2 ≤ j → j ≤ h → first j ≠ n) ∧
  (∀ j : Int, h ≤ j → j ≤ k → second j ≠ n) ∧
  (∀ m : Int, 0 ≤ m → m < n → HitsOffset k h first second m)

end CastleNim.AdjacentStrip
