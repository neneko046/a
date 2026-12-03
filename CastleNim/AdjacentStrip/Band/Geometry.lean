import Init

namespace CastleNim.AdjacentStrip.Band

def IsValidChord (k a b : Int) : Prop := 0≤a ∧ a+2≤b ∧ b<k+2 ∧ b-a≤k

def IsChordMove (k a b x y : Int) : Prop :=
  (1≤a ∧ x=a-1 ∧ a+1≤y ∧ y≤b-1) ∨
  (a=0 ∧ 1≤x ∧ x≤b-1 ∧ y=k+1) ∨
  (0≤x ∧ x<a ∧ y=b-1) ∨
  (x=b-1 ∧ b+1≤y ∧ y<k+2)

theorem IsChordMove.isValidChord (k a b x y : Int) (hv : IsValidChord k a b) (he : IsChordMove k a b x y) : IsValidChord k x y := by
  unfold IsValidChord at *; unfold IsChordMove at he; omega

end CastleNim.AdjacentStrip.Band
