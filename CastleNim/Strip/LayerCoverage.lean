import CastleNim.Strip.RayIntervals

namespace CastleNim.Strip.Chord

/-- Coverage follows from the common ordered mex certificate. -/
theorem hitsChordOffset_of_lt (k q a b m : Int) (_hk : 5 ≤ k) (hq : 3 ≤ q ∧ q ≤ 8)
    (hv : IsValidChord k a b) (hm : 0 ≤ m) (hlt : m < orderedChordOffset k q a b) :
    HitsChordOffset k q a b m :=
  (ordered_mex k q a b hq.1 hv).2 m hm hlt

end CastleNim.Strip.Chord
