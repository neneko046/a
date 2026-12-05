import CastleNim.Strip.RayIntervals

namespace CastleNim.Strip.Chord.Direct
open CastleNim.Strip.Chord

/-- Exclusion follows from the common ordered mex certificate. -/
theorem noHit (k q : Int) (hq : 3 ≤ q) : NoHit k q := by
  intro a b x y hv hm he
  exact (ordered_mex k q a b hq hv).1 ⟨x, y, hm, he⟩

end CastleNim.Strip.Chord.Direct
