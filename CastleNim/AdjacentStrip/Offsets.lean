import CastleNim.AdjacentStrip.OffsetMex
import CastleNim.Formula.Value

namespace CastleNim.AdjacentStrip

def firstSuccessorOffset (k q r j : Int) : Int :=
  candidateStrip k (q-1) r (r+1-j)

def secondSuccessorOffset (k q s j : Int) : Int :=
  if j ≤ k-s then candidateStrip k (q-1) (s+j-1) s
  else candidateStrip k q s (s+j-1-k)

def StripMexAt (k q r s : Int) : Prop :=
  OffsetMex k (r-s+1) (candidateStrip k q r s)
    (firstSuccessorOffset k q r) (secondSuccessorOffset k q s)

def StripHits (k q r s m : Int) : Prop :=
  HitsOffset k (r-s+1) (firstSuccessorOffset k q r) (secondSuccessorOffset k q s) m

theorem strip_hit_first_move (k q r s m t : Int) (hst : s ≤ t) (htr : t < r)
    (hv : candidateStrip k (q-1) r t = m) : StripHits k q r s m := by
  left
  refine ⟨r+1-t, by omega, by omega, ?_⟩
  unfold firstSuccessorOffset
  rw [show r+1-(r+1-t)=t by omega, hv]

theorem strip_hit_high_coord (k q r s m t : Int) (hrk : r < k)
    (ht : 0 ≤ t) (hts : t < s) (hv : candidateStrip k q s t = m) : StripHits k q r s m := by
  right
  refine ⟨k-s+1+t, by omega, by omega, ?_⟩
  unfold secondSuccessorOffset
  rw [ite_eq_right (by omega : ¬ k-s+1+t ≤ k-s), show s+(k-s+1+t)-1-k=t by omega, hv]

theorem strip_hit_low_coord (k q r s m u : Int) (hs : 0 ≤ s)
    (hru : r ≤ u) (huk : u < k) (hv : candidateStrip k (q-1) u s = m) : StripHits k q r s m := by
  right
  refine ⟨u-s+1, by omega, by omega, ?_⟩
  unfold secondSuccessorOffset
  rw [ite_eq_left (by omega : u-s+1 ≤ k-s), show s+(u-s+1)-1=u by omega, hv]

end CastleNim.AdjacentStrip
