import Init
import CastleNim.Formula

namespace CastleNim.AdjacentStrip

def HitsOffset (k h : Int) (first second : Int → Int) (m : Int) : Prop :=
  (∃ j : Int, 2 ≤ j ∧ j ≤ h ∧ first j = m) ∨
  (∃ j : Int, h ≤ j ∧ j ≤ k ∧ second j = m)

-- Mex of strip offsets, not full game values.
def OffsetMex (k h n : Int) (first second : Int → Int) : Prop :=
  (∀ j : Int, 2 ≤ j → j ≤ h → first j ≠ n) ∧
  (∀ j : Int, h ≤ j → j ≤ k → second j ≠ n) ∧
  (∀ m : Int, 0 ≤ m → m < n → HitsOffset k h first second m)

-- Mex only depends on the successor memberships at or below the source value.
theorem OffsetMex.transport {k h n : Int} {first second first' second' : Int → Int}
    (ha : ∀ j, 2 ≤ j → j ≤ h → ∀ m, m ≤ n → (first' j = m ↔ first j = m))
    (hb : ∀ j, h ≤ j → j ≤ k → ∀ m, m ≤ n → (second' j = m ↔ second j = m))
    (hm : OffsetMex k h n first second) : OffsetMex k h n first' second' := by
  refine ⟨?_, ?_, ?_⟩
  · intro j h0 h1 he
    exact hm.1 j h0 h1 ((ha j h0 h1 n (by omega)).mp he)
  · intro j h0 h1 he
    exact hm.2.1 j h0 h1 ((hb j h0 h1 n (by omega)).mp he)
  · intro m h0 h1
    rcases hm.2.2 m h0 h1 with ⟨j,hj0,hj1,hv⟩ | ⟨j,hj0,hj1,hv⟩
    · exact Or.inl ⟨j,hj0,hj1,(ha j hj0 hj1 m (by omega)).mpr hv⟩
    · exact Or.inr ⟨j,hj0,hj1,(hb j hj0 hj1 m (by omega)).mpr hv⟩

end CastleNim.AdjacentStrip

namespace CastleNim.AdjacentStrip

def firstSuccessorOffset (k q r j : Int) : Int :=
  stripOffset k (q-1) r (r+1-j)

def secondSuccessorOffset (k q s j : Int) : Int :=
  if j ≤ k-s then stripOffset k (q-1) (s+j-1) s
  else stripOffset k q s (s+j-1-k)

def StripMexAt (k q r s : Int) : Prop :=
  OffsetMex k (r-s+1) (stripOffset k q r s)
    (firstSuccessorOffset k q r) (secondSuccessorOffset k q s)

def StripHits (k q r s m : Int) : Prop :=
  HitsOffset k (r-s+1) (firstSuccessorOffset k q r) (secondSuccessorOffset k q s) m

theorem strip_hit_first_move (k q r s m t : Int) (hst : s ≤ t) (htr : t < r)
    (hv : stripOffset k (q-1) r t = m) : StripHits k q r s m := by
  left
  refine ⟨r+1-t, by omega, by omega, ?_⟩
  unfold firstSuccessorOffset
  rw [show r+1-(r+1-t)=t by omega, hv]

theorem strip_hit_high_coord (k q r s m t : Int) (hrk : r < k)
    (ht : 0 ≤ t) (hts : t < s) (hv : stripOffset k q s t = m) : StripHits k q r s m := by
  right
  refine ⟨k-s+1+t, by omega, by omega, ?_⟩
  unfold secondSuccessorOffset
  rw [ite_eq_right (by omega : ¬ k-s+1+t ≤ k-s), show s+(k-s+1+t)-1-k=t by omega, hv]

theorem strip_hit_low_coord (k q r s m u : Int) (hs : 0 ≤ s)
    (hru : r ≤ u) (huk : u < k) (hv : stripOffset k (q-1) u s = m) : StripHits k q r s m := by
  right
  refine ⟨u-s+1, by omega, by omega, ?_⟩
  unfold secondSuccessorOffset
  rw [ite_eq_left (by omega : u-s+1 ≤ k-s), show s+(u-s+1)-1=u by omega, hv]

end CastleNim.AdjacentStrip
