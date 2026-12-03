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
