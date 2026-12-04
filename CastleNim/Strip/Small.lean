import CastleNim.Strip.Transfer
import CastleNim.Strip.Initial
import CastleNim.Strip.BlockMex
import CastleNim.Strip.ChordMex

namespace CastleNim.Strip

private theorem four_two (r s : Int) (hs : 0 ≤ s) (hrs : s < r) (hr : r < 4) :
    stripOffset 4 2 r s = if s=0 then 1 else if s=1 then 3 else 2 := by
  simp [stripOffset_eq_normalized, normalizeStrip, stripOffsetFromNormalized, stripPositiveOffset, positiveStripOffset, ridgeOffset, stripBaseOffset]
  repeat' first | omega | split

private theorem four_three (r s : Int) (hs : 0 ≤ s) (hrs : s < r) (hr : r < 4) :
    stripOffset 4 3 r s = if s=2 then 3 else s := by
  simp [stripOffset_eq_normalized, normalizeStrip, stripOffsetFromNormalized, stripPositiveOffset, positiveStripOffset, ridgeOffset, stripBaseOffset]
  repeat' first | omega | split

theorem strip_mex_four_three (r s : Int) (hs : 0 ≤ s) (hrs : s < r) (hr : r < 4) :
    StripMexAt 4 3 r s := by
  unfold StripMexAt OffsetMex HitsOffset
  rw [four_three r s hs hrs hr]
  refine ⟨?_,?_,?_⟩
  · intro j hj0 hj1
    unfold firstSuccessorOffset
    rw [show (3:Int)-1=2 by omega,four_two r (r+1-j) (by omega) (by omega) hr]
    repeat' first | omega | split
  · intro j hj0 hj1
    unfold secondSuccessorOffset
    split
    · rw [show (3:Int)-1=2 by omega,four_two (s+j-1) s hs (by omega) (by omega)]
      repeat' first | omega | split
    · rw [four_three s (s+j-1-4) (by omega) (by omega) (by omega)]
      repeat' first | omega | split
  · intro m hm0 hm
    by_cases h2 : m=2
    · have hs2 : s=2 := by split at hm <;> omega
      refine Or.inl ⟨2,by omega,by omega,?_⟩
      unfold firstSuccessorOffset
      rw [show (3:Int)-1=2 by omega,four_two r (r+1-2) (by omega) (by omega) hr]
      repeat' first | omega | split
    · have hh : m<s := by split at hm <;> omega
      refine Or.inr ⟨5-s+m,by omega,by omega,?_⟩
      unfold secondSuccessorOffset
      rw [ite_eq_right (by omega : ¬ 5-s+m ≤ 4-s),four_three s (s+(5-s+m)-1-4) (by omega) (by omega) (by omega)]
      repeat' first | omega | split

theorem strip_mex_small_of_periodic (k q r s : Int) (hk : 0 < k) (hk4 : k ≤ 4) (hq : 3 ≤ q)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hm : ChordMexAt (Stationary.offset k) (Stationary.offset k) k (q-s-3) (r-s+1)) : StripMexAt k q r s := by
  by_cases he : k=4 ∧ q=3
  · obtain ⟨rfl,rfl⟩ := he
    exact strip_mex_four_three r s hs hrs hrk
  · apply strip_mex_of_chord_successors k q r s (Stationary.offset k) (Stationary.offset k)
      (Stationary.offset_comm k) (Stationary.offset_add_period_right k)
      hq hs hrs hrk
      (stripOffset_eq_periodicOffset k q r s hk (by omega) hs hrs hrk
        (Or.inr ⟨hk4,by omega⟩)) _ hm
    intro Q R S hQ hS hSR hRk hmv
    apply Or.inl
    apply stripOffset_eq_periodicOffset k Q R S hk hQ hS hSR hRk
    apply Or.inr
    refine ⟨hk4,?_⟩
    rcases hmv with h | h | h <;> omega

theorem mex_at_witness_cap_small_k (k u r s : Nat) (hk : 0 < k) (hsmall : k ≤ 4)
    (hu : 2 ≤ u) (hr : r < k) (hs : s < r) : MexAtWitnessCap k (u*k+r,(u+1)*k+s) := by
  by_cases hq : 3≤u
  · rw [Nat.add_mul,Nat.one_mul]
    apply Strip.mex_at_witness_cap_of_strip_mex k u r s hk hq hs hr
    apply Strip.strip_mex_small_of_periodic k u r s (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    exact Strip.Stationary.mex k ((u:Int)-s-3) ((r:Int)-s+1) (by omega) (by omega)
  · have he : u=2 := by omega
    subst u
    exact CastleNim.Strip.Initial.mex_at_witness_cap_small k r s hk hsmall hs hr

end CastleNim.Strip
