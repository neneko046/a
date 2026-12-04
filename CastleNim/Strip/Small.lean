import CastleNim.Strip.Initial
import CastleNim.Strip.BlockMex
import CastleNim.Strip.ChordMex

namespace CastleNim.Strip

-- At small widths only the isolated initial correction breaks periodicity.
private theorem stripOffset_eq_small_periodic (k q r s : Int) (hk : 0<k) (hk4 : k≤4)
    (_hq : 2≤q) (hs : 0≤s) (hrs : s<r) (hrk : r<k)
    (he : ¬ (k=4 ∧ q=2 ∧ r=3 ∧ s=1)) :
    stripOffset k q r s = Stationary.offset k (q-s-3) (q-r-4) := by
  unfold Stationary.offset
  rw [show q-r-4=q-s-3-(r-s+1) by omega,
    ← Stationary.normalizeStrip_eq_onRepresentatives (Stationary.representativeOffset k) k _ _ hk (by omega) (by omega)]
  let z := (q-s-3)%(k+2)
  let h := r-s+1
  let p := if z<h then z else z-h
  let g := if z<h then k+2-h else h
  let n := k+2-p-g
  have hz0 : 0≤z := Int.emod_nonneg _ (by omega)
  have hz1 : z<k+2 := Int.emod_lt_of_pos _ (by omega)
  have hp : 0≤p := by dsimp [p]; split <;> omega
  have hg : 2≤g ∧ g≤k := by dsimp [g,h]; split <;> omega
  have hn : 1≤n ∧ n≤k := by dsimp [n,p,g]; split <;> omega
  change stripOffsetFromNormalized k p g (k=4 ∧ q=2 ∧ r=3 ∧ s=1)
    (stripPositiveOffset k q (q-s-3) p g n) = Stationary.representativeOffset k p (p+g)
  have hb : stripBaseOffset g n = n := by
    unfold stripBaseOffset
    rw [ite_eq_left (by omega), show max g 5 = 5 by omega]
    omega
  have hv : stripPositiveOffset k q (q-s-3) p g n = n := by
    simp [stripPositiveOffset, positiveStripOffset, hb,
      show ¬ (n≤4 ∧ min p (g-4)=2) by omega]
  rw [hv]
  simp only [Stationary.representativeOffset, show p+g-p=g by omega, show k+2-(p+g)=n by dsimp [n]; omega]
  unfold stripOffsetFromNormalized Stationary.bandOffset
  simp (disch := omega) only [he, ite_false, ite_eq_right, ite_eq_left]
  repeat' first | omega | split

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
      (stripOffset_eq_small_periodic k q r s hk hk4 (by omega) hs hrs hrk (by omega)) _ hm
    intro Q R S hQ hS hSR hRk hmv
    apply Or.inl
    apply stripOffset_eq_small_periodic k Q R S hk hk4 hQ hS hSR hRk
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
