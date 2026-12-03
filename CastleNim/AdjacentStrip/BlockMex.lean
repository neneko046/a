import CastleNim.AdjacentStrip.Offsets
import CastleNim.Block.Mex

namespace CastleNim.AdjacentStrip
open Block

private theorem blockValue_adjacent_strip (k q r s : Int) (hq : 2 ≤ q) (hrs : s < r) :
    blockValue k q (q+1) r s = 4 + stripOffset k q r s := by
  simp [blockValue, orderedBlockValue, adjacentStripValue, show q ≤ q+1 by omega,
    show q ≠ 1 by omega, show q ≠ 0 by omega, hrs]

private theorem blockValue_previous_strip (k q r s : Int) (hq : 3 ≤ q) (hrs : s < r) :
    blockValue k (q-1) q r s = 4 + stripOffset k (q-1) r s := by
  have h := blockValue_adjacent_strip k (q-1) r s (by omega) hrs
  rwa [show q-1+1=q by omega] at h

private theorem blockValue_swap_adjacent (k q r s : Int) :
    blockValue k (q+1) q r s = blockValue k q (q+1) s r := by
  simp [blockValue, show ¬ q+1 ≤ q by omega, show q ≤ q+1 by omega]

private theorem strip_not_hits (k q r s : Int) (hmex : StripMexAt k q r s) :
    ¬ StripHits k q r s (stripOffset k q r s) := by
  rintro (⟨j, hlo, hhi, hv⟩ | ⟨j, hlo, hhi, hv⟩)
  · exact hmex.1 j hlo hhi hv
  · exact hmex.2.1 j hlo hhi hv

private theorem strip_block_no_hit (k q r s w z t h : Int) (hk : 0 < k) (hq : 3 ≤ q)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) (hmex : StripMexAt k q r s)
    (hm : IsBlockMove k q (q+1) r s w z t h) :
    blockValue k w z t h ≠ blockValue k q (q+1) r s := by
  rw [blockValue_adjacent_strip k q r s (by omega) hrs]
  have hc := Formula.stripOffset_nonneg k q r s hk
  obtain ⟨_,_,ht,hh,hm⟩ := hm
  rcases hm with ⟨hw,he,hsh⟩ | ⟨hz,he,hsh⟩
  · rw [hw,he]
    unfold CastleNim.Block.IsBlockShift at hsh
    by_cases ha : z = q ∧ h < r
    · rw [ha.1, blockValue_previous_strip k q r h hq ha.2]
      intro heq
      exact strip_not_hits k q r s hmex
        (strip_hit_first_move k q r s _ h (by omega) ha.2 (by omega))
    · rw [blockValue_eq_quotientParity k (q-1) z r h (by omega) (by omega) (by omega)]
      have hb := Formula.quotientParity_bounded (q-1) z
      omega
  · rw [hz,he, show q+1-1 = q by omega]
    unfold CastleNim.Block.IsBlockShift at hsh
    rcases hsh with ⟨hw,ht'⟩ | hw | ⟨hw,ht'⟩
    · rw [hw, blockValue_previous_strip k q t s hq (by omega)]
      intro heq
      exact strip_not_hits k q r s hmex
        (strip_hit_low_coord k q r s _ t hs (by omega) ht.2 (by omega))
    · rw [hw, blockValue_eq_quotientParity k q q t s (by omega) (by omega) (by omega)]
      have hb := Formula.quotientParity_bounded q q
      omega
    · rw [hw,blockValue_swap_adjacent]
      by_cases hts : t < s
      · rw [blockValue_adjacent_strip k q s t (by omega) hts]
        intro heq
        exact strip_not_hits k q r s hmex
          (strip_hit_high_coord k q r s _ t hrk ht.1 hts (by omega))
      · rw [blockValue_eq_quotientParity k q (q+1) s t (by omega) (by omega) (by omega)]
        have hb := Formula.quotientParity_bounded q (q+1)
        omega

private theorem strip_block_witness (k q r s m : Int) (hq : 3 ≤ q)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) (hmex : StripMexAt k q r s)
    (hm0 : 0 ≤ m) (hm : m < blockValue k q (q+1) r s) :
    ∃ w z t h, IsBlockMove k q (q+1) r s w z t h ∧
      LexLE w t (q+1) s ∧ LexLE z h (q+1) s ∧ blockValue k w z t h = m := by
  by_cases hm4 : m < 4
  · have hp : m = quotientParity q q ∨ m = quotientParity q (q+1) ∨
        m = quotientParity (q-1) q ∨ m = quotientParity (q-1) (q+1) := by
      unfold quotientParity; omega
    rcases hp with hp | hp | hp | hp
    · refine ⟨q,q,s,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      rw [blockValue_eq_quotientParity k q q s s (by omega) (by omega) (by omega), ← hp]
    · refine ⟨q+1,q,s,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      rw [blockValue_swap_adjacent, blockValue_eq_quotientParity k q (q+1) s s (by omega) (by omega) (by omega), ← hp]
    · refine ⟨q-1,q,r,r,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      rw [blockValue_eq_quotientParity k (q-1) q r r (by omega) (by omega) (by omega), ← hp]
    · refine ⟨q-1,q+1,r,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      rw [blockValue_eq_quotientParity k (q-1) (q+1) r s (by omega) (by omega) (by omega), ← hp]
  · rw [blockValue_adjacent_strip k q r s (by omega) hrs] at hm
    rcases hmex.2.2 (m-4) (by omega) (by omega) with ⟨j,hj0,hj1,hv⟩ | ⟨j,hj0,hj1,hv⟩
    · refine ⟨q-1,q,r,r+1-j,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      rw [blockValue_previous_strip k q r (r+1-j) hq (by omega)]
      unfold firstSuccessorOffset at hv
      omega
    · by_cases hj : j ≤ k-s
      · refine ⟨q-1,q,s+j-1,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
        rw [blockValue_previous_strip k q (s+j-1) s hq (by omega)]
        unfold secondSuccessorOffset at hv
        rw [ite_eq_left hj] at hv
        omega
      · refine ⟨q+1,q,s+j-1-k,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
        rw [blockValue_swap_adjacent, blockValue_adjacent_strip k q s (s+j-1-k) (by omega) (by omega)]
        unfold secondSuccessorOffset at hv
        rw [ite_eq_right hj] at hv
        omega

theorem mex_at_source_height (k q r s : Int) (hk : 0 < k) (hq : 3 ≤ q)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) (hmex : StripMexAt k q r s) :
    Block.MexAtSourceHeight k q (q+1) r s :=
  ⟨fun w z t h hm => strip_block_no_hit k q r s w z t h hk hq hs hrs hrk hmex hm,
   fun m hm0 hm => strip_block_witness k q r s m hq hs hrs hrk hmex hm0 hm⟩

theorem mex_at_witness_cap_of_strip_mex (k q r s : Nat) (hk : 0 < k) (hq : 3 ≤ q)
    (hrs : s < r) (hrk : r < k) (hmex : StripMexAt k q r s) :
    MexAtWitnessCap k (q*k+r,q*k+k+s) := by
  simpa only [Nat.add_mul, Nat.one_mul] using
    mex_at_witness_cap k q (q+1) r s hk hrk (by omega)
      (mex_at_source_height k q r s (by omega) (by omega) (by omega) (by omega) (by omega) hmex)

end CastleNim.AdjacentStrip
