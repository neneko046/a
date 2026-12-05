import CastleNim.Strip.Offset
import CastleNim.Block.Mex

namespace CastleNim.Strip
open Block

private theorem blockValue_adjacent_strip (k q r s : Int) (hq : 2 ≤ q) (hrs : s < r) :
    blockValue k q (q + 1) r s = 4 + stripOffset k q r s := by
  simp [blockValue, orderedBlockValue, adjacentStripValue, show q ≤ q + 1 by omega,
    show q ≠ 1 by omega, show q ≠ 0 by omega, hrs]

private theorem blockValue_previous_strip (k q r s : Int) (hq : 3 ≤ q) (hrs : s < r) :
    blockValue k (q - 1) q r s = 4 + stripOffset k (q - 1) r s := by
  have h := blockValue_adjacent_strip k (q - 1) r s (by omega) hrs
  rwa [show q - 1 + 1 = q by omega] at h

private theorem blockValue_swap_adjacent (k q r s : Int) :
    blockValue k (q + 1) q r s = blockValue k q (q + 1) s r := by
  simp [blockValue, show ¬ q + 1 ≤ q by omega, show q ≤ q + 1 by omega]

/-- All high-valued block moves are precisely the strip moves; they are also
    automatically bounded by the source height. -/
theorem strip_high_move (k q r s w z t h m : Int) (hq : 3 ≤ q)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) (hm0 : 0 ≤ m)
    (hm : IsBlockMove k q (q + 1) r s w z t h)
    (hv : blockValue k w z t h = 4 + m) :
    StripHits k q r s m ∧ LexLE w t (q + 1) s ∧ LexLE z h (q + 1) s := by
  unfold IsBlockMove CastleNim.Block.IsBlockShift at hm
  have hg : (z = w + 1 ∧ h < t) ∨ (w = z + 1 ∧ t < h) := by
    unfold blockValue orderedBlockValue quotientParity at hv
    simp only [show w ≠ 1 by omega, show z ≠ 1 by omega, ite_false] at hv
    repeat' first | omega | split at hv
  rcases hg with hg | hg
  · have H : w = q - 1 ∧ z = q ∧ ((t = r ∧ s ≤ h ∧ h < r) ∨ (h = s ∧ r ≤ t)) := by omega
    obtain ⟨hw', hz', H⟩ := H
    subst w; subst z
    rw [blockValue_previous_strip k q t h hq hg.2] at hv
    refine ⟨?_, by unfold LexLE; omega, by unfold LexLE; omega⟩
    rcases H with ⟨ht, hh, hhr⟩ | ⟨hh, ht⟩
    · subst t; exact stripHits_of_first_move k q r s m h hh hhr (by omega)
    · subst h; exact stripHits_of_low_coord k q r s m t hs ht (by omega) (by omega)
  · have H : w = q + 1 ∧ z = q ∧ h = s ∧ 0 ≤ t ∧ t < s := by omega
    obtain ⟨hw', hz', hh, ht, hts⟩ := H
    subst w; subst z; subst h
    rw [blockValue_swap_adjacent, blockValue_adjacent_strip k q s t (by omega) hts] at hv
    exact ⟨stripHits_of_high_coord k q r s m t hrk ht hts (by omega), by unfold LexLE; omega,
      by unfold LexLE; omega⟩

private theorem strip_high_witness (k q r s m : Int) (hq : 3 ≤ q)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) (hhit : StripHits k q r s m) :
    ∃ w z t h, IsBlockMove k q (q + 1) r s w z t h ∧
      LexLE w t (q + 1) s ∧ LexLE z h (q + 1) s ∧ blockValue k w z t h = 4 + m := by
  rcases hhit with ⟨j, hj0, hj1, hv⟩ | ⟨j, hj0, hj1, hv⟩
  · refine ⟨q - 1, q, r, r + 1 - j, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
      | (unfold LexLE; omega)
      | skip
    rw [blockValue_previous_strip k q r (r + 1 - j) hq (by omega)]
    unfold firstSuccessorOffset at hv
    omega
  · by_cases hj : j ≤ k - s
    · refine ⟨q - 1, q, s + j - 1, s, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
        | (unfold LexLE; omega)
        | skip
      rw [blockValue_previous_strip k q (s + j - 1) s hq (by omega)]
      unfold secondSuccessorOffset at hv
      rw [ite_eq_left hj] at hv
      omega
    · refine ⟨q + 1, q, s + j - 1 - k, s, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
        | (unfold LexLE; omega)
        | skip
      rw [blockValue_swap_adjacent, blockValue_adjacent_strip k q s (s + j - 1 - k) (by omega)
        (by omega)]
      unfold secondSuccessorOffset at hv
      rw [ite_eq_right hj] at hv
      omega

private theorem strip_low_witness (k q r s m : Int) (hq : 3 ≤ q)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) (hm : 0 ≤ m ∧ m < 4) :
    ∃ w z t h, IsBlockMove k q (q + 1) r s w z t h ∧
      LexLE w t (q + 1) s ∧ LexLE z h (q + 1) s ∧ blockValue k w z t h = m := by
  by_cases ha : m / 2 = q % 2
  · refine ⟨q + m % 2, q, s, s, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
      | (unfold LexLE; omega)
      | skip
    unfold blockValue orderedBlockValue quotientParity
    repeat' first | omega | split
  · let d := 1 - m % 2
    let t := if d = 0 then r else s
    have ht : 0 ≤ t ∧ t < k ∧ (d = 0 → t = r) ∧ (d = 1 → t = s) := by dsimp [d, t]; split <;> omega
    refine ⟨q - 1, q + d, r, t, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
      | (unfold LexLE; omega)
      | skip
    rw [blockValue_eq_quotientParity k (q - 1) (q + d) r t (by omega) (by omega) (by omega)]
    unfold quotientParity; dsimp [d]; omega

theorem mexAtSourceHeight (k q r s : Int) (hk : 0 < k) (hq : 3 ≤ q)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) (hmex : StripMexAt k q r s) :
    Block.MexAtSourceHeight k q (q + 1) r s := by
  have he := blockValue_adjacent_strip k q r s (by omega) hrs
  have hc := Formula.stripOffset_nonneg k q r s hk
  constructor
  · intro w z t h hm hv
    rw [he] at hv
    rcases (strip_high_move k q r s w z t h _ hq hs hrs hrk hc hm hv).1 with ⟨j, hlo, hhi,
      hv'⟩ | ⟨j, hlo, hhi, hv'⟩
    · exact hmex.1 j hlo hhi hv'
    · exact hmex.2.1 j hlo hhi hv'
  · intro m hm0 hm
    by_cases hlow : m < 4
    · exact strip_low_witness k q r s m hq hs hrs hrk ⟨hm0, hlow⟩
    · rw [he] at hm
      obtain ⟨w, z, t, h, hmv, hw, hz, hv⟩ := strip_high_witness k q r s (m - 4) hq hs hrs hrk
        (hmex.2.2 _ (by omega) (by omega))
      exact ⟨w, z, t, h, hmv, hw, hz, by omega⟩

theorem mexAtWitnessCap_of_stripMexAt (k q r s : Nat) (hk : 0 < k) (hq : 3 ≤ q)
    (hrs : s < r) (hrk : r < k) (hmex : StripMexAt k q r s) :
    MexAtWitnessCap k (q * k + r, q * k + k + s) := by
  simpa only [Nat.add_mul, Nat.one_mul] using
    mexAtWitnessCap k q (q + 1) r s hk hrk (by omega)
      (mexAtSourceHeight k q r s (by omega) (by omega) (by omega) (by omega) (by omega) hmex)

end CastleNim.Strip
