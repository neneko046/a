import CastleNim.Strip.Chord

namespace CastleNim.Strip.Chord

private theorem prev_bandOffset_eq_or_eq_of_le_six (q p n m : Int) (hq : 4 ≤ q ∧ q ≤ 8)
    (hp : 2 ≤ p ∧ p ≤ 6) (hn : 1 ≤ n ∧ n ≤ 4) (hm : 6 ≤ m ∧ p + n - 1 ≤ m)
    (hlt : m < bandOffset q p 6 n) :
    (4 ≤ p ∧ bandOffset (q - 1) 2 (p + 3) (n + 1) = m) ∨
      (3 ≤ p ∧ bandOffset (q - 1) (p - 1) 6 (n + 1) = m) := by
  have hq' : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
  have hn' : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  have hp' : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hq' with rfl | rfl | rfl | rfl | rfl <;> rcases hn' with rfl | rfl | rfl | rfl <;>
    rcases hp' with rfl | rfl | rfl | rfl | rfl <;>
    simp [bandOffset, layerBandOffset, stripBaseOffset, transientRidgeOffset,
      Stationary.bandOffset] at hm hlt ⊢ <;> omega

private theorem prev_bandOffset_eq_or_eq_of_seven_le (q p n m : Int) (hq : 4 ≤ q ∧ q ≤ 8)
    (hp : 7 ≤ p) (hn : 1 ≤ n ∧ n ≤ 4) (hm : 6 ≤ m ∧ p + n - 1 ≤ m)
    (hlt : m < bandOffset q p 6 n) :
    (4 ≤ p ∧ bandOffset (q - 1) 2 (p + 3) (n + 1) = m) ∨
      (3 ≤ p ∧ bandOffset (q - 1) (p - 1) 6 (n + 1) = m) := by
  have hq' : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
  have hn' : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hq' with rfl | rfl | rfl | rfl | rfl <;> rcases hn' with rfl | rfl | rfl | rfl <;>
    simp (disch := omega) [bandOffset, layerBandOffset, stripBaseOffset, transientRidgeOffset,
      Stationary.bandOffset] at hlt ⊢ <;> omega

private theorem prev_bandOffset_eq_or_eq_of_gap_eq_six (q p n m : Int) (hq : 4 ≤ q ∧ q ≤ 8)
    (hp : 2 ≤ p) (hn : 1 ≤ n ∧ n ≤ 4) (hm : 6 ≤ m ∧ p + n - 1 ≤ m)
    (hlt : m < bandOffset q p 6 n) :
    (4 ≤ p ∧ bandOffset (q - 1) 2 (p + 3) (n + 1) = m) ∨
      (3 ≤ p ∧ bandOffset (q - 1) (p - 1) 6 (n + 1) = m) := by
  by_cases h : p ≤ 6
  · exact prev_bandOffset_eq_or_eq_of_le_six q p n m hq ⟨hp, h⟩ hn hm hlt
  · exact prev_bandOffset_eq_or_eq_of_seven_le q p n m hq (by omega) hn hm hlt

private theorem prev_orderedChordOffset_eq_or_eq_of_gap_eq_six (k q a b m : Int) (hq : 4 ≤ q ∧
    q ≤ 8)
    (ha : 2 ≤ a) (hg : b - a = 6) (hn : 1 ≤ k + 2 - b ∧ k + 2 - b ≤ 4)
    (hm : 6 ≤ m ∧ k - 5 ≤ m) (hlt : m < orderedChordOffset k q a b) :
    (4 ≤ a ∧ orderedChordOffset k (q - 1) 2 (b - 1) = m) ∨
      (3 ≤ a ∧ orderedChordOffset k (q - 1) (a - 1) (b - 1) = m) := by
  rw [orderedChordOffset_eq_bandOffset, hg] at hlt
  have H := prev_bandOffset_eq_or_eq_of_gap_eq_six q a (k + 2 - b) m hq ha hn (by omega) hlt
  simpa only [orderedChordOffset_eq_bandOffset,
    show b - 1 - 2 = a + 3 by omega, show b - 1 - (a - 1) = 6 by omega,
    show k + 2 - (b - 1) = k + 2 - b + 1 by omega] using H

/-- A single witness rule for all six transitions, with two residual candidates. -/
theorem hitsChordOffset_of_lt (k q a b m : Int) (hk : 5 ≤ k) (hq : 3 ≤ q ∧ q ≤ 8)
    (hv : IsValidChord k a b) (hm : 0 ≤ m) (hlt : m < orderedChordOffset k q a b)
      : HitsChordOffset k q a b m := by
  have hv' := hv
  unfold IsValidChord at hv'
  have ha : 1 ≤ a := by
    by_cases h : a = 0
    · subst a; rw [orderedChordOffset_zero_left k q b (by omega)] at hlt; omega
    · omega
  by_cases hz : m = 0
  · refine ⟨0, b - 1, by unfold IsChordMove; omega, ?_⟩
    rw [orderedChordOffset_zero_left k (q - 1) (b - 1) (by omega)]; omega
  by_cases hn : 5 < k + 2 - b
  · have h := orderedChordOffset_eq_margin_sub_five k q a b ha hn
    refine ⟨b - 1, k - 3 - m, by unfold IsChordMove; omega, ?_⟩
    rw [orderedChordOffset_eq_margin_sub_five k (q - 1) (b - 1) (k - 3 - m) (by omega)
      (by omega)]; omega
  by_cases hs : b - a ≤ 5 ∨ a = 1
  · have h : orderedChordOffset k q a b = k + 2 - b := by
      rcases hs with h | h
      · exact orderedChordOffset_eq_margin_of_gap_le_five k q a b ha h (by omega)
      · subst a; exact orderedChordOffset_one_left k q b (by omega) (by omega)
    refine ⟨b - 1, k + 2 - m, by unfold IsChordMove; omega, ?_⟩
    rw [orderedChordOffset_eq_margin_of_gap_le_five k (q - 1) (b - 1) (k + 2 - m) (by omega)
      (by omega) (by omega)]; omega
  by_cases hl : m < k - 3 - a
  · refine ⟨a - 1, k - 3 - m, by unfold IsChordMove; omega, ?_⟩
    rw [orderedChordOffset_eq_margin_sub_five k (q - 1) (a - 1) (k - 3 - m) (by omega)
      (by omega)]; omega
  have hr : 4 ≤ q ∧ k + 2 - b ≤ 4 ∧ (b - a = 6 ∨ a = 2) := by
    by_cases h : 4 ≤ q ∧ k + 2 - b ≤ 4 ∧ (b - a = 6 ∨ a = 2)
    · exact h
    · have hh := orderedChordOffset_eq_of_not_exceptional k q a b (by omega) (by omega) (by omega)
        (by omega) h
      omega
  by_cases hg : b - a = 6
  · by_cases hnear : m = k + 3 - b
    · refine ⟨1, b - 1, by unfold IsChordMove; omega, ?_⟩
      rw [orderedChordOffset_one_left k (q - 1) (b - 1) (by omega) (by omega)]; omega
    by_cases hlow : m ≤ 5
    · refine ⟨a - 1, k + 2 - m, by unfold IsChordMove; omega, ?_⟩
      rw [orderedChordOffset_eq_margin_of_gap_le_five k (q - 1) (a - 1) (k + 2 - m) (by omega)
        (by omega) (by omega)]; omega
    by_cases hbase : m < k - 5
    · refine ⟨k - 3 - m, b - 1, by unfold IsChordMove; omega, ?_⟩
      by_cases h : m = 6 ∧ k + 2 - b = 4
      · rw [orderedChordOffset_eq_six_of_margin_eq_five k (q - 1) (k - 3 - m) (b - 1) (by omega)
          (by omega) (by omega)]; omega
      · rw [orderedChordOffset_eq_of_seven_le_gap k (q - 1) (k - 3 - m) (b - 1) (by omega)
          (by omega) (by omega) (by omega)]; omega
    rcases prev_orderedChordOffset_eq_or_eq_of_gap_eq_six k q a b m (by omega) (by omega) hg
      (by omega) (by omega) hlt with ⟨h, he⟩ | ⟨h, he⟩
    · exact ⟨2, b - 1, by unfold IsChordMove; omega, he⟩
    · exact ⟨a - 1, b - 1, by unfold IsChordMove; omega, he⟩
  · have eq := orderedChordOffset_eq_max_of_left_eq_two k q a b (by omega) (by omega) (by omega)
      (by omega)
    refine ⟨1, k + 2 - m, by unfold IsChordMove; omega, ?_⟩
    rw [orderedChordOffset_one_left k (q - 1) (k + 2 - m) (by omega) (by omega)]; omega

end CastleNim.Strip.Chord
