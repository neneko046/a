import CastleNim.Strip.Ridge

namespace CastleNim.Strip.Chord

/-- Coverage on ordinary chords, with the shared mex certificate on the ridge. -/
theorem hitsChordOffset_of_lt (k q a b m : Int) (hk : 5 ≤ k) (hq : 3 ≤ q ∧ q ≤ 8)
    (hv : IsValidChord k a b) (hm : 0 ≤ m) (hlt : m < orderedChordOffset k q a b) :
    HitsChordOffset k q a b m := by
  have hv' := hv
  unfold IsValidChord at hv'
  by_cases hridge : 4 ≤ q ∧ 2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4
  · exact (ridge_mex k q a b hridge.1 hridge.2.1 hridge.2.2.1 (by omega)).2 m hm hlt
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
  have eq := orderedChordOffset_eq_max_of_left_eq_two k q a b (by omega) (by omega) (by omega)
    (by omega)
  refine ⟨1, k + 2 - m, by unfold IsChordMove; omega, ?_⟩
  rw [orderedChordOffset_one_left k (q - 1) (k + 2 - m) (by omega) (by omega)]; omega

end CastleNim.Strip.Chord
