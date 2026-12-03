import CastleNim.AdjacentStrip.Band.Value

namespace CastleNim.AdjacentStrip.Band



-- Residual ridge: only the top value needs the diagonal witness.
theorem ridge_top (k q a b m : Int) (hq : 3≤q ∧ q≤8)
    (hv : IsValidChord k a b) (ha : 2≤a) (hg : b-a=6)
    (hn : 1≤k+2-b ∧ k+2-b≤3) (hm : 7≤m ∧ k-4≤m)
    (hlt : m<orderedChordOffset k q a b) : orderedChordOffset k (q-1) (a-1) (b-1) = m := by
  unfold IsValidChord at hv
  unfold orderedChordOffset bandOffsetWithStep at hlt ⊢
  rw [hg] at hlt
  rw [show b-1-(a-1)=6 by omega, show k+2-(b-1)=k+2-b+1 by omega]
  by_cases hq3 : q≤3
  · rw [ite_eq_left (by omega)] at hlt
    simp [stripBaseOffset, show k+2-b≤5 by omega] at hlt
    omega
  rw [ite_eq_right (by omega)] at hlt
  by_cases he : q-1≤a ∧ q+(k+2-b)≤7
  · rw [ite_eq_left (by omega)] at hlt
    have hq5 : 5≤q := by
      by_cases h : q=4
      · subst q
        simp [earlyRidgeOffset] at hlt
        omega
      · omega
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hq56 : q=5 ∨ q=6 := by omega
    rcases hq56 with rfl | rfl
    · simp [earlyRidgeOffset] at hlt ⊢
      omega
    · simp [earlyRidgeOffset] at hlt ⊢
      split at hlt <;> omega
  · rw [ite_eq_right (by omega)] at hlt
    unfold Periodic.bandOffset at hlt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at hlt
    have ha3 : 3≤a := by
      by_cases h : a=2
      · rw [h] at hlt
        split at hlt <;> omega
      · omega
    have hq5 : 5≤q := by omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold Periodic.bandOffset
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    split at hlt <;> split <;> omega

theorem ridge_six (k q a b : Int) (hk : 5≤k) (hq : 3≤q ∧ q≤8)
    (hv : IsValidChord k a b) (ha : 2≤a) (hg : b-a=6)
    (hn : 1≤k+2-b ∧ k+2-b≤3) (hm : k-4≤6)
    (hlt : 6<orderedChordOffset k q a b) : 5≤q ∧ 3≤a ∧ k≤11 := by
  unfold IsValidChord at hv
  unfold orderedChordOffset bandOffsetWithStep at hlt
  try dsimp only at hlt
  unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset CastleNim.earlyRidgeOffset at hlt
  repeat' first | omega | split at hlt

-- One structured witness-selection argument for all six transitions.
theorem hitsChordOffset_of_lt (k q a b m : Int) (hk : 5≤k) (hq : 3≤q ∧ q≤8)
    (hv : IsValidChord k a b) (hm : 0≤m) (hlt : m<orderedChordOffset k q a b) : HitsChordOffset k q a b m := by
  have hv' := hv
  unfold IsValidChord at hv'
  have ha : 1≤a := by
    by_cases h : a=0
    · subst a; rw [orderedChordOffset_zero_left k q b (by omega)] at hlt; omega
    · omega
  by_cases hz : m=0
  · refine ⟨0,b-1,?_,?_⟩
    · unfold IsChordMove; omega
    · rw [orderedChordOffset_zero_left k (q-1) (b-1) (by omega)]; omega
  by_cases hn : 5<k+2-b
  · have h := orderedChordOffset_eq_margin_sub_five k q a b ha hn
    refine ⟨b-1,k-3-m,?_,?_⟩
    · unfold IsChordMove; omega
    · rw [orderedChordOffset_eq_margin_sub_five k (q-1) (b-1) (k-3-m) (by omega) (by omega)]; omega
  by_cases hs : b-a≤5 ∨ a=1
  · have h : orderedChordOffset k q a b = k+2-b := by
      rcases hs with h|h
      · exact orderedChordOffset_eq_margin_of_gap_le_five k q a b ha h (by omega)
      · subst a; exact orderedChordOffset_one_left k q b (by omega) (by omega)
    refine ⟨b-1,k+2-m,?_,?_⟩
    · unfold IsChordMove; omega
    · rw [orderedChordOffset_eq_margin_of_gap_le_five k (q-1) (b-1) (k+2-m) (by omega) (by omega) (by omega)]; omega
  by_cases hl : m<k-3-a
  · refine ⟨a-1,k-3-m,?_,?_⟩
    · unfold IsChordMove; omega
    · rw [orderedChordOffset_eq_margin_sub_five k (q-1) (a-1) (k-3-m) (by omega) (by omega)]; omega
  have hr : 4≤q ∧ k+2-b≤4 ∧ (b-a=6 ∨ a=2) := by
    by_cases h : 4≤q ∧ k+2-b≤4 ∧ (b-a=6 ∨ a=2)
    · exact h
    · have hh := orderedChordOffset_eq_of_not_exceptional k q a b (by omega) (by omega) (by omega) (by omega) h
      omega
  by_cases hg : b-a=6
  · by_cases hnear : m=k+3-b
    · refine ⟨1,b-1,?_,?_⟩
      · unfold IsChordMove; omega
      · rw [orderedChordOffset_one_left k (q-1) (b-1) (by omega) (by omega)]; omega
    by_cases hlow : m≤5
    · refine ⟨a-1,k+2-m,?_,?_⟩
      · unfold IsChordMove; omega
      · rw [orderedChordOffset_eq_margin_of_gap_le_five k (q-1) (a-1) (k+2-m) (by omega) (by omega) (by omega)]; omega
    by_cases hend : k+2-b=4 ∧ m=6
    · have h : 3≤a := by
        by_cases h : 3≤a
        · exact h
        · have hh : a=2 := by omega
          have eq : orderedChordOffset k q a b = 6 := by
            unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset CastleNim.earlyRidgeOffset
            repeat' first | omega | split
          omega
      refine ⟨a-1,b-1,?_,?_⟩
      · unfold IsChordMove; omega
      · rw [orderedChordOffset_eq_six_of_margin_eq_five k (q-1) (a-1) (b-1) (by omega) (by omega) (by omega)]; omega
    by_cases hlong : 2≤k-3-m
    · refine ⟨k-3-m,b-1,?_,?_⟩
      · unfold IsChordMove; omega
      · rw [orderedChordOffset_eq_of_seven_le_gap k (q-1) (k-3-m) (b-1) hlong (by omega) (by omega) (by omega)]; omega
    have hn' : k+2-b≤3 := by
      by_cases h : k+2-b≤3
      · exact h
      · have eq : orderedChordOffset k q a b = k-4 := by
          unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset CastleNim.earlyRidgeOffset
          repeat' first | omega | split
        omega
    by_cases h6 : m=6
    · have hh := ridge_six k q a b hk hq hv (by omega) hg (by omega) (by omega) (by omega)
      refine ⟨2,b-1,?_,?_⟩
      · unfold IsChordMove; omega
      · rw [orderedChordOffset_eq_six_of_step_le_eleven k (q-1) (b-1) (by omega) (by omega) (by omega) (by omega)]; omega
    have ht := ridge_top k q a b m hq hv (by omega) hg (by omega) (by omega) hlt
    exact ⟨a-1,b-1,by unfold IsChordMove; omega,ht⟩
  · have eq := orderedChordOffset_eq_max_of_left_eq_two k q a b (by omega) (by omega) (by omega) (by omega)
    refine ⟨1,k+2-m,?_,?_⟩
    · unfold IsChordMove; omega
    · rw [orderedChordOffset_one_left k (q-1) (k+2-m) (by omega) (by omega)]; omega

end CastleNim.AdjacentStrip.Band
