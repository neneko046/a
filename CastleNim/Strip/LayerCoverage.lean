import CastleNim.Strip.Chord

namespace CastleNim.Strip.Chord

-- The first residual value is reached by the column's exceptional plateau.
private theorem residual_first (q p n : Int) (hq : 5≤q) (hp : 4≤p)
    (hn : 1≤n ∧ n≤4) : bandOffset (q-1) 2 (p+3) (n+1) = max 6 (p+n-1) := by
  unfold bandOffset bandOffsetWithStep Stationary.bandOffset
  simp (disch := omega) only [ite_eq_right, true_and]
  split <;> omega

-- The early correction condition is preserved by the diagonal move.
private theorem residual_next (q p n m : Int) (hq : 5≤q) (hp : 4≤p)
    (hn : 1≤n ∧ n≤4) (hm : max 6 (p+n-1)<m)
    (hlt : m<bandOffset q p 6 n) : bandOffset (q-1) (p-1) 6 (n+1)=m := by
  have hn3 : n≤3 := by
    by_cases h : n≤3
    · exact h
    ·
      have h4 : n=4 := by omega
      subst n
      unfold bandOffset bandOffsetWithStep Stationary.bandOffset at hlt
      simp (disch := omega) only [ite_eq_right, true_and] at hlt
      omega
  unfold bandOffset bandOffsetWithStep at hlt ⊢
  rw [ite_eq_right (by omega : ¬ (q≤3 ∧ q-1≤p))] at hlt
  rw [ite_eq_right (by omega : ¬ (q-1≤3 ∧ q-1-1≤p-1))]
  by_cases he : q-1≤p ∧ q+n≤7
  · rw [ite_eq_left (by omega : 4≤q ∧ q-1≤p ∧ (6:Int)=6 ∧ q+n≤7)] at hlt
    rw [ite_eq_left (by omega : 4≤q-1 ∧ q-1-1≤p-1 ∧ (6:Int)=6 ∧ q-1+(n+1)≤7)]
    unfold earlyRidgeOffset at hlt ⊢
    by_cases hq5 : q=5
    · subst q
      simp at hlt ⊢
      omega
    · have hq6 : q=6 := by omega
      subst q
      simp at hlt ⊢
      omega
  · rw [ite_eq_right (by omega : ¬ (4≤q ∧ q-1≤p ∧ (6:Int)=6 ∧ q+n≤7))] at hlt
    rw [ite_eq_right (by omega : ¬ (4≤q-1 ∧ q-1-1≤p-1 ∧ (6:Int)=6 ∧ q-1+(n+1)≤7))]
    unfold Stationary.bandOffset at hlt ⊢
    simp (disch := omega) only [ite_eq_right, true_and] at hlt ⊢
    repeat' first | omega | split at hlt | split

private theorem residual_band (q p n m : Int) (hq : 4≤q ∧ q≤8)
    (hp : 2≤p) (hn : 1≤n ∧ n≤4) (hm : 6≤m ∧ p+n-1≤m)
    (hlt : m<bandOffset q p 6 n) :
    (4≤p ∧ bandOffset (q-1) 2 (p+3) (n+1)=m) ∨
      (3≤p ∧ bandOffset (q-1) (p-1) 6 (n+1)=m) := by
  have hp3 : 3≤p := by
    by_cases h : 3≤p
    · exact h
    ·
      have h2 : p=2 := by omega
      subst p
      unfold bandOffset bandOffsetWithStep Stationary.bandOffset at hlt
      simp (disch := omega) only [ite_eq_right, true_and] at hlt
      omega
  by_cases h3 : p=3
  · subst p
    right
    refine ⟨by omega,?_⟩
    by_cases h4 : q=4
    · subst q
      by_cases h : n≤3
      · have hf : bandOffset 4 3 6 n = max 6 (3+n) := by
          unfold bandOffset bandOffsetWithStep earlyRidgeOffset
          simp (disch := omega)
          omega
        rw [hf] at hlt
        omega
      · have hn4 : n=4 := by omega
        subst n
        simp [bandOffset, bandOffsetWithStep, Stationary.bandOffset, stripBaseOffset] at hlt ⊢
        omega
    · have hq5 : 5≤q := by omega
      unfold bandOffset bandOffsetWithStep Stationary.bandOffset at hlt ⊢
      simp (disch := omega) only [ite_eq_right, true_and] at hlt ⊢
      repeat' first | omega | split at hlt | split
  have hp4 : 4≤p := by omega
  by_cases h4 : q=4
  · subst q
    left
    refine ⟨hp4,?_⟩
    unfold bandOffset bandOffsetWithStep Stationary.bandOffset at hlt ⊢
    unfold stripBaseOffset earlyRidgeOffset at hlt ⊢
    simp (disch := omega) only [ite_eq_right, true_and] at hlt ⊢
    repeat' first | omega | split at hlt | split
  have hq5 : 5≤q := by omega
  by_cases h : m=max 6 (p+n-1)
  · exact Or.inl ⟨hp4,(residual_first q p n hq5 hp4 hn).trans h.symm⟩
  · exact Or.inr ⟨hp3,residual_next q p n m hq5 hp4 hn (by omega) hlt⟩

private theorem residual (k q a b m : Int) (hq : 4≤q ∧ q≤8)
    (ha : 2≤a) (hg : b-a=6) (hn : 1≤k+2-b ∧ k+2-b≤4)
    (hm : 6≤m ∧ k-5≤m) (hlt : m<orderedChordOffset k q a b) :
    (4≤a ∧ orderedChordOffset k (q-1) 2 (b-1)=m) ∨
      (3≤a ∧ orderedChordOffset k (q-1) (a-1) (b-1)=m) := by
  rw [orderedChordOffset_eq_bandOffset, hg] at hlt
  have H := residual_band q a (k+2-b) m hq ha hn (by omega) hlt
  simpa only [orderedChordOffset_eq_bandOffset,
    show b-1-2=a+3 by omega, show b-1-(a-1)=6 by omega,
    show k+2-(b-1)=k+2-b+1 by omega] using H

/-- A single witness rule for all six transitions, with two residual candidates. -/
theorem direct_hits (k q a b m : Int) (hk : 5≤k) (hq : 3≤q ∧ q≤8)
    (hv : IsValidChord k a b) (hm : 0≤m) (hlt : m<orderedChordOffset k q a b) : HitsChordOffset k q a b m := by
  have hv' := hv
  unfold IsValidChord at hv'
  have ha : 1≤a := by
    by_cases h : a=0
    · subst a; rw [orderedChordOffset_zero_left k q b (by omega)] at hlt; omega
    · omega
  by_cases hz : m=0
  · refine ⟨0,b-1,by unfold IsChordMove; omega,?_⟩
    rw [orderedChordOffset_zero_left k (q-1) (b-1) (by omega)]; omega
  by_cases hn : 5<k+2-b
  · have h := orderedChordOffset_eq_margin_sub_five k q a b ha hn
    refine ⟨b-1,k-3-m,by unfold IsChordMove; omega,?_⟩
    rw [orderedChordOffset_eq_margin_sub_five k (q-1) (b-1) (k-3-m) (by omega) (by omega)]; omega
  by_cases hs : b-a≤5 ∨ a=1
  · have h : orderedChordOffset k q a b = k+2-b := by
      rcases hs with h|h
      · exact orderedChordOffset_eq_margin_of_gap_le_five k q a b ha h (by omega)
      · subst a; exact orderedChordOffset_one_left k q b (by omega) (by omega)
    refine ⟨b-1,k+2-m,by unfold IsChordMove; omega,?_⟩
    rw [orderedChordOffset_eq_margin_of_gap_le_five k (q-1) (b-1) (k+2-m) (by omega) (by omega) (by omega)]; omega
  by_cases hl : m<k-3-a
  · refine ⟨a-1,k-3-m,by unfold IsChordMove; omega,?_⟩
    rw [orderedChordOffset_eq_margin_sub_five k (q-1) (a-1) (k-3-m) (by omega) (by omega)]; omega
  have hr : 4≤q ∧ k+2-b≤4 ∧ (b-a=6 ∨ a=2) := by
    by_cases h : 4≤q ∧ k+2-b≤4 ∧ (b-a=6 ∨ a=2)
    · exact h
    · have hh := orderedChordOffset_eq_of_not_exceptional k q a b (by omega) (by omega) (by omega) (by omega) h
      omega
  by_cases hg : b-a=6
  · by_cases hnear : m=k+3-b
    · refine ⟨1,b-1,by unfold IsChordMove; omega,?_⟩
      rw [orderedChordOffset_one_left k (q-1) (b-1) (by omega) (by omega)]; omega
    by_cases hlow : m≤5
    · refine ⟨a-1,k+2-m,by unfold IsChordMove; omega,?_⟩
      rw [orderedChordOffset_eq_margin_of_gap_le_five k (q-1) (a-1) (k+2-m) (by omega) (by omega) (by omega)]; omega
    by_cases hbase : m<k-5
    · refine ⟨k-3-m,b-1,by unfold IsChordMove; omega,?_⟩
      by_cases h : m=6 ∧ k+2-b=4
      · rw [orderedChordOffset_eq_six_of_margin_eq_five k (q-1) (k-3-m) (b-1) (by omega) (by omega) (by omega)]; omega
      · rw [orderedChordOffset_eq_of_seven_le_gap k (q-1) (k-3-m) (b-1) (by omega) (by omega) (by omega) (by omega)]; omega
    rcases residual k q a b m (by omega) (by omega) hg (by omega) (by omega) hlt with ⟨h,he⟩|⟨h,he⟩
    · exact ⟨2,b-1,by unfold IsChordMove; omega,he⟩
    · exact ⟨a-1,b-1,by unfold IsChordMove; omega,he⟩
  · have eq := orderedChordOffset_eq_max_of_left_eq_two k q a b (by omega) (by omega) (by omega) (by omega)
    refine ⟨1,k+2-m,by unfold IsChordMove; omega,?_⟩
    rw [orderedChordOffset_one_left k (q-1) (k+2-m) (by omega) (by omega)]; omega

end CastleNim.Strip.Chord
