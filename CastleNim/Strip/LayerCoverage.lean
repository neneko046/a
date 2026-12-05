import CastleNim.Strip.Chord

namespace CastleNim.Strip.Chord

private theorem ridge_floor (q p n : Int) (hq : 4 ≤ q)
    (hp : 4 ≤ p) (hn : 1 ≤ n ∧ n ≤ 4) :
    bandOffset (q - 1) 2 (p + 3) (n + 1) =
      if q = 4 ∨ n = 4 then p + n - 1 else max 6 (p + n - 1) := by
  by_cases hq4 : q = 4 <;> by_cases hn4 : n = 4 <;>
    simp (disch := omega) [bandOffset, layerBandOffset, stripBaseOffset,
      Stationary.bandOffset, hq4, hn4] <;> omega

-- The source and diagonal share the same transient condition away from the endpoints.
private theorem ridge_value (q p n : Int) (hq : 4 ≤ q)
    (hp : 2 ≤ p) (hn : 1 ≤ n ∧ n ≤ 4) :
    bandOffset q p 6 n =
      if q - 1 ≤ p ∧ q + n ≤ 7 then transientRidgeOffset (p + n + 4) q p
      else p + n + n % 2 + (if p ≤ 4 ∧ n ≤ 2 then 2 else 0) := by
  unfold bandOffset layerBandOffset
  rw [ite_eq_right (by omega : ¬(q ≤ 3 ∧ q - 1 ≤ p))]
  by_cases ht : q - 1 ≤ p ∧ q + n ≤ 7
  · rw [ite_eq_left ht,
      ite_eq_left (by omega : 4 ≤ q ∧ q - 1 ≤ p ∧ (6 : Int) = 6 ∧ q + n ≤ 7)]
    congr 1 <;> omega
  · rw [ite_eq_right ht,
      ite_eq_right (by omega : ¬(4 ≤ q ∧ q - 1 ≤ p ∧ (6 : Int) = 6 ∧ q + n ≤ 7))]
    unfold Stationary.bandOffset
    simp (disch := omega) only [true_and, ite_eq_left, ite_eq_right]

private theorem ridge_end (q p n : Int) (hq : 4 ≤ q) (hp : 3 ≤ p)
    (hn : 1 ≤ n ∧ n ≤ 4) (he : q = 4 ∨ n = 4) :
    bandOffset q p 6 n = max 6 (p + n) ∧
      bandOffset (q - 1) (p - 1) 6 (n + 1) = n + 2 := by
  constructor
  · rw [ridge_value q p n hq (by omega) hn]
    rcases he with rfl | rfl
    · unfold transientRidgeOffset
      simp (disch := omega) only [ite_eq_left, true_and]
      repeat' first | omega | split
    · rw [ite_eq_right (by omega : ¬(q - 1 ≤ p ∧ q + 4 ≤ 7)),
        ite_eq_right (by omega : ¬(p ≤ 4 ∧ (4 : Int) ≤ 2))]
      omega
  · rcases he with rfl | rfl <;>
      simp (disch := omega) [bandOffset, layerBandOffset, stripBaseOffset,
        Stationary.bandOffset] <;> omega

private theorem ridge_end_arith (p n : Int) (hp : 3 ≤ p) (hn : 1 ≤ n ∧ n ≤ 4) :
    let t := max 6 (p + n - 1)
    max 6 (p + n) =
      if n + 2 = t ∨ (if 4 ≤ p then p + n - 1 else -1) = t then
        if n + 2 = t + 1 then t + 2 else t + 1
      else t := by
  dsimp only
  by_cases h : 4 ≤ p
  · rw [ite_eq_left h]
    repeat' first | omega | split
  · rw [ite_eq_right h]
    repeat' first | omega | split

private theorem ridge_transient_arith (q p n : Int) (hq : 5 ≤ q)
    (hp : q - 1 ≤ p) (hn : 1 ≤ n) (ht : q + n ≤ 7) :
    let t := max 6 (p + n - 1)
    transientRidgeOffset (p + n + 4) q p =
      if transientRidgeOffset (p + n + 4) (q - 1) (p - 1) = t + 1 then t + 2 else t + 1 := by
  dsimp only
  unfold transientRidgeOffset
  by_cases h : q ≤ 5
  · rw [ite_eq_left h, ite_eq_left (by omega : q - 1 ≤ 5)]
    repeat' first | omega | split
  · rw [ite_eq_right h, ite_eq_left (by omega : q - 1 ≤ 5)]
    repeat' first | omega | split

private theorem ridge_stationary_arith (p n : Int) (hp : 3 ≤ p) (hn : 1 ≤ n ∧ n ≤ 3) :
    let t := max 6 (p + n - 1)
    let d := p + n + (n + 1) % 2 + (if p - 1 ≤ 4 ∧ n + 1 ≤ 2 then 2 else 0)
    p + n + n % 2 + (if p ≤ 4 ∧ n ≤ 2 then 2 else 0) =
      if d = t ∨ (if 4 ≤ p then t else -1) = t then
        if d = t + 1 then t + 2 else t + 1
      else t := by
  dsimp only
  by_cases h : 4 ≤ p
  · rw [ite_eq_left h]
    simp only [or_true, ite_true]
    repeat' first | omega | split
  · rw [ite_eq_right h]
    repeat' first | omega | split

-- The ordinary successors leave a threshold t. Only the floor and diagonal
-- can contribute labels at or above t (absent candidates have value -1).
private theorem ridge_recurrence (q p n : Int) (hq : 4 ≤ q)
    (hp : 2 ≤ p) (hn : 1 ≤ n ∧ n ≤ 4) :
    let t := max 6 (p + n - 1)
    let d := if 3 ≤ p then bandOffset (q - 1) (p - 1) 6 (n + 1) else -1
    let f := if 4 ≤ p then bandOffset (q - 1) 2 (p + 3) (n + 1) else -1
    bandOffset q p 6 n =
      if d = t ∨ f = t then if d = t + 1 then t + 2 else t + 1 else t := by
  dsimp only
  have hf : (if 4 ≤ p then bandOffset (q - 1) 2 (p + 3) (n + 1) else -1) =
      if 4 ≤ p then
        (if q = 4 ∨ n = 4 then p + n - 1 else max 6 (p + n - 1))
      else -1 := by
    by_cases h : 4 ≤ p
    · rw [ite_eq_left h, ite_eq_left h]
      exact ridge_floor q p n hq h hn
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hf]
  by_cases hp2 : p = 2
  · subst p
    simp (disch := omega) [bandOffset, layerBandOffset, Stationary.bandOffset]
    repeat' first | omega | split
  · have hp3 : 3 ≤ p := by omega
    rw [ite_eq_left hp3]
    by_cases he : q = 4 ∨ n = 4
    · obtain ⟨hs, hd⟩ := ridge_end q p n hq hp3 hn he
      rw [hs, hd, ite_eq_left he]
      exact ridge_end_arith p n hp3 hn
    · rw [ite_eq_right he, ridge_value q p n hq hp hn,
        ridge_value (q - 1) (p - 1) (n + 1) (by omega) (by omega) (by omega)]
      have ht : (q - 1 - 1 ≤ p - 1 ∧ q - 1 + (n + 1) ≤ 7) ↔
          (q - 1 ≤ p ∧ q + n ≤ 7) := by omega
      rw [ht, show p - 1 + (n + 1) + 4 = p + n + 4 by omega,
        show p - 1 + (n + 1) = p + n by omega]
      by_cases h : q - 1 ≤ p ∧ q + n ≤ 7
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega : 4 ≤ p)]
        simp only [or_true, ite_true]
        exact ridge_transient_arith q p n (by omega) h.1 hn.1 h.2
      · rw [ite_eq_right h, ite_eq_right h]
        exact ridge_stationary_arith p n hp3 (by omega)

private theorem ridge_witness (q p n m : Int) (hq : 4 ≤ q ∧ q ≤ 8)
    (hp : 2 ≤ p) (hn : 1 ≤ n ∧ n ≤ 4) (hm : 6 ≤ m ∧ p + n - 1 ≤ m)
    (hlt : m < bandOffset q p 6 n) :
    (4 ≤ p ∧ bandOffset (q - 1) 2 (p + 3) (n + 1) = m) ∨
      (3 ≤ p ∧ bandOffset (q - 1) (p - 1) 6 (n + 1) = m) := by
  have H := ridge_recurrence q p n hq.1 hp hn
  dsimp only at H
  rw [H] at hlt
  clear H
  by_cases hp3 : 3 ≤ p <;> by_cases hp4 : 4 ≤ p <;>
    simp only [hp3, hp4, ite_true, ite_false] at hlt <;>
    repeat' first | omega | split at hlt

private theorem ridge_chord_witness (k q a b m : Int) (hq : 4 ≤ q ∧ q ≤ 8)
    (ha : 2 ≤ a) (hg : b - a = 6) (hn : 1 ≤ k + 2 - b ∧ k + 2 - b ≤ 4)
    (hm : 6 ≤ m ∧ k - 5 ≤ m) (hlt : m < orderedChordOffset k q a b) :
    (4 ≤ a ∧ orderedChordOffset k (q - 1) 2 (b - 1) = m) ∨
      (3 ≤ a ∧ orderedChordOffset k (q - 1) (a - 1) (b - 1) = m) := by
  rw [orderedChordOffset_eq_bandOffset, hg] at hlt
  have H := ridge_witness q a (k + 2 - b) m hq ha hn (by omega) hlt
  simpa only [orderedChordOffset_eq_bandOffset,
    show b - 1 - 2 = a + 3 by omega, show b - 1 - (a - 1) = 6 by omega,
    show k + 2 - (b - 1) = k + 2 - b + 1 by omega] using H

/-- A single witness rule for all six transitions, with two residual candidates. -/
theorem hitsChordOffset_of_lt (k q a b m : Int) (hk : 5 ≤ k) (hq : 3 ≤ q ∧ q ≤ 8)
    (hv : IsValidChord k a b) (hm : 0 ≤ m) (hlt : m < orderedChordOffset k q a b) :
    HitsChordOffset k q a b m := by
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
    rcases ridge_chord_witness k q a b m (by omega) (by omega) hg
      (by omega) (by omega) hlt with ⟨h, he⟩ | ⟨h, he⟩
    · exact ⟨2, b - 1, by unfold IsChordMove; omega, he⟩
    · exact ⟨a - 1, b - 1, by unfold IsChordMove; omega, he⟩
  · have eq := orderedChordOffset_eq_max_of_left_eq_two k q a b (by omega) (by omega) (by omega)
      (by omega)
    refine ⟨1, k + 2 - m, by unfold IsChordMove; omega, ?_⟩
    rw [orderedChordOffset_one_left k (q - 1) (k + 2 - m) (by omega) (by omega)]; omega

end CastleNim.Strip.Chord
