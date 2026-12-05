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
      simp (disch := omega) only [ite_eq_left]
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
      simp only [ht, show p - 1 + (n + 1) = p + n by omega]
      by_cases h : q - 1 ≤ p ∧ q + n ≤ 7
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega : 4 ≤ p)]
        simp only [or_true, ite_true]
        exact ridge_transient_arith q p n (by omega) h.1 hn.1 h.2
      · rw [ite_eq_right h, ite_eq_right h]
        exact ridge_stationary_arith p n hp3 (by omega)

private theorem ridge_diagonal_label (q p n : Int) :
    orderedChordOffset (p + n + 4) (q - 1) (p - 1) (p + 5) =
      bandOffset (q - 1) (p - 1) 6 (n + 1) := by
  rw [orderedChordOffset_eq_bandOffset, show p + 5 - (p - 1) = 6 by omega,
    show p + n + 4 + 2 - (p + 5) = n + 1 by omega]

private theorem ridge_floor_label (q p n : Int) :
    orderedChordOffset (p + n + 4) (q - 1) 2 (p + 5) =
      bandOffset (q - 1) 2 (p + 3) (n + 1) := by
  rw [orderedChordOffset_eq_bandOffset, show p + 5 - 2 = p + 3 by omega,
    show p + n + 4 + 2 - (p + 5) = n + 1 by omega]

/-- The three ordinary rays and the two exceptional positions give the exact
    set of reachable labels from a ridge chord. -/
theorem ridge_hits_iff (q p n m : Int) (hq : 4 ≤ q) (hp : 2 ≤ p)
    (hn : 1 ≤ n ∧ n ≤ 4) :
    HitsChordOffset (p + n + 4) q p (p + 6) m ↔
      (0 ≤ m ∧ m ≤ 5) ∨ (n + 3 ≤ m ∧ m ≤ p + n - 2) ∨
      (3 ≤ p ∧ bandOffset (q - 1) (p - 1) 6 (n + 1) = m) ∨
      (4 ≤ p ∧ bandOffset (q - 1) 2 (p + 3) (n + 1) = m) := by
  constructor
  · rintro ⟨x, y, hm, he⟩
    unfold IsChordMove at hm
    rcases hm with H | H | H | H
    · obtain ⟨_, rfl, hy, hy'⟩ := H
      by_cases hd : y = p + 5
      · subst y
        by_cases h : 3 ≤ p
        · rw [ridge_diagonal_label] at he
          exact Or.inr (Or.inr (Or.inl ⟨h, he⟩))
        · rw [show p - 1 = 1 by omega, orderedChordOffset_one_left _ _ _
            (by omega) (by omega)] at he
          omega
      · by_cases h : 5 < p + n + 4 + 2 - y
        · rw [orderedChordOffset_eq_margin_sub_five _ _ _ _ (by omega) h] at he
          omega
        · rw [orderedChordOffset_eq_margin_of_gap_le_five _ _ _ _
            (by omega) (by omega) (by omega)] at he
          omega
    · omega
    · obtain ⟨hx, hx', rfl⟩ := H
      by_cases h0 : x = 0
      · subst x
        rw [orderedChordOffset_zero_left _ _ _ (by omega)] at he
        omega
      by_cases h1 : x = 1
      · subst x
        rw [orderedChordOffset_one_left _ _ _ (by omega) (by omega)] at he
        omega
      by_cases hd : x = p - 1
      · subst x
        rw [show p + 6 - 1 = p + 5 by omega, ridge_diagonal_label] at he
        exact Or.inr (Or.inr (Or.inl ⟨by omega, he⟩))
      by_cases hf : x = 2
      · subst x
        rw [show p + 6 - 1 = p + 5 by omega, ridge_floor_label] at he
        exact Or.inr (Or.inr (Or.inr ⟨by omega, he⟩))
      rw [orderedChordOffset_eq_of_seven_le_gap _ _ _ _
        (by omega) (by omega) (by omega) (by omega)] at he
      omega
    · obtain ⟨rfl, hy, hy'⟩ := H
      rw [orderedChordOffset_eq_margin_of_gap_le_five _ _ _ _
        (by omega) (by omega) (by omega)] at he
      omega
  · rintro (H | H | H | H)
    · by_cases h0 : m = 0
      · refine ⟨0, p + 5, by unfold IsChordMove; omega, ?_⟩
        rw [orderedChordOffset_zero_left _ _ _ (by omega)]
        omega
      by_cases h : m ≤ n
      · refine ⟨p - 1, p + n + 1 - m, by unfold IsChordMove; omega, ?_⟩
        rw [orderedChordOffset_eq_margin_sub_five _ _ _ _ (by omega) (by omega)]
        omega
      by_cases h1 : m = n + 1
      · refine ⟨1, p + 5, by unfold IsChordMove; omega, ?_⟩
        rw [orderedChordOffset_one_left _ _ _ (by omega) (by omega)]
        omega
      refine ⟨p - 1, p + n + 6 - m, by unfold IsChordMove; omega, ?_⟩
      rw [orderedChordOffset_eq_margin_of_gap_le_five _ _ _ _
        (by omega) (by omega) (by omega)]
      omega
    · refine ⟨p + n + 1 - m, p + 5, by unfold IsChordMove; omega, ?_⟩
      rw [orderedChordOffset_eq_of_seven_le_gap _ _ _ _
        (by omega) (by omega) (by omega) (by omega)]
      omega
    · exact ⟨p - 1, p + 5, by unfold IsChordMove; omega,
        (ridge_diagonal_label q p n).trans H.2⟩
    · exact ⟨2, p + 5, by unfold IsChordMove; omega, (ridge_floor_label q p n).trans H.2⟩

private theorem two_candidate_mex (t d f r : Int) (hf : f ≤ t)
    (hr : r = if d = t ∨ f = t then if d = t + 1 then t + 2 else t + 1 else t) :
    t ≤ r ∧ r ≠ d ∧ r ≠ f ∧ (∀ m, t ≤ m → m < r → m = d ∨ m = f) := by
  repeat' split at hr
  all_goals
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro m hm hlt
    omega

private theorem ridge_mex_band (q p n : Int) (hq : 4 ≤ q) (hp : 2 ≤ p)
    (hn : 1 ≤ n ∧ n ≤ 4) :
    ¬ HitsChordOffset (p + n + 4) q p (p + 6) (bandOffset q p 6 n) ∧
    (∀ m, 0 ≤ m → m < bandOffset q p 6 n → HitsChordOffset (p + n + 4) q p (p + 6) m) := by
  let t := max 6 (p + n - 1)
  let d := if 3 ≤ p then bandOffset (q - 1) (p - 1) 6 (n + 1) else -1
  let f := if 4 ≤ p then bandOffset (q - 1) 2 (p + 3) (n + 1) else -1
  have ht : 6 ≤ t ∧ p + n - 1 ≤ t := by dsimp [t]; omega
  have hf : f ≤ t := by
    dsimp [f, t]
    by_cases h : 4 ≤ p
    · rw [ite_eq_left h, ridge_floor q p n hq h hn]
      split <;> omega
    · rw [ite_eq_right h]
      omega
  have H := two_candidate_mex t d f _ hf (ridge_recurrence q p n hq hp hn)
  have HD (m : Int) (he : m = d) (hm : 0 ≤ m) :
      3 ≤ p ∧ bandOffset (q - 1) (p - 1) 6 (n + 1) = m := by
    dsimp [d] at he
    split at he <;> omega
  have HF (m : Int) (he : m = f) (hm : 0 ≤ m) :
      4 ≤ p ∧ bandOffset (q - 1) 2 (p + 3) (n + 1) = m := by
    dsimp [f] at he
    split at he <;> omega
  constructor
  · intro hh
    rcases (ridge_hits_iff q p n _ hq hp hn).mp hh with A | A | A | A
    · omega
    · omega
    · apply H.2.1
      dsimp [d]
      rw [ite_eq_left A.1, A.2]
    · apply H.2.2.1
      dsimp [f]
      rw [ite_eq_left A.1, A.2]
  · intro m hm hlt
    apply (ridge_hits_iff q p n m hq hp hn).mpr
    by_cases h : m < t
    · by_cases h5 : m ≤ 5
      · exact Or.inl ⟨hm, h5⟩
      have hbase : m ≤ p + n - 2 := by dsimp [t] at h; omega
      by_cases hmid : n + 3 ≤ m
      · exact Or.inr (Or.inl ⟨hmid, hbase⟩)
      have hn4 : n = 4 := by omega
      have hd := (ridge_end q p n hq (by omega) hn (Or.inr hn4)).2
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · rcases H.2.2.2 m (by omega) hlt with he | he
      · exact Or.inr (Or.inr (Or.inl (HD m he hm)))
      · exact Or.inr (Or.inr (Or.inr (HF m he hm)))

/-- One mex certificate for a ridge source, shared by exclusion and coverage. -/
theorem ridge_mex (k q a b : Int) (hq : 4 ≤ q) (ha : 2 ≤ a) (hg : b - a = 6)
    (hn : 1 ≤ k + 2 - b ∧ k + 2 - b ≤ 4) :
    ¬ HitsChordOffset k q a b (orderedChordOffset k q a b) ∧
      (∀ m, 0 ≤ m → m < orderedChordOffset k q a b → HitsChordOffset k q a b m) := by
  have H := ridge_mex_band q a (k + 2 - b) hq ha hn
  rw [orderedChordOffset_eq_bandOffset, hg]
  simpa only [show a + (k + 2 - b) + 4 = k by omega,
    show a + 6 = b by omega] using H

end CastleNim.Strip.Chord
