import CastleNim.Strip.Ridge

namespace CastleNim.Strip.Chord

-- Six geometric regions of the label formula. The ridge is the only
-- non-affine point value; the floor is constant along a fixed-width ray.
private def BandLabel (q p g n m : Int) : Prop :=
  (p = 0 ∧ m = 0) ∨
  (1 ≤ p ∧ 6 ≤ n ∧ m = n - 5) ∨
  (1 ≤ p ∧ n ≤ 5 ∧ (g ≤ 5 ∨ p = 1 ∧ 3 ≤ q) ∧ m = n) ∨
  (1 ≤ p ∧ (2 ≤ p ∨ q = 2) ∧ 6 ≤ g ∧ n ≤ 5 ∧
    (q ≤ 3 ∨ n = 5 ∨ 3 ≤ p ∧ 7 ≤ g) ∧ m = g + n - 5) ∨
  (4 ≤ q ∧ 2 ≤ p ∧ g = 6 ∧ n ≤ 4 ∧ bandOffset q p 6 n = m) ∨
  (4 ≤ q ∧ p = 2 ∧ 7 ≤ g ∧ n ≤ 4 ∧ m = max 6 (g + n - 5))

private theorem band_label_iff (q p g n m : Int) (hq : 2 ≤ q) (hp : 0 ≤ p)
    (hg : 2 ≤ g) (hn : 1 ≤ n) : bandOffset q p g n = m ↔ BandLabel q p g n m := by
  unfold BandLabel
  by_cases hr : 4 ≤ q ∧ 2 ≤ p ∧ g = 6 ∧ n ≤ 4
  · obtain ⟨hq4, hp2, rfl, hn4⟩ := hr
    constructor
    · intro h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq4, hp2, rfl, hn4, h⟩))))
    · rintro (H | H | H | H | H | H) <;> omega
  · have ht : ¬(4 ≤ q ∧ q - 1 ≤ p ∧ g = 6 ∧ q + n ≤ 7) := by omega
    constructor
    · intro he
      unfold bandOffset layerBandOffset at he
      rw [ite_eq_right ht] at he
      unfold stripBaseOffset Stationary.bandOffset at he
      repeat' split at he
      all_goals omega
    · rintro (H | H | H | H | H | H)
      all_goals
        unfold bandOffset layerBandOffset
        rw [ite_eq_right ht]
        unfold stripBaseOffset Stationary.bandOffset
        repeat' first | omega | split

/-- Image of the gap interval [lo,hi] at a fixed left endpoint p.
    The gap plus right margin is s. Empty intervals contribute no labels. -/
def VerticalLabels (q p s lo hi m : Int) : Prop :=
  (p = 0 ∧ lo ≤ hi ∧ m = 0) ∨
  (1 ≤ p ∧ 1 ≤ m ∧ lo ≤ s - m - 5 ∧ s - m - 5 ≤ hi) ∨
  (1 ≤ p ∧ 1 ≤ m ∧ m ≤ 5 ∧ lo ≤ s - m ∧ s - m ≤ hi ∧
    (s - m ≤ 5 ∨ p = 1 ∧ 3 ≤ q)) ∨
  (1 ≤ p ∧ (2 ≤ p ∨ q = 2) ∧ m = s - 5 ∧
    ((q ≤ 3 ∧ max lo (max 6 (s - 5)) ≤ hi) ∨
      (6 ≤ s - 5 ∧ lo ≤ s - 5 ∧ s - 5 ≤ hi) ∨
      (3 ≤ p ∧ max lo (max 7 (s - 4)) ≤ hi))) ∨
  (4 ≤ q ∧ 2 ≤ p ∧ lo ≤ 6 ∧ 6 ≤ hi ∧ s - 6 ≤ 4 ∧
    bandOffset q p 6 (s - 6) = m) ∨
  (4 ≤ q ∧ p = 2 ∧ max lo (max 7 (s - 4)) ≤ hi ∧ m = max 6 (s - 5))

theorem vertical_labels_iff (q p s lo hi m : Int) (hq : 2 ≤ q)
    (hp : 0 ≤ p) (hl : 2 ≤ lo) (hu : hi ≤ s - 1) :
    (∃ g, lo ≤ g ∧ g ≤ hi ∧ bandOffset q p g (s - g) = m) ↔
      VerticalLabels q p s lo hi m := by
  unfold VerticalLabels
  constructor
  · rintro ⟨g, hgl, hgu, he⟩
    have H := (band_label_iff q p g (s - g) m hq hp (by omega) (by omega)).mp he
    unfold BandLabel at H
    rcases H with H | H | H | H | H | H
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · obtain ⟨hq4, hp2, rfl, hn4, he⟩ := H
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hq4, hp2, hgl, hgu, hn4, he⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · have witness (g : Int) (hgl : lo ≤ g) (hgu : g ≤ hi)
        (H : BandLabel q p g (s - g) m) :
        ∃ g, lo ≤ g ∧ g ≤ hi ∧ bandOffset q p g (s - g) = m :=
      ⟨g, hgl, hgu, (band_label_iff q p g (s - g) m hq hp (by omega) (by omega)).mpr H⟩
    rintro (H | H | H | H | H | H)
    · exact witness lo le_rfl (by omega) (Or.inl (by omega))
    · exact witness (s - m - 5) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
    · exact witness (s - m) (by omega) (by omega) (Or.inr (Or.inr (Or.inl (by omega))))
    · obtain ⟨hp1, hpa, hm, A | A | A⟩ := H
      · refine witness (max lo (max 6 (s - 5))) (by omega) (by omega) ?_
        exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · refine witness (s - 5) (by omega) (by omega) ?_
        exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · refine witness (max lo (max 7 (s - 4))) (by omega) (by omega) ?_
        exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact witness 6 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨H.1, H.2.1, rfl, H.2.2.2.2.1, H.2.2.2.2.2⟩)))))
    · refine witness (max lo (max 7 (s - 4))) (by omega) (by omega) ?_
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

/-- Image of the left-endpoint interval [lo,hi] at fixed right margin n.
    The right endpoint is s. -/
def HorizontalLabels (q n s lo hi m : Int) : Prop :=
  (lo = 0 ∧ lo ≤ hi ∧ m = 0) ∨
  (6 ≤ n ∧ max lo 1 ≤ hi ∧ m = n - 5) ∨
  (n ≤ 5 ∧ m = n ∧
    ((lo ≤ 1 ∧ 1 ≤ hi ∧ 3 ≤ q) ∨ max lo (max 1 (s - 5)) ≤ hi)) ∨
  (let p := s + n - 5 - m
   lo ≤ p ∧ p ≤ hi ∧ 1 ≤ p ∧ (2 ≤ p ∨ q = 2) ∧ 6 ≤ s - p ∧ n ≤ 5 ∧
     (q ≤ 3 ∨ n = 5 ∨ 3 ≤ p ∧ 7 ≤ s - p)) ∨
  (4 ≤ q ∧ lo ≤ s - 6 ∧ s - 6 ≤ hi ∧ 2 ≤ s - 6 ∧ n ≤ 4 ∧
    bandOffset q (s - 6) 6 n = m) ∨
  (4 ≤ q ∧ lo ≤ 2 ∧ 2 ≤ hi ∧ 9 ≤ s ∧ n ≤ 4 ∧ m = max 6 (s + n - 7))

theorem horizontal_labels_iff (q n s lo hi m : Int) (hq : 2 ≤ q)
    (hn : 1 ≤ n) (hl : 0 ≤ lo) (hu : hi ≤ s - 2) :
    (∃ p, lo ≤ p ∧ p ≤ hi ∧ bandOffset q p (s - p) n = m) ↔
      HorizontalLabels q n s lo hi m := by
  unfold HorizontalLabels
  constructor
  · rintro ⟨p, hpl, hpu, he⟩
    have H := (band_label_iff q p (s - p) n m hq (by omega) (by omega) hn).mp he
    unfold BandLabel at H
    rcases H with H | H | H | H | H | H
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only; omega))))
    · obtain ⟨hq4, hp2, hg, hn4, he⟩ := H
      have e : p = s - 6 := by omega
      subst p
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hq4, hpl, hpu, hp2, hn4, he⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · have witness (p : Int) (hpl : lo ≤ p) (hpu : p ≤ hi)
        (H : BandLabel q p (s - p) n m) :
        ∃ p, lo ≤ p ∧ p ≤ hi ∧ bandOffset q p (s - p) n = m :=
      ⟨p, hpl, hpu, (band_label_iff q p (s - p) n m hq (by omega) (by omega) hn).mpr H⟩
    rintro (H | H | H | H | H | H)
    · exact witness 0 (by omega) (by omega) (Or.inl (by omega))
    · refine witness (max lo 1) (by omega) (by omega) ?_
      exact Or.inr (Or.inl (by omega))
    · obtain ⟨hn5, hm, A | A⟩ := H
      · exact witness 1 (by omega) (by omega) (Or.inr (Or.inr (Or.inl (by omega))))
      · refine witness (max lo (max 1 (s - 5))) (by omega) (by omega) ?_
        exact Or.inr (Or.inr (Or.inl (by omega)))
    · dsimp only at H
      refine witness (s + n - 5 - m) (by omega) (by omega) ?_
      exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · refine witness (s - 6) (by omega) (by omega) ?_
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨H.1, H.2.2.2.1, by omega, H.2.2.2.2.1, H.2.2.2.2.2⟩))))
    · exact witness 2 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (by omega))))))

private theorem vertical_ordered_iff (k q p lo hi m : Int) (hq : 2 ≤ q)
    (hp : 0 ≤ p) (hl : p + 2 ≤ lo) (hu : hi < k + 2) :
    (∃ y, lo ≤ y ∧ y ≤ hi ∧ orderedChordOffset k q p y = m) ↔
      VerticalLabels q p (k + 2 - p) (lo - p) (hi - p) m := by
  rw [← vertical_labels_iff _ _ _ _ _ _ hq hp (by omega) (by omega)]
  constructor
  · rintro ⟨y, hy, hy', he⟩
    refine ⟨y - p, by omega, by omega, ?_⟩
    simpa only [orderedChordOffset_eq_bandOffset,
      show k + 2 - p - (y - p) = k + 2 - y by omega] using he
  · rintro ⟨g, hg, hg', he⟩
    refine ⟨p + g, by omega, by omega, ?_⟩
    simpa only [orderedChordOffset_eq_bandOffset, show p + g - p = g by omega,
      show k + 2 - (p + g) = k + 2 - p - g by omega] using he

private theorem horizontal_ordered_iff (k q y lo hi m : Int) (hq : 2 ≤ q)
    (hy : y < k + 2) (hl : 0 ≤ lo) (hu : hi ≤ y - 2) :
    (∃ x, lo ≤ x ∧ x ≤ hi ∧ orderedChordOffset k q x y = m) ↔
      HorizontalLabels q (k + 2 - y) y lo hi m := by
  simpa only [orderedChordOffset_eq_bandOffset] using
    (horizontal_labels_iff q (k + 2 - y) y lo hi m hq (by omega) hl hu)

/-- The union of the three ray images gives all successor labels of every
    ordered chord, including the wrapped ray when the left endpoint is zero. -/
theorem hits_iff_ray_labels (k q a b m : Int) (hq : 3 ≤ q) (hv : IsValidChord k a b) :
    HitsChordOffset k q a b m ↔
      (if a = 0 then HorizontalLabels (q - 1) 1 (k + 1) 1 (b - 1) m
       else VerticalLabels (q - 1) (a - 1) (k + 3 - a) 2 (b - a) m) ∨
      HorizontalLabels (q - 1) (k + 3 - b) (b - 1) 0 (a - 1) m ∨
      VerticalLabels (q - 1) (b - 1) (k + 3 - b) 2 (k + 2 - b) m := by
  unfold IsValidChord at hv
  have HB := horizontal_ordered_iff k (q - 1) (b - 1) 0 (a - 1) m
    (by omega) (by omega) (by omega) (by omega)
  have HC := vertical_ordered_iff k (q - 1) (b - 1) (b + 1) (k + 1) m
    (by omega) (by omega) (by omega) (by omega)
  simp only [show k + 2 - (b - 1) = k + 3 - b by omega] at HB HC
  simp only [show b + 1 - (b - 1) = 2 by omega,
    show k + 1 - (b - 1) = k + 2 - b by omega] at HC
  by_cases ha : a = 0
  · have HA := horizontal_ordered_iff k (q - 1) (k + 1) 1 (b - 1) m
      (by omega) (by omega) (by omega) (by omega)
    simp only [show k + 2 - (k + 1) = 1 by omega] at HA
    rw [ite_eq_left ha, ← HA, ← HB, ← HC]
    constructor
    · rintro ⟨x, y, hm, he⟩
      unfold IsChordMove at hm
      rcases hm with H | H | H | H
      · omega
      · exact Or.inl ⟨x, by omega, by omega, by simpa only [H.2.2.2] using he⟩
      · omega
      · exact Or.inr (Or.inr ⟨y, by omega, by omega, by simpa only [H.1] using he⟩)
    · rintro (⟨x, hx, hx', he⟩ | ⟨x, hx, hx', he⟩ | ⟨y, hy, hy', he⟩)
      · exact ⟨x, k + 1, by unfold IsChordMove; omega, he⟩
      · omega
      · exact ⟨b - 1, y, by unfold IsChordMove; omega, he⟩
  · have HA := vertical_ordered_iff k (q - 1) (a - 1) (a + 1) (b - 1) m
      (by omega) (by omega) (by omega) (by omega)
    simp only [show k + 2 - (a - 1) = k + 3 - a by omega,
      show a + 1 - (a - 1) = 2 by omega, show b - 1 - (a - 1) = b - a by omega] at HA
    rw [ite_eq_right ha, ← HA, ← HB, ← HC]
    constructor
    · rintro ⟨x, y, hm, he⟩
      unfold IsChordMove at hm
      rcases hm with H | H | H | H
      · exact Or.inl ⟨y, by omega, by omega, by simpa only [H.2.1] using he⟩
      · omega
      · exact Or.inr (Or.inl ⟨x, by omega, by omega, by simpa only [H.2.2] using he⟩)
      · exact Or.inr (Or.inr ⟨y, by omega, by omega, by simpa only [H.1] using he⟩)
    · rintro (⟨y, hy, hy', he⟩ | ⟨x, hx, hx', he⟩ | ⟨y, hy, hy', he⟩)
      · exact ⟨a - 1, y, by unfold IsChordMove; omega, he⟩
      · exact ⟨x, b - 1, by unfold IsChordMove; omega, he⟩
      · exact ⟨b - 1, y, by unfold IsChordMove; omega, he⟩

private theorem ridge_lower (q p n : Int) (hq : 4 ≤ q)
    (hp : 2 ≤ p) (hn : 1 ≤ n ∧ n ≤ 4) :
    6 ≤ bandOffset q p 6 n ∧ p + n ≤ bandOffset q p 6 n := by
  unfold bandOffset layerBandOffset Stationary.bandOffset transientRidgeOffset
  simp (disch := omega) only [true_and, ite_eq_left, ite_eq_right]
  repeat' first | omega | split

-- A non-ridge source cannot collide with any of the six label regions.
-- A ridge successor is above the ordinary long label; a floor collision
-- at left endpoint two is prevented by the move geometry.
private theorem nonridge_no_hit (k q a b : Int) (hq : 3 ≤ q) (hv : IsValidChord k a b)
    (hr : ¬(4 ≤ q ∧ 2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4)) :
    ¬ HitsChordOffset k q a b (orderedChordOffset k q a b) := by
  rintro ⟨x, y, hm, he⟩
  unfold IsValidChord at hv
  unfold IsChordMove at hm
  rw [orderedChordOffset_eq_bandOffset, orderedChordOffset_eq_bandOffset] at he
  generalize hs : bandOffset q a (b - a) (k + 2 - b) = r at he
  have S := (band_label_iff q a (b - a) (k + 2 - b) r
    (by omega) (by omega) (by omega) (by omega)).mp hs
  have T := (band_label_iff (q - 1) x (y - x) (k + 2 - y) r
    (by omega) (by omega) (by omega) (by omega)).mp he
  unfold BandLabel at S T
  clear hs he
  rcases T with T | T | T | T | T | T
  · rcases S with S | S | S | S | S | S <;> omega
  · rcases S with S | S | S | S | S | S <;> omega
  · rcases S with S | S | S | S | S | S <;> omega
  · rcases S with S | S | S | S | S | S <;> omega
  · have H := ridge_lower (q - 1) x (k + 2 - y) (by omega) (by omega) (by omega)
    rw [T.2.2.2.2] at H
    rcases S with S | S | S | S | S | S <;> omega
  · rcases S with S | S | S | S | S | S <;> omega

-- Each positive label below an ordinary mex belongs to one clipped
-- interval, except that the floor may use the short-label interval too.
private theorem nonridge_coverage (k q a b m : Int) (hq : 3 ≤ q) (hv : IsValidChord k a b)
    (hr : ¬(4 ≤ q ∧ 2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4))
    (hm : 0 ≤ m) (hlt : m < orderedChordOffset k q a b) :
    HitsChordOffset k q a b m := by
  rw [hits_iff_ray_labels k q a b m hq hv]
  unfold IsValidChord at hv
  generalize hs : orderedChordOffset k q a b = r at hlt
  have S := (band_label_iff q a (b - a) (k + 2 - b) r
    (by omega) (by omega) (by omega) (by omega)).mp (by
      rw [← orderedChordOffset_eq_bandOffset, hs])
  unfold BandLabel at S
  have ha : 1 ≤ a := by rcases S with S | S | S | S | S | S <;> omega
  rw [ite_eq_right (by omega : a ≠ 0)]
  by_cases hz : m = 0
  · exact Or.inr (Or.inl (Or.inl (by omega)))
  rcases S with S | S | S | S | S | S
  · omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact Or.inl (Or.inr (Or.inl (by omega)))
  · omega
  · by_cases h : m < k - 5
    · exact Or.inl (Or.inr (Or.inl (by omega)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl (by omega))))

/-- Shared mex certificate for the non-ridge part of every layer. -/
theorem nonridge_mex (k q a b : Int) (hq : 3 ≤ q) (hv : IsValidChord k a b)
    (hr : ¬(4 ≤ q ∧ 2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4)) :
    ¬ HitsChordOffset k q a b (orderedChordOffset k q a b) ∧
      (∀ m, 0 ≤ m → m < orderedChordOffset k q a b → HitsChordOffset k q a b m) :=
  ⟨nonridge_no_hit k q a b hq hv hr,
    fun m hm hlt => nonridge_coverage k q a b m hq hv hr hm hlt⟩

/-- A single mex certificate for all ordered chords, on every layer q≥3. -/
theorem ordered_mex (k q a b : Int) (hq : 3 ≤ q) (hv : IsValidChord k a b) :
    ¬ HitsChordOffset k q a b (orderedChordOffset k q a b) ∧
      (∀ m, 0 ≤ m → m < orderedChordOffset k q a b → HitsChordOffset k q a b m) := by
  by_cases hr : 4 ≤ q ∧ 2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4
  · unfold IsValidChord at hv
    exact ridge_mex k q a b hr.1 hr.2.1 hr.2.2.1 (by omega)
  · exact nonridge_mex k q a b hq hv hr

end CastleNim.Strip.Chord
