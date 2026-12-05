import CastleNim.Formula

namespace CastleNim.Strip

def HitsOffset (k h : Int) (first second : Int → Int) (m : Int) : Prop :=
  (∃ j : Int, 2 ≤ j ∧ j ≤ h ∧ first j = m) ∨
  (∃ j : Int, h ≤ j ∧ j ≤ k ∧ second j = m)

-- Mex of strip offsets, not full game values.
def OffsetMex (k h n : Int) (first second : Int → Int) : Prop :=
  (∀ j : Int, 2 ≤ j → j ≤ h → first j ≠ n) ∧
  (∀ j : Int, h ≤ j → j ≤ k → second j ≠ n) ∧
  (∀ m : Int, 0 ≤ m → m < n → HitsOffset k h first second m)

-- Mex only depends on the successor memberships at or below the source value.
theorem OffsetMex.transport {k h n : Int} {first second first' second' : Int → Int}
    (ha : ∀ j, 2 ≤ j → j ≤ h → ∀ m, m ≤ n → (first' j = m ↔ first j = m))
    (hb : ∀ j, h ≤ j → j ≤ k → ∀ m, m ≤ n → (second' j = m ↔ second j = m))
    (hm : OffsetMex k h n first second) : OffsetMex k h n first' second' := by
  refine ⟨?_, ?_, ?_⟩
  · intro j h0 h1 he
    exact hm.1 j h0 h1 ((ha j h0 h1 n (by omega)).mp he)
  · intro j h0 h1 he
    exact hm.2.1 j h0 h1 ((hb j h0 h1 n (by omega)).mp he)
  · intro m h0 h1
    rcases hm.2.2 m h0 h1 with ⟨j, hj0, hj1, hv⟩ | ⟨j, hj0, hj1, hv⟩
    · exact Or.inl ⟨j, hj0, hj1, (ha j hj0 hj1 m (by omega)).mpr hv⟩
    · exact Or.inr ⟨j, hj0, hj1, (hb j hj0 hj1 m (by omega)).mpr hv⟩


def firstSuccessorOffset (k q r j : Int) : Int :=
  stripOffset k (q - 1) r (r + 1 - j)

def secondSuccessorOffset (k q s j : Int) : Int :=
  if j ≤ k - s then stripOffset k (q - 1) (s + j - 1) s
  else stripOffset k q s (s + j - 1 - k)

def StripMexAt (k q r s : Int) : Prop :=
  OffsetMex k (r - s + 1) (stripOffset k q r s)
    (firstSuccessorOffset k q r) (secondSuccessorOffset k q s)

def StripHits (k q r s m : Int) : Prop :=
  HitsOffset k (r - s + 1) (firstSuccessorOffset k q r) (secondSuccessorOffset k q s) m

theorem stripHits_of_first_move (k q r s m t : Int) (hst : s ≤ t) (htr : t < r)
    (hv : stripOffset k (q - 1) r t = m) : StripHits k q r s m := by
  left
  refine ⟨r + 1 - t, by omega, by omega, ?_⟩
  unfold firstSuccessorOffset
  rw [show r + 1 - (r + 1 - t) = t by omega, hv]

theorem stripHits_of_high_coord (k q r s m t : Int) (hrk : r < k)
    (ht : 0 ≤ t) (hts : t < s) (hv : stripOffset k q s t = m) : StripHits k q r s m := by
  right
  refine ⟨k - s + 1 + t, by omega, by omega, ?_⟩
  unfold secondSuccessorOffset
  rw [ite_eq_right (by omega : ¬ k - s + 1 + t ≤ k - s),
    show s + (k - s + 1 + t) - 1 - k = t by omega, hv]

theorem stripHits_of_low_coord (k q r s m u : Int) (hs : 0 ≤ s)
    (hru : r ≤ u) (huk : u < k) (hv : stripOffset k (q - 1) u s = m) : StripHits k q r s m := by
  right
  refine ⟨u - s + 1, by omega, by omega, ?_⟩
  unfold secondSuccessorOffset
  rw [ite_eq_left (by omega : u - s + 1 ≤ k - s), show s + (u - s + 1) - 1 = u by omega, hv]


-- Both transient and stationary transitions use the same successor geometry.
def ChordMexAt (f g : Int → Int → Int) (k t h : Int) : Prop :=
  OffsetMex k h (f t (t - h))
    (fun j => g (t - h - 1) (t - h - 1 + j)) (fun j => g (t - 1) (t - 1 - j))

theorem stripMexAt_of_chord_successors (k q r s : Int)
    (f g : Int → Int → Int)
    (gcomm : ∀ x y, g x y = g y x)
    (gperiod : ∀ x y, g x (y + (k + 2)) = g x y)
    (hq : 3 ≤ q) (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hc : stripOffset k q r s = f (q - s - 3) (q - r - 4))
    (hcmp : ∀ Q R S : Int, 2 ≤ Q → 0 ≤ S → S < R → R < k →
      ((Q = q - 1 ∧ r = R ∧ s ≤ S) ∨ (Q = q - 1 ∧ s = S ∧ r ≤ R) ∨ (Q = q ∧ s = R)) →
      (stripOffset k Q R S = g (Q - S - 3) (Q - R - 4) ∨
       (stripOffset k q r s < stripOffset k Q R S ∧
        stripOffset k q r s < g (Q - S - 3) (Q - R - 4))))
    (hm : ChordMexAt f g k (q - s - 3) (r - s + 1)) : StripMexAt k q r s := by
  have ha : ∀ j, 2 ≤ j → j ≤ r - s + 1 → ∀ m, m ≤ stripOffset k q r s →
      (firstSuccessorOffset k q r j = m ↔ g (q - r - 5) (q - r - 5 + j) = m) := by
    intro j hj0 hj1 m hm'
    unfold firstSuccessorOffset
    have h := hcmp (q - 1) r (r + 1 - j) (by omega) (by omega) (by omega) hrk
      (Or.inl ⟨rfl, rfl, by omega⟩)
    rw [show q - 1 - (r + 1 - j) - 3 = q - r - 5 + j by omega,
      show q - 1 - r - 4 = q - r - 5 by omega,
      gcomm (q - r - 5 + j) (q - r - 5)] at h
    rcases h with he | he <;> omega
  have hb : ∀ j, r - s + 1 ≤ j → j ≤ k → ∀ m, m ≤ stripOffset k q r s →
      (secondSuccessorOffset k q s j = m ↔ g (q - s - 4) (q - s - 4 - j) = m) := by
    intro j hj0 hj1 m hm'
    unfold secondSuccessorOffset
    by_cases hb : j ≤ k - s
    · rw [ite_eq_left hb]
      have h := hcmp (q - 1) (s + j - 1) s (by omega) hs (by omega) (by omega)
        (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
      rw [show q - 1 - s - 3 = q - s - 4 by omega,
        show q - 1 - (s + j - 1) - 4 = q - s - 4 - j by omega] at h
      rcases h with he | he <;> omega
    · rw [ite_eq_right hb]
      have h := hcmp q s (s + j - 1 - k) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (Or.inr ⟨rfl, rfl⟩))
      rw [show q - (s + j - 1 - k) - 3 = (q - s - 4 - j) + (k + 2) by omega,
        gcomm ((q - s - 4 - j) + (k + 2)) (q - s - 4),
        gperiod] at h
      rcases h with he | he <;> omega
  unfold ChordMexAt at hm
  rw [show q - s - 3 - (r - s + 1) = q - r - 4 by omega, ← hc,
    show q - s - 3 - 1 = q - s - 4 by omega, show q - r - 4 - 1 = q - r - 5 by omega] at hm
  exact OffsetMex.transport ha hb hm

end CastleNim.Strip
