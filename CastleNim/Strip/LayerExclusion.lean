import CastleNim.Strip.Chord

namespace CastleNim.Strip.Chord.Direct
open CastleNim.Strip.Chord
open CastleNim.Strip.Stationary

private theorem ridge_bounds (q p n : Int)
    (hq : 4 ≤ q) (hp : 2 ≤ p) (hn : 1 ≤ n) (hn4 : n ≤ 4) :
    6 ≤ bandOffset q p 6 n ∧ p + n ≤ bandOffset q p 6 n ∧
      (5 ≤ q ∧ 4 ≤ p → 7 ≤ bandOffset q p 6 n) := by
  unfold Chord.bandOffset layerBandOffset Stationary.bandOffset transientRidgeOffset
  simp (disch := omega) only [true_and, ite_eq_left, ite_eq_right]
  repeat' first | omega | split

private theorem ridge_ne_prev (q p n : Int)
    (hq : 5 ≤ q) (hp : 3 ≤ p) (hn : 1 ≤ n) (hn3 : n ≤ 3) :
    bandOffset (q - 1) (p - 1) 6 (n + 1) ≠ bandOffset q p 6 n := by
  unfold Chord.bandOffset layerBandOffset Stationary.bandOffset transientRidgeOffset
  simp (disch := omega) only [true_and, ite_eq_left, ite_eq_right]
  repeat' first | omega | split

-- All ordinary cases are affine, and ridge bounds replace its internal formula.
def ValueCases (q p h n m : Int) : Prop :=
  (p = 0 ∧ m = 0) ∨
  (1 ≤ p ∧ 5 < n ∧ m = n - 5) ∨
  (1 ≤ p ∧ n ≤ 5 ∧ (h ≤ 5 ∨ p = 1 ∧ 3 ≤ q) ∧ m = n) ∨
  (1 ≤ p ∧ n ≤ 5 ∧ 6 ≤ h ∧ m = h + n - 5 ∧ ((q ≤ 3 ∧ q - 1 ≤ p) ∨ (2 ≤ p ∧ (h ≠ 6 ∨ 5 ≤ n) ∧
    (p ≠ 2 ∨ 5 ≤ n)))) ∨
  (4 ≤ q ∧ p = 2 ∧ 7 ≤ h ∧ n ≤ 4 ∧ m = max (h + n - 5) 6) ∨
  (4 ≤ q ∧ 2 ≤ p ∧ h = 6 ∧ n ≤ 4 ∧ 6 ≤ m ∧ p + n ≤ m ∧ (5 ≤ q ∧ 4 ≤ p → 7 ≤ m) ∧
    m = bandOffset q p 6 n)

private theorem valueCases_bandOffset (q p h n : Int)
    (hq : 2 ≤ q) (hp : 0 ≤ p) (hh : 2 ≤ h) (hn : 1 ≤ n) :
    ValueCases q p h n (bandOffset q p h n) := by
  by_cases hr : 4 ≤ q ∧ 2 ≤ p ∧ h = 6 ∧ n ≤ 4
  · rcases hr with ⟨hq', hp', rfl, hn'⟩
    have H := ridge_bounds q p n hq' hp' hn hn'
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq', hp', rfl, hn', H.1, H.2.1,
      H.2.2, rfl⟩))))
  · unfold ValueCases bandOffset layerBandOffset
    by_cases hb : q ≤ 3 ∧ q - 1 ≤ p
    · rw [ite_eq_left hb]
      unfold stripBaseOffset
      by_cases hf : 5 < n
      · rw [ite_eq_right (by omega : ¬n ≤ 5)]
        exact Or.inr (Or.inl ⟨by omega, hf, rfl⟩)
      · rw [ite_eq_left (by omega : n ≤ 5)]
        by_cases hs : h ≤ 5
        · rw [show max h 5 = 5 by omega]
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inl hs, by omega⟩))
        · rw [show max h 5 = h by omega]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega,
            Or.inl hb⟩)))
    · rw [ite_eq_right hb, ite_eq_right (by omega : ¬(4 ≤ q ∧ q - 1 ≤ p ∧ h = 6 ∧ q + n ≤ 7))]
      unfold Stationary.bandOffset
      by_cases hz : p = 0
      · rw [ite_eq_left hz]
        exact Or.inl ⟨hz, rfl⟩
      · rw [ite_eq_right hz]
        by_cases hf : 5 < n
        · rw [ite_eq_left hf]
          exact Or.inr (Or.inl ⟨by omega, hf, rfl⟩)
        · rw [ite_eq_right hf]
          by_cases hs : p = 1 ∨ h ≤ 5
          · rw [ite_eq_left hs]
            exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, rfl⟩))
          · rw [ite_eq_right hs, ite_eq_right (by omega : ¬(h = 6 ∧ n ≤ 4))]
            by_cases hc : p = 2 ∧ n ≤ 4
            · rw [ite_eq_left hc]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hc.1, by omega, hc.2,
                by omega⟩))))
            · rw [ite_eq_right hc]
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega,
                Or.inr ⟨by omega, by omega, by omega⟩⟩)))

private theorem valueCases_nonneg {q p h n m : Int}
    (H : ValueCases q p h n m) (hn : 1 ≤ n) : 0 ≤ m ∧ (m = 0 ↔ p = 0) := by
  unfold ValueCases at H
  rcases H with H | H | H | H | H | H <;> omega

-- For a positive label m, put l = k - 3 - m. Ordinary level sets lie
-- on b = l, or on the near-margin corner a = l or b = l + 5.
private theorem ordinary_level {k q a b m : Int}
    (H : ValueCases q a (b - a) (k + 2 - b) m) (hm : 0 < m)
    (hord : m ≤ 5 ∨ m ≤ k - 5) :
    b = k - 3 - m ∨
      (m ≤ 5 ∧ b = k + 2 - m ∧ (k - 3 - m ≤ a ∨ a = 1 ∧ 3 ≤ q)) ∨
      (a = k - 3 - m ∧ k + 3 - m ≤ b ∧
        (4 ≤ q ∧ m ≤ 5 → 3 ≤ a ∧ k + 4 - m ≤ b)) := by
  unfold ValueCases at H
  rcases H with H | H | H | H | H | H <;> omega

-- The remaining high levels consist solely of the floor and ridge corrections.
private theorem exceptional_level {k q a b m : Int}
    (H : ValueCases q a (b - a) (k + 2 - b) m)
    (hq : 3 ≤ q) (hh : 2 ≤ b - a) (hm : 6 ≤ m) (hmk : k - 5 < m) :
    (4 ≤ q ∧ a = 2 ∧ 7 ≤ b - a ∧ k + 2 - b ≤ 4 ∧ m = 6) ∨
      (4 ≤ q ∧ 2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4 ∧ a + (k + 2 - b) ≤ m ∧
        (5 ≤ q ∧ 4 ≤ a → 7 ≤ m) ∧ m = bandOffset q a 6 (k + 2 - b)) := by
  unfold ValueCases at H
  rcases H with H | H | H | H | H | H
  · omega
  · omega
  · omega
  · omega
  · left; omega
  · rcases H with ⟨hq', ha, hh', hn, _, hbound, hseven, he⟩
    exact Or.inr ⟨hq', ha, hh', hn, hbound, hseven, he⟩

/-- Equal ordinary labels are separated by their level-set geometry; only a
    diagonal ridge-to-ridge transition needs the internal ridge formula. -/
theorem noHit (k q : Int) (hq : 3 ≤ q) : NoHit k q := by
  intro a b x y hv hm he
  unfold IsValidChord at hv
  unfold IsChordMove at hm
  have hx : 0 ≤ x := by omega
  have hg : 2 ≤ y - x := by omega
  have hn : 1 ≤ k + 2 - y := by omega
  rw [orderedChordOffset_eq_bandOffset, orderedChordOffset_eq_bandOffset] at he
  have A := valueCases_bandOffset q a (b - a) (k + 2 - b) (by omega) (by omega) (by omega)
    (by omega)
  have B := valueCases_bandOffset (q - 1) x (y - x) (k + 2 - y) (by omega) hx hg hn
  rw [he] at B
  generalize hmval : bandOffset q a (b - a) (k + 2 - b) = m at A B
  clear hmval he
  have ha := valueCases_nonneg A (by omega)
  have hx' := valueCases_nonneg B hn
  by_cases hz : m = 0
  · have ha0 := ha.2.mp hz
    have hx0 := hx'.2.mp hz
    omega
  have hmpos : 0 < m := by omega
  have ha1 : 1 ≤ a := by
    have hne : a ≠ 0 := fun h => hz (ha.2.mpr h)
    omega
  have hx1 : 1 ≤ x := by
    have hne : x ≠ 0 := fun h => hz (hx'.2.mpr h)
    omega
  by_cases hord : m ≤ 5 ∨ m ≤ k - 5
  · have L := ordinary_level A hmpos hord
    have R := ordinary_level B hmpos hord
    clear A B
    rcases L with L | L | L <;> rcases R with R | R | R <;> omega
  have L := exceptional_level A hq (by omega) (by omega) (by omega)
  have hq4 : 4 ≤ q := by rcases L with L | L <;> omega
  have R := exceptional_level B (by omega) hg (by omega) (by omega)
  clear A B
  rcases L with L | L <;> rcases R with R | R <;> try omega
  all_goals
    have hdiag : x = a - 1 ∧ y = b - 1 := by omega
    have Hne := ridge_ne_prev q a (k + 2 - b) (by omega) (by omega) (by omega) (by omega)
    rcases L with ⟨_, _, _, _, _, _, ha⟩
    rcases R with ⟨_, _, _, _, _, _, hb⟩
    rw [hdiag.1, show k + 2 - y = k + 2 - b + 1 by omega] at hb
    exact Hne (hb.symm.trans ha)

end CastleNim.Strip.Chord.Direct
