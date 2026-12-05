import CastleNim.Strip.Chord

namespace CastleNim.Strip.Chord.Direct
open CastleNim.Strip.Chord
open CastleNim.Strip.Stationary

def ridgeBandOffset (q p n : Int) : Int :=
  if q - 1 ≤ p ∧ q + n ≤ 7 then transientRidgeOffset (p + n + 4) q p
  else p + n + n % 2 + (if p ≤ 4 ∧ n ≤ 2 then 2 else 0)

private theorem ridgeBandOffset_bounds (q p n : Int) (hq : 4 ≤ q) (hp : 2 ≤ p) (hn : 1 ≤ n) (hn4
    : n ≤ 4) :
    6 ≤ ridgeBandOffset q p n ∧ p + n ≤ ridgeBandOffset q p n ∧ (5 ≤ q ∧
      4 ≤ p → 7 ≤ ridgeBandOffset q p n) := by
  unfold ridgeBandOffset transientRidgeOffset
  try simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

private theorem ridgeBandOffset_ne_prev (q p n : Int) (hq : 5 ≤ q) (hp : 3 ≤ p) (hn : 1 ≤ n) (hn3
    : n ≤ 3) :
    ridgeBandOffset (q - 1) (p - 1) (n + 1) ≠ ridgeBandOffset q p n := by
  unfold ridgeBandOffset transientRidgeOffset
  try simp (disch := omega) only [ite_eq_left]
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
    m = ridgeBandOffset q p n)

private theorem valueCases_bandOffset (q p h n : Int) (hq : 2 ≤ q) (hp : 0 ≤ p) (hh : 2 ≤ h) (hn
    : 1 ≤ n) :
    ValueCases q p h n (bandOffset q p h n) := by
  by_cases hr : 4 ≤ q ∧ 2 ≤ p ∧ h = 6 ∧ n ≤ 4
  · have H := ridgeBandOffset_bounds q p n hr.1 hr.2.1 hn hr.2.2.2
    have E : bandOffset q p h n = ridgeBandOffset q p n := by
      rw [hr.2.2.1]
      unfold bandOffset layerBandOffset ridgeBandOffset Stationary.bandOffset
      rw [ite_eq_right (by omega : ¬(q ≤ 3 ∧ q - 1 ≤ p))]
      by_cases H : q - 1 ≤ p ∧ q + n ≤ 7
      · rw [ite_eq_left (by omega : 4 ≤ q ∧ q - 1 ≤ p ∧ (6 : Int) = 6 ∧ q + n ≤ 7), ite_eq_left H]
        congr 1 <;> omega
      · rw [ite_eq_right (by omega : ¬(4 ≤ q ∧ q - 1 ≤ p ∧ (6 : Int) = 6 ∧ q + n ≤ 7)),
          ite_eq_right H]
        simp (disch := omega) only [ite_eq_left, ite_eq_right, true_and]
    rw [E]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, H.1, H.2.1,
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

/-- Separate labels in ordered coordinates, using the same coarse value partition for every move. -/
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
  unfold ValueCases at A B
  rcases hm with H | H | H | H <;> rcases A with A | A | A | A | A | A <;>
    rcases B with B | B | B | B | B | B <;> try omega
  all_goals
    have hdiag : x = a - 1 ∧ y = b - 1 := by omega
    have Hne := ridgeBandOffset_ne_prev q a (k + 2 - b) (by omega) (by omega) (by omega) (by omega)
    rcases A with ⟨_, _, _, _, _, _, _, ha⟩
    rcases B with ⟨_, _, _, _, _, _, _, hb⟩
    rw [hdiag.1, show k + 2 - y = k + 2 - b + 1 by omega] at hb
    exact Hne (hb.symm.trans ha)

end CastleNim.Strip.Chord.Direct
