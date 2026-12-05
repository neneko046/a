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

-- Classify labels by the geometry of their level sets, not by the formula's branches.
-- For an ordinary positive label m, the three lines are b = k-3-m,
-- b = k+2-m, and a = k-3-m. High exceptional labels lie on the floor or ridge.
private theorem level_cases (k q a b m : Int)
    (hq : 2 ≤ q) (ha : 0 ≤ a) (hh : 2 ≤ b - a) (hn : 1 ≤ k + 2 - b)
    (hm : bandOffset q a (b - a) (k + 2 - b) = m) :
    (0 ≤ m ∧ (m = 0 ↔ a = 0)) ∧
    (0 < m → (m ≤ 5 ∨ m ≤ k - 5) →
      b = k - 3 - m ∨
        (m ≤ 5 ∧ b = k + 2 - m ∧ (k - 3 - m ≤ a ∨ a = 1 ∧ 3 ≤ q)) ∨
        (a = k - 3 - m ∧ k + 3 - m ≤ b ∧
          (4 ≤ q ∧ m ≤ 5 → 3 ≤ a ∧ k + 4 - m ≤ b))) ∧
    (3 ≤ q → 6 ≤ m → k - 5 < m →
      (4 ≤ q ∧ a = 2 ∧ 7 ≤ b - a ∧ k + 2 - b ≤ 4 ∧ m = 6) ∨
        (4 ≤ q ∧ 2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4 ∧ a + (k + 2 - b) ≤ m ∧
          (5 ≤ q ∧ 4 ≤ a → 7 ≤ m) ∧ m = bandOffset q a 6 (k + 2 - b))) := by
  by_cases hr : 4 ≤ q ∧ 2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4
  · have H := ridge_bounds q a (k + 2 - b) hr.1 hr.2.1 hn hr.2.2.2
    rw [hr.2.2.1] at hm
    rw [hm] at H
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    intro _ _ _
    exact Or.inr ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, H.2.1, H.2.2, hm.symm⟩
  · unfold Chord.bandOffset layerBandOffset at hm
    by_cases hb : q ≤ 3 ∧ q - 1 ≤ a
    · rw [ite_eq_left hb] at hm
      unfold stripBaseOffset at hm
      by_cases hf : 5 < k + 2 - b
      · rw [ite_eq_right (by omega : ¬ k + 2 - b ≤ 5)] at hm
        exact ⟨⟨by omega, by omega⟩, fun _ _ => Or.inl (by omega), by omega⟩
      · rw [ite_eq_left (by omega : k + 2 - b ≤ 5)] at hm
        by_cases hs : b - a ≤ 5
        · rw [show max (b - a) 5 = 5 by omega] at hm
          exact ⟨⟨by omega, by omega⟩, fun _ _ => Or.inr (Or.inl (by omega)), by omega⟩
        · rw [show max (b - a) 5 = b - a by omega] at hm
          exact ⟨⟨by omega, by omega⟩, fun _ _ => Or.inr (Or.inr (by omega)), by omega⟩
    · have ht : ¬(4 ≤ q ∧ q - 1 ≤ a ∧ b - a = 6 ∧ q + (k + 2 - b) ≤ 7) := by omega
      rw [ite_eq_right hb, ite_eq_right ht] at hm
      unfold Stationary.bandOffset at hm
      by_cases hz : a = 0
      · rw [ite_eq_left hz] at hm
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      · rw [ite_eq_right hz] at hm
        by_cases hf : 5 < k + 2 - b
        · rw [ite_eq_left hf] at hm
          exact ⟨⟨by omega, by omega⟩, fun _ _ => Or.inl (by omega), by omega⟩
        · rw [ite_eq_right hf] at hm
          by_cases hs : a = 1 ∨ b - a ≤ 5
          · rw [ite_eq_left hs] at hm
            exact ⟨⟨by omega, by omega⟩, fun _ _ => Or.inr (Or.inl (by omega)), by omega⟩
          · rw [ite_eq_right hs, ite_eq_right (by omega : ¬(b - a = 6 ∧ k + 2 - b ≤ 4))] at hm
            by_cases hc : a = 2 ∧ k + 2 - b ≤ 4
            · rw [ite_eq_left hc] at hm
              refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
              · intro _ _
                right; right; omega
              · intro _ _ _
                left; omega
            · rw [ite_eq_right hc] at hm
              exact ⟨⟨by omega, by omega⟩, fun _ _ => Or.inr (Or.inr (by omega)), by omega⟩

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
  generalize hmval : bandOffset q a (b - a) (k + 2 - b) = m at he
  obtain ⟨ha, OA, EA⟩ :=
    level_cases k q a b m (by omega) (by omega) (by omega) (by omega) hmval
  obtain ⟨hx', OB, EB⟩ := level_cases k (q - 1) x y m (by omega) hx hg hn he
  clear hmval he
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
  · have L := OA hmpos hord
    have R := OB hmpos hord
    clear OA OB EA EB
    rcases L with L | L | L <;> rcases R with R | R | R <;> omega
  have L := EA hq (by omega) (by omega) (by omega)
  have hq4 : 4 ≤ q := by rcases L with L | L <;> omega
  have R := EB (by omega) (by omega) (by omega)
  clear OA OB EA EB
  rcases L with L | L <;> rcases R with R | R <;> try omega
  all_goals
    have hdiag : x = a - 1 ∧ y = b - 1 := by omega
    have Hne := ridge_ne_prev q a (k + 2 - b) (by omega) (by omega) (by omega) (by omega)
    rcases L with ⟨_, _, _, _, _, _, ha⟩
    rcases R with ⟨_, _, _, _, _, _, hb⟩
    rw [hdiag.1, show k + 2 - y = k + 2 - b + 1 by omega] at hb
    exact Hne (hb.symm.trans ha)

end CastleNim.Strip.Chord.Direct
