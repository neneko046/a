import CastleNim.Strip.RidgeInvariant

namespace CastleNim.Strip.Chord.Direct
open CastleNim.Strip.Chord
open CastleNim.Strip.Stationary

/-- Exceptional labels need bounds, not their exact values. -/
def ExceptionalValue (q p h n m : Int) : Prop :=
  4≤q ∧ 2≤p ∧ 6≤h ∧ n≤4 ∧ (p=2 ∨ h=6) ∧
  6≤m ∧ p+n≤m ∧ h+n-5≤m ∧ (5≤q ∧ 4≤p → 7≤m) ∧
  (h≠6 → m≤max 6 (h+n-5))

def ValueCases (q p h n m : Int) : Prop :=
  (p=0 ∧ m=0) ∨
  (1≤p ∧ 5<n ∧ m=n-5) ∨
  (1≤p ∧ n≤5 ∧ (h≤5 ∨ p=1 ∧ 3≤q) ∧ m=n) ∨
  (1≤p ∧ n≤5 ∧ 6≤h ∧ m=h+n-5 ∧ ((q≤3 ∧ q-1≤p) ∨ (2≤p ∧ (h≠6 ∨ 5≤n) ∧ (p≠2 ∨ 5≤n)))) ∨
  ExceptionalValue q p h n m

private theorem valueCases_bandOffset (q p h n : Int) (hq : 2≤q) (hp : 0≤p) (hh : 2≤h) (hn : 1≤n) :
    ValueCases q p h n (bandOffset q p h n) := by
  by_cases hr : 4≤q ∧ 2≤p ∧ h=6 ∧ n≤4
  · have E : bandOffset q p h n = invariantRidge (p+n) (q+n) n := by
      rw [hr.2.2.1]
      exact ridge_invariant q p n hr.1 hr.2.1 ⟨hn,hr.2.2.2⟩
    rw [E]
    right; right; right; right
    unfold ExceptionalValue invariantRidge
    repeat' first | omega | split
  · unfold ValueCases ExceptionalValue bandOffset bandOffsetWithStep
    by_cases hb : q≤3 ∧ q-1≤p
    · rw [ite_eq_left hb]
      unfold stripBaseOffset
      by_cases hf : 5<n
      · rw [ite_eq_right (by omega : ¬n≤5)]
        exact Or.inr (Or.inl ⟨by omega,hf,rfl⟩)
      · rw [ite_eq_left (by omega : n≤5)]
        by_cases hs : h≤5
        · rw [show max h 5=5 by omega]
          exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,Or.inl hs,by omega⟩))
        · rw [show max h 5=h by omega]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,Or.inl hb⟩)))
    · rw [ite_eq_right hb,ite_eq_right (by omega : ¬(4≤q ∧ q-1≤p ∧ h=6 ∧ q+n≤7))]
      unfold Stationary.bandOffset
      by_cases hz : p=0
      · rw [ite_eq_left hz]
        exact Or.inl ⟨hz,rfl⟩
      · rw [ite_eq_right hz]
        by_cases hf : 5<n
        · rw [ite_eq_left hf]
          exact Or.inr (Or.inl ⟨by omega,hf,rfl⟩)
        · rw [ite_eq_right hf]
          by_cases hs : p=1 ∨ h≤5
          · rw [ite_eq_left hs]
            exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,rfl⟩))
          · rw [ite_eq_right hs,ite_eq_right (by omega : ¬(h=6 ∧ n≤4))]
            by_cases hc : p=2 ∧ n≤4
            · rw [ite_eq_left hc]
              right; right; right; right
              omega
            · rw [ite_eq_right hc]
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,Or.inr ⟨by omega,by omega,by omega⟩⟩)))

/-- The arithmetic envelope can overlap only on a valid ridge diagonal. -/
private theorem overlap (k q a b x y m : Int) (hq : 3≤q)
    (hv : IsValidChord k a b) (hm : IsChordMove k a b x y)
    (A : ValueCases q a (b-a) (k+2-b) m)
    (B : ValueCases (q-1) x (y-x) (k+2-y) m) :
    x=a-1 ∧ y=b-1 ∧ b-a=6 ∧ y-x=6 ∧ 5≤q ∧ 3≤a ∧ 1≤k+2-b ∧ k+2-b≤3 := by
  unfold IsValidChord at hv
  unfold IsChordMove at hm
  unfold ValueCases ExceptionalValue at A B
  rcases hm with H|H|H|H <;> rcases A with A|A|A|A|A <;>
    rcases B with B|B|B|B|B <;> omega

/-- Exclusion follows from geometric overlap and the unit-step ridge invariant. -/
theorem noHit (k q : Int) (hq : 3≤q) : NoHit k q := by
  intro a b x y hv hm he
  have hv' := hv
  have hm' := hm
  unfold IsValidChord at hv'
  unfold IsChordMove at hm'
  have A := valueCases_bandOffset q a (b-a) (k+2-b) (by omega) (by omega) (by omega) (by omega)
  have hx : 0≤x := by omega
  have hg : 2≤y-x := by omega
  have hn : 1≤k+2-y := by omega
  have B := valueCases_bandOffset (q-1) x (y-x) (k+2-y) (by omega) hx hg hn
  rw [orderedChordOffset_eq_bandOffset, orderedChordOffset_eq_bandOffset] at he
  rw [he] at B
  obtain ⟨hdx,hdy,hgap,hgap',hq5,ha,hn1,hn3⟩ := overlap k q a b x y _ hq hv hm A B
  have Hne := ridge_diagonal_ne q a (k+2-b) hq5 ha ⟨hn1,hn3⟩
  rw [hgap,hgap',hdx,hdy,show k+2-(b-1)=k+2-b+1 by omega] at he
  exact Hne he

end CastleNim.Strip.Chord.Direct
