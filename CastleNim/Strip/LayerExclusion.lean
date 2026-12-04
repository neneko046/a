import CastleNim.Strip.RidgeInvariant

namespace CastleNim.Strip.Chord.Direct
open CastleNim.Strip.Chord
open CastleNim.Strip.Stationary

/-- The ordinary label is a clipped affine function. -/
def baseline (q p h n : Int) : Int :=
  if p=0 then 0 else if 5<n then n-5 else
    n + (if p=1 ∧ 3≤q then 0 else max 0 (h-5))

def exceptional (q p h n : Int) : Prop :=
  4≤q ∧ 2≤p ∧ 6≤h ∧ n≤4 ∧ (h=6 ∨ p=2 ∧ h+n<11)

/-- Exceptional labels need bounds, not their exact values. -/
def ExceptionalValue (q p h n m : Int) : Prop :=
  exceptional q p h n ∧ 6≤m ∧ p+n≤m ∧ h+n-5≤m ∧
  (5≤q ∧ 4≤p → 7≤m) ∧ (h≠6 → m=6)

def ValueCases (q p h n m : Int) : Prop :=
  (¬ exceptional q p h n ∧ m=baseline q p h n) ∨ ExceptionalValue q p h n m

private theorem baseline_eq (q p h n : Int) (hq : 2≤q) (hp : 0≤p)
    (hh : 2≤h) (hn : 1≤n) (he : ¬ exceptional q p h n) :
    bandOffset q p h n = baseline q p h n := by
  unfold exceptional at he
  unfold bandOffset bandOffsetWithStep baseline stripBaseOffset Stationary.bandOffset
  repeat' first | omega | split

private theorem valueCases_bandOffset (q p h n : Int) (hq : 2≤q) (hp : 0≤p) (hh : 2≤h) (hn : 1≤n) :
    ValueCases q p h n (bandOffset q p h n) := by
  by_cases he : exceptional q p h n
  · right
    refine ⟨he,?_⟩
    unfold exceptional at he
    by_cases hr : h=6
    · subst h
      rw [ridge_invariant q p n (by omega) (by omega) (by omega)]
      unfold invariantRidge
      repeat' first | omega | split
    · unfold bandOffset bandOffsetWithStep Stationary.bandOffset
      simp (disch := omega) only [ite_eq_right, ite_eq_left]
      omega
  · exact Or.inl ⟨he,baseline_eq q p h n hq hp hh hn he⟩

/-- The arithmetic envelope can overlap only on a valid ridge diagonal. -/
private theorem overlap (k q a b x y m : Int) (_hq : 3≤q)
    (hv : IsValidChord k a b) (hm : IsChordMove k a b x y)
    (A : ValueCases q a (b-a) (k+2-b) m)
    (B : ValueCases (q-1) x (y-x) (k+2-y) m) :
    x=a-1 ∧ y=b-1 ∧ b-a=6 ∧ y-x=6 ∧ 5≤q ∧ 3≤a ∧ 1≤k+2-b ∧ k+2-b≤3 := by
  unfold IsValidChord at hv
  unfold IsChordMove at hm
  unfold ValueCases at A B
  rcases hm with H|H|H|H <;> rcases A with ⟨hA,A⟩|A <;> rcases B with ⟨hB,B⟩|B <;>
    (try unfold exceptional at hA) <;> (try unfold exceptional at hB) <;>
    (try unfold ExceptionalValue exceptional at A) <;> (try unfold ExceptionalValue exceptional at B) <;>
    (try unfold baseline at A) <;> (try unfold baseline at B) <;>
    repeat' first | split at A | split at B | omega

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
