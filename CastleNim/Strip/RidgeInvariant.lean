import CastleNim.Strip.Chord

namespace CastleNim.Strip.Chord

/-- Invariant coordinates S = p+n, T = q+n. -/
def invariantRidge (S T n : Int) : Int :=
  if S ≤ 6 then
    min T (S+2) + 2 - n - (if S=6 ∧ n=1 ∧ 8≤T then 2 else 0)
  else S + (n + (if T≤7 then T else 0)) % 2

theorem ridge_invariant (q p n : Int) (hq : 4≤q) (hp : 2≤p)
    (hn : 1≤n ∧ n≤4) : bandOffset q p 6 n = invariantRidge (p+n) (q+n) n := by
  unfold bandOffset bandOffsetWithStep invariantRidge Stationary.bandOffset earlyRidgeOffset
  simp (disch := omega) only [ite_eq_right, true_and]
  by_cases hS : p+n≤6
  · rw [ite_eq_left hS]
    repeat' first | omega | split
  · rw [ite_eq_right hS]
    repeat' first | omega | split

/-- Consecutive points on a valid ridge diagonal differ by exactly one. -/
theorem invariantRidge_adjacent (S T n : Int) (hS : n+3≤S)
    (hT : n+5≤T) (hn : 1≤n ∧ n≤3) :
    invariantRidge S T (n+1) = invariantRidge S T n - 1 ∨
    invariantRidge S T (n+1) = invariantRidge S T n + 1 := by
  unfold invariantRidge
  by_cases h : S≤6 <;> simp only [h,ite_true,ite_false]
  · repeat' first | omega | split
  · generalize (if T≤7 then T else 0) = c
    omega

theorem ridge_diagonal_ne (q p n : Int) (hq : 5≤q) (hp : 3≤p)
    (hn : 1≤n ∧ n≤3) : bandOffset (q-1) (p-1) 6 (n+1) ≠ bandOffset q p 6 n := by
  rw [ridge_invariant q p n (by omega) (by omega) (by omega),
    ridge_invariant (q-1) (p-1) (n+1) (by omega) (by omega) (by omega),
    show p-1+(n+1)=p+n by omega,show q-1+(n+1)=q+n by omega]
  have H := invariantRidge_adjacent (p+n) (q+n) n (by omega) (by omega) hn
  omega

/-- Large ridges have height at most S+1; small ridges at most eight. -/
theorem invariantRidge_le (S T n : Int) (hn : 1≤n) :
    invariantRidge S T n ≤ max 8 (S+1) := by
  unfold invariantRidge
  repeat' first | omega | split

/-- Above the first residual value, there is at most one required value;
    the adjacent ridge must supply it. -/
theorem ridge_diagonal_residual (q p n m : Int) (hq : 5≤q) (hp : 4≤p)
    (hn : 1≤n ∧ n≤3) (hm : max 6 (p+n-1)<m)
    (hlt : m<bandOffset q p 6 n) : bandOffset (q-1) (p-1) 6 (n+1)=m := by
  rw [ridge_invariant q p n (by omega) (by omega) (by omega)] at hlt
  rw [ridge_invariant (q-1) (p-1) (n+1) (by omega) (by omega) (by omega),
    show p-1+(n+1)=p+n by omega,show q-1+(n+1)=q+n by omega]
  have H := invariantRidge_adjacent (p+n) (q+n) n (by omega) (by omega) hn
  have U := invariantRidge_le (p+n) (q+n) n hn.1
  have V := invariantRidge_le (p+n) (q+n) (n+1) (by omega)
  rcases H with H|H <;> omega

end CastleNim.Strip.Chord
