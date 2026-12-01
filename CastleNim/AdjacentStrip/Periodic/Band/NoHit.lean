import CastleNim.AdjacentStrip.Periodic.Value

namespace CastleNim.AdjacentStrip.Periodic.Band

theorem ne_a_wrap (h n j : Int) (hj : 2 ≤ j) : bandOffset (j-1) (h+n-j) 1 ≠ bandOffset 0 h n := by
  change bandOffset (j-1) (h+n-j) 1 ≠ 0
  unfold bandOffset
  repeat' first | omega | split

theorem ne_a (p h n j : Int) (hp : 1 ≤ p) (hh : 2 ≤ h) (hn : 1 ≤ n)
    (hj : 2 ≤ j) (hjh : j ≤ h) : bandOffset (p-1) j (n+h+1-j) ≠ bandOffset p h n := by
  unfold bandOffset
  simp (disch := omega) only [ite_eq_right]
  repeat' first | omega | split

theorem ne_b_left (p h n y : Int) (hp : 0 ≤ p) (hn : 1 ≤ n)
    (hy : 0 ≤ y) (hyU : y < p) : bandOffset y (p+h-1-y) (n+1) ≠ bandOffset p h n := by
  unfold bandOffset
  simp (disch := omega) only [ite_eq_right]
  repeat' first | omega | split

theorem ne_b_wrap (p h n e : Int) (hp : 0 ≤ p) (hh : 2 ≤ h) (hn : 1 ≤ n)
    (he : 1 ≤ e) (heU : e < n) : bandOffset (p+h-1) (n+1-e) e ≠ bandOffset p h n := by
  unfold bandOffset
  simp (disch := omega) only [ite_eq_right]
  repeat' first | omega | split

end CastleNim.AdjacentStrip.Periodic.Band
