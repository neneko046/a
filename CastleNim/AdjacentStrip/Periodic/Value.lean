import CastleNim.Formula.Strip

namespace CastleNim.AdjacentStrip.Periodic

-- p: left endpoint, h: gap, n: right margin.
def bandOffset (p h n : Int) : Int :=
  if p = 0 then 0
  else if 5 < n then n-5
  else if p = 1 ∨ h ≤ 5 then n
  else if h = 6 ∧ n ≤ 4 then
    p+n+n%2+(if p≤4 ∧ n≤2 then 2 else 0)
  else if p = 2 ∧ n ≤ 4 then max (n+h-5) 6
  else n+h-5

def onRepresentatives (k : Int) (f : Int → Int → Int) (x y : Int) : Int :=
  f (min (x % (k+2)) (y % (k+2))) (max (x % (k+2)) (y % (k+2)))

def bandModelOffset (k x y : Int) : Int :=
  onRepresentatives k (fun a b => bandOffset a (b-a) (k+2-b)) x y

def representativeOffset (k a b : Int) : Int :=
  stripOffsetFromNormalized k a (b-a) False (bandOffset a (b-a) (k+2-b))

def offset (k x y : Int) : Int :=
  onRepresentatives k (representativeOffset k) x y

theorem representativeOffset_eq_bandOffset (k a b : Int) (hk : 5 ≤ k) :
    representativeOffset k a b = bandOffset a (b-a) (k+2-b) := by
  unfold representativeOffset stripOffsetFromNormalized
  simp only [ite_eq_right (show ¬ k ≤ 3 by omega), ite_false,
    ite_eq_right (show ¬ (k = 4 ∧ b-a = 2 ∧ a ≤ 2) by omega)]
  by_cases ha : a = 0 <;> simp [bandOffset, ha]

theorem offset_eq_bandModelOffset (k x y : Int) (hk : 5 ≤ k) : offset k x y = bandModelOffset k x y :=
  representativeOffset_eq_bandOffset k _ _ hk

theorem bandModelOffset_ordered (k x y : Int)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < k+2) :
    bandModelOffset k x y = bandOffset x (y-x) (k+2-y) := by
  unfold bandModelOffset onRepresentatives
  rw [Int.emod_eq_of_lt hx (by omega), Int.emod_eq_of_lt (by omega : 0 ≤ y) hy]
  rw [show min x y = x by omega, show max x y = y by omega]

theorem positiveStripOffset_eq_bandOffset (p h n : Int)
    (hp : 0 < p) (hh : 2 ≤ h) (hn : 0 < n) :
    positiveStripOffset p h n (n > 5) (ridgeOffset p n) = bandOffset p h n := by
  unfold positiveStripOffset ridgeOffset bandOffset stripBaseOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

end CastleNim.AdjacentStrip.Periodic
