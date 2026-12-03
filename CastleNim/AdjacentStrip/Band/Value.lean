import CastleNim.AdjacentStrip.Periodic.Value
import CastleNim.AdjacentStrip.Band.Geometry

namespace CastleNim.AdjacentStrip.Band

-- p: left endpoint, h: gap, n: right margin; k = p+h+n-2.
def bandOffsetWithStep (k q p h n : Int) : Int :=
  if q≤3 ∧ q-1≤p then stripBaseOffset h n
  else if 4≤q ∧ q-1≤p ∧ h=6 ∧ q+n≤7 then earlyRidgeOffset k q p
  else Periodic.bandOffset p h n

def bandOffset (q p h n : Int) : Int := bandOffsetWithStep (p+h+n-2) q p h n

-- Ordered chord view of the single band value definition.
def orderedChordOffset (k q a b : Int) : Int := bandOffsetWithStep k q a (b-a) (k+2-b)

theorem orderedChordOffset_eq_bandOffset (k q a b : Int) :
    orderedChordOffset k q a b = bandOffset q a (b-a) (k+2-b) := by
  unfold orderedChordOffset bandOffset
  rw [show a+(b-a)+(k+2-b)-2=k by omega]

theorem orderedChordOffset_eq_periodicBandOffset (k q a b : Int) (hq : 7≤q) (hv : IsValidChord k a b) :
    orderedChordOffset k q a b = CastleNim.AdjacentStrip.Periodic.bandOffset a (b-a) (k+2-b) := by
  unfold IsValidChord at hv
  unfold orderedChordOffset bandOffsetWithStep
  simp (disch := omega) only [ite_eq_right]

def HitsChordOffset (k q a b m : Int) : Prop := ∃ x y, IsChordMove k a b x y ∧ orderedChordOffset k (q-1) x y = m

def Witness (k q : Int) : Prop := ∀ a b m, IsValidChord k a b → 0≤m → m<orderedChordOffset k q a b → HitsChordOffset k q a b m

def NoHit (k q : Int) : Prop := ∀ a b x y, IsValidChord k a b → IsChordMove k a b x y →
  orderedChordOffset k (q-1) x y ≠ orderedChordOffset k q a b

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

-- Uniform evaluation lemmas, independent of the transition number.
theorem orderedChordOffset_zero_left (k q b : Int) (hq : 2≤q) : orderedChordOffset k q 0 b = 0 := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.AdjacentStrip.Periodic.bandOffset
  simp (disch := omega) only [ite_eq_right,ite_eq_left,ite_true]

theorem orderedChordOffset_eq_margin_sub_five (k q a b : Int) (ha : 1≤a) (hn : 5<k+2-b) (hq : 2≤q) :
    orderedChordOffset k q a b = k+2-b-5 := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset
  simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_true,ite_false,true_or,true_and]
  repeat' first | omega | split

theorem orderedChordOffset_eq_margin_of_gap_le_five (k q a b : Int) (ha : 1≤a) (hg : b-a≤5)
    (hn : k+2-b≤5) (hq : 2≤q) : orderedChordOffset k q a b = k+2-b := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset
  simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_true,ite_false,true_or,true_and]
  repeat' first | omega | split

theorem orderedChordOffset_one_left (k q b : Int) (hn : k+2-b≤5) (hq : 3≤q) :
    orderedChordOffset k q 1 b = k+2-b := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset
  simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_true,ite_false,true_or,true_and]
  repeat' first | omega | split

theorem orderedChordOffset_eq_of_seven_le_gap (k q a b : Int) (ha : 2≤a) (hg : 7≤b-a)
    (hn : k+2-b≤5) (hq : 2≤q) (h : 3≤a ∨ 6≤k-3-a) :
    orderedChordOffset k q a b = k-3-a := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset
  simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_true,ite_false,true_or,true_and]
  repeat' first | omega | split

theorem orderedChordOffset_eq_of_not_exceptional (k q a b : Int) (ha : 2≤a) (hg : 6≤b-a)
    (hn : 1≤k+2-b ∧ k+2-b≤5) (hq : 3≤q)
    (hr : ¬(4≤q ∧ k+2-b≤4 ∧ (b-a=6 ∨ a=2))) :
    orderedChordOffset k q a b = k-3-a := by
  -- q=3 is necessarily in the initial branch (a≥2).
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset CastleNim.earlyRidgeOffset
  simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_true,ite_false,true_or,true_and]
  repeat' first | omega | split

theorem orderedChordOffset_eq_max_of_left_eq_two (k q a b : Int) (ha : a=2) (hg : 7≤b-a)
    (hn : k+2-b≤4) (hq : 4≤q) : orderedChordOffset k q a b = max (k-5) 6 := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset
  simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_true,ite_false,true_or,true_and]
  repeat' first | omega | split

theorem orderedChordOffset_eq_six_of_margin_eq_five (k q a b : Int) (ha : 2≤a) (hg : b-a=6)
    (hn : k+2-b=5) (hq : 2≤q) : orderedChordOffset k q a b = 6 := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset
  simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_true,ite_false,true_or,true_and]
  repeat' first | omega | split

theorem orderedChordOffset_eq_six_of_step_le_eleven (k q b : Int) (hk : k≤11) (hg : 6≤b-2)
    (hn : 2≤k+2-b ∧ k+2-b≤4) (hq : 4≤q) : orderedChordOffset k q 2 b = 6 := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset CastleNim.earlyRidgeOffset
  simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_true,ite_false,true_or,true_and]
  repeat' first | omega | split

end CastleNim.AdjacentStrip.Band
