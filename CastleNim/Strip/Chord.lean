import CastleNim.Formula
import CastleNim.Strip.Offset
import CastleNim.Arithmetic

namespace CastleNim.Strip.Chord

def IsValidChord (k a b : Int) : Prop := 0 ≤ a ∧ a + 2 ≤ b ∧ b < k + 2 ∧ b - a ≤ k

def IsChordMove (k a b x y : Int) : Prop :=
  (1 ≤ a ∧ x = a - 1 ∧ a + 1 ≤ y ∧ y ≤ b - 1) ∨
  (a = 0 ∧ 1 ≤ x ∧ x ≤ b - 1 ∧ y = k + 1) ∨
  (0 ≤ x ∧ x < a ∧ y = b - 1) ∨
  (x = b - 1 ∧ b + 1 ≤ y ∧ y < k + 2)

end CastleNim.Strip.Chord

namespace CastleNim.Strip.Stationary

def offset (k x y : Int) : Int :=
  onRepresentatives k (fun a b => bandOffset a (b - a) (k + 2 - b)) x y

theorem onRepresentatives_comm (k : Int) (f : Int → Int → Int) (x y : Int) :
    onRepresentatives k f x y = onRepresentatives k f y x := by
  simp only [onRepresentatives, Int.min_comm, Int.max_comm]

theorem onRepresentatives_add_period_right (k : Int) (f : Int → Int → Int) (x y : Int) :
    onRepresentatives k f x (y + (k + 2)) = onRepresentatives k f x y := by
  unfold onRepresentatives
  rw [← Int.emod_eq_add_self_emod]

theorem onRepresentatives_add_offsets_emod (k : Int) (f : Int → Int → Int) (t a b : Int) :
    onRepresentatives k f (t + a) (t + b) =
      onRepresentatives k f (t % (k + 2) + a) (t % (k + 2) + b) := by
  unfold onRepresentatives
  simp only [Int.emod_add_emod]

theorem offset_comm (k x y : Int) : offset k x y = offset k y x :=
  onRepresentatives_comm k _ x y

theorem offset_add_period_right (k x y : Int) : offset k x (y + (k + 2)) = offset k x y :=
  onRepresentatives_add_period_right k _ x y

theorem offset_add_offsets_emod (k t a b : Int) :
    offset k (t + a) (t + b) = offset k (t % (k + 2) + a) (t % (k + 2) + b) :=
  onRepresentatives_add_offsets_emod k _ t a b

-- Source and successor labels can differ; only their common circular normalization matters.
theorem chordMexAt_emod_iff (f g : Int → Int → Int) (k t h : Int)
    (hf : ∀ t a b : Int, f (t + a) (t + b) = f (t % (k + 2) + a) (t % (k + 2) + b))
    (hg : ∀ t a b : Int, g (t + a) (t + b) = g (t % (k + 2) + a) (t % (k + 2) + b)) :
    ChordMexAt f g k t h ↔ ChordMexAt f g k (t % (k + 2)) h := by
  have hc : f t (t - h) = f (t % (k + 2)) (t % (k + 2) - h) := by
    simpa only [Int.add_zero, Int.sub_eq_add_neg] using hf t 0 (-h)
  have ha (j : Int) : g (t - h - 1) (t - h - 1 + j) =
      g (t % (k + 2) - h - 1) (t % (k + 2) - h - 1 + j) := by
    calc
      _ = g (t + (-h - 1)) (t + (-h - 1 + j)) := by congr 1 <;> omega
      _ = g (t % (k + 2) + (-h - 1)) (t % (k + 2) + (-h - 1 + j)) := hg t (-h - 1) (-h - 1 + j)
      _ = _ := by congr 1 <;> omega
  have hb (j : Int) : g (t - 1) (t - 1 - j) = g (t % (k + 2) - 1) (t % (k + 2) - 1 - j) := by
    calc
      _ = g (t + (-1)) (t + (-1 - j)) := by congr 1 <;> omega
      _ = g (t % (k + 2) + (-1)) (t % (k + 2) + (-1 - j)) := hg t (-1) (-1 - j)
      _ = _ := by congr 1 <;> omega
  simp only [ChordMexAt, OffsetMex, HitsOffset, hc, ha, hb]

end CastleNim.Strip.Stationary

namespace CastleNim.Strip.Chord

theorem orderedChordOffset_eq_bandOffset (k q a b : Int) :
    orderedChordOffset k q a b = bandOffset q a (b - a) (k + 2 - b) := by
  unfold orderedChordOffset bandOffset
  rw [show a + (b - a) + (k + 2 - b) - 2 = k by omega]

theorem orderedChordOffset_eq_stationary (k q a b : Int) (hq : 7 ≤ q) (hb : b < k + 2) :
    orderedChordOffset k q a b = Stationary.bandOffset a (b - a) (k + 2 - b) := by
  unfold orderedChordOffset layerBandOffset
  simp (disch := omega) only [ite_eq_right]

def HitsChordOffset (k q a b m : Int) : Prop := ∃ x y, IsChordMove k a b x y ∧
  orderedChordOffset k (q - 1) x y = m

def NoHit (k q : Int) : Prop := ∀ a b x y, IsValidChord k a b → IsChordMove k a b x y →
  orderedChordOffset k (q - 1) x y ≠ orderedChordOffset k q a b


-- Uniform evaluation lemmas, independent of the transition number.
theorem orderedChordOffset_zero_left (k q b : Int) (hq : 2 ≤ q) : orderedChordOffset k q 0 b = 0 :=
    by
  unfold orderedChordOffset layerBandOffset; (try dsimp only); unfold
    CastleNim.Strip.Stationary.bandOffset
  simp (disch := omega) only [ite_eq_right, ite_true]

theorem orderedChordOffset_eq_margin_sub_five (k q a b : Int) (ha : 1 ≤ a) (hn : 5 < k + 2 - b) :
    orderedChordOffset k q a b = k + 2 - b - 5 := by
  unfold orderedChordOffset layerBandOffset; (try dsimp only); unfold CastleNim.stripBaseOffset
    CastleNim.Strip.Stationary.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem orderedChordOffset_eq_margin_of_gap_le_five (k q a b : Int) (ha : 1 ≤ a) (hg : b - a ≤ 5)
    (hn : k + 2 - b ≤ 5) : orderedChordOffset k q a b = k + 2 - b := by
  unfold orderedChordOffset layerBandOffset; (try dsimp only); unfold CastleNim.stripBaseOffset
    CastleNim.Strip.Stationary.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem orderedChordOffset_one_left (k q b : Int) (hn : k + 2 - b ≤ 5) (hq : 3 ≤ q) :
    orderedChordOffset k q 1 b = k + 2 - b := by
  unfold orderedChordOffset layerBandOffset; (try dsimp only); unfold CastleNim.stripBaseOffset
    CastleNim.Strip.Stationary.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, true_or]
  repeat' first | omega | split

theorem orderedChordOffset_eq_of_seven_le_gap (k q a b : Int) (ha : 2 ≤ a) (hg : 7 ≤ b - a)
    (hn : k + 2 - b ≤ 5) (h : 3 ≤ a ∨ 6 ≤ k - 3 - a) :
    orderedChordOffset k q a b = k - 3 - a := by
  unfold orderedChordOffset layerBandOffset; (try dsimp only); unfold CastleNim.stripBaseOffset
    CastleNim.Strip.Stationary.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem orderedChordOffset_eq_of_not_exceptional (k q a b : Int) (ha : 2 ≤ a) (hg : 6 ≤ b - a)
    (hn : 1 ≤ k + 2 - b ∧ k + 2 - b ≤ 5) (hq : 3 ≤ q)
    (hr : ¬(4 ≤ q ∧ k + 2 - b ≤ 4 ∧ (b - a = 6 ∨ a = 2))) :
    orderedChordOffset k q a b = k - 3 - a := by
  -- q=3 is necessarily in the initial branch (a≥2).
  unfold orderedChordOffset layerBandOffset; (try dsimp only); unfold CastleNim.stripBaseOffset
    CastleNim.Strip.Stationary.bandOffset CastleNim.transientRidgeOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem orderedChordOffset_eq_max_of_left_eq_two (k q a b : Int) (ha : a = 2) (hg : 7 ≤ b - a)
    (hn : k + 2 - b ≤ 4) (hq : 4 ≤ q) : orderedChordOffset k q a b = max (k - 5) 6 := by
  unfold orderedChordOffset layerBandOffset; (try dsimp only); unfold CastleNim.stripBaseOffset
    CastleNim.Strip.Stationary.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem orderedChordOffset_eq_six_of_margin_eq_five (k q a b : Int) (ha : 2 ≤ a) (hg : b - a = 6)
    (hn : k + 2 - b = 5) : orderedChordOffset k q a b = 6 := by
  unfold orderedChordOffset layerBandOffset; (try dsimp only); unfold CastleNim.stripBaseOffset
    CastleNim.Strip.Stationary.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem orderedChordOffset_eq_six_of_step_le_eleven (k q b : Int) (hk : k ≤ 11) (hg : 6 ≤ b - 2)
    (hn : 2 ≤ k + 2 - b ∧ k + 2 - b ≤ 4) (hq : 4 ≤ q) : orderedChordOffset k q 2 b = 6 := by
  unfold orderedChordOffset layerBandOffset; (try dsimp only); unfold CastleNim.stripBaseOffset
    CastleNim.Strip.Stationary.bandOffset CastleNim.transientRidgeOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right, true_and]
  repeat' first | omega | split

open CastleNim
open CastleNim.Strip.Stationary

def chordOffset (k q x y : Int) : Int := onRepresentatives k (orderedChordOffset k q) x y

theorem chordOffset_eq_orderedChordOffset (k q x y : Int) (hx : 0 ≤ x) (hxy : x ≤ y) (hy
    : y < k + 2) :
    chordOffset k q x y = orderedChordOffset k q x y := by
  unfold chordOffset onRepresentatives
  rw [Int.emod_eq_of_lt hx (by omega), Int.emod_eq_of_lt (by omega : 0 ≤ y) hy,
    show min x y = x by omega, show max x y = y by omega]

-- A changing label is necessarily on a long chord with small right margin.
theorem bounds_of_orderedChordOffset_ne (k q a b : Int) (hq : 3 ≤ q)
    (hv : IsValidChord k a b) (hc : orderedChordOffset k q a b ≠ orderedChordOffset k (q - 1) a b) :
    q - 2 ≤ a ∧ 6 ≤ b - a ∧ k + 2 - b ≤ 5 := by
  unfold IsValidChord at hv
  have ha : q - 2 ≤ a := by
    by_cases h : q - 2 ≤ a
    · exact h
    · exfalso
      apply hc
      unfold orderedChordOffset layerBandOffset; try dsimp only
      simp (disch := omega) only [ite_eq_right]
  have hpos : 1 ≤ a := by omega
  have hn : k + 2 - b ≤ 5 := by
    by_cases h : k + 2 - b ≤ 5
    · exact h
    · exfalso
      exact hc ((orderedChordOffset_eq_margin_sub_five k q a b hpos
        (by omega)).trans (orderedChordOffset_eq_margin_sub_five k (q - 1) a b hpos
        (by omega)).symm)
  have hg : 6 ≤ b - a := by
    by_cases h : 6 ≤ b - a
    · exact h
    · exfalso
      exact hc ((orderedChordOffset_eq_margin_of_gap_le_five k q a b hpos
        (by omega) hn).trans (orderedChordOffset_eq_margin_of_gap_le_five k (q - 1) a b hpos
        (by omega) hn).symm)
  exact ⟨ha, hg, hn⟩

theorem sub_le_orderedChordOffset_of_six_le_gap (k q a b : Int)
    (hv : IsValidChord k a b) (ha : 2 ≤ a) (hg : 6 ≤ b - a) (hn : k + 2 - b ≤ 5) :
    k - 3 - a ≤ orderedChordOffset k q a b := by
  unfold IsValidChord at hv
  unfold orderedChordOffset layerBandOffset
  try dsimp only
  unfold CastleNim.stripBaseOffset CastleNim.Strip.Stationary.bandOffset
    CastleNim.transientRidgeOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

-- Only changed labels above the source's mex can occur on a same-layer ray.
theorem chordOffset_eq_or_lt_of_same_layer_move (k q r s z : Int) (hk : 5 ≤ k) (hq : 3 ≤ q ∧ q ≤ 7)
    (hz : 0 ≤ z) (hzs : z < s) (hsr : s < r) (hr : r < k) :
    let old := chordOffset k (q - 1) (q - z - 3) (q - s - 4)
    let new := chordOffset k q (q - z - 3) (q - s - 4)
    let src := chordOffset k q (q - s - 3) (q - r - 4)
    new = old ∨ (src < new ∧ src < old) := by
  try dsimp only
  let L := k + 2
  let X := q - s - 4
  let Y := q - z - 3
  let a := min (X % L) (Y % L)
  let b := max (X % L) (Y % L)
  have hX : X % L = if X < 0 then X + L else X :=
    emod_centered L X (by dsimp [X, L]; omega) (by dsimp [X, L]; omega)
  have hY : Y % L = if Y < 0 then Y + L else Y :=
    emod_centered L Y (by dsimp [Y, L]; omega) (by dsimp [Y, L]; omega)
  have hv : IsValidChord k a b := by
    unfold IsValidChord
    dsimp [a, b]
    rw [hX, hY]
    split <;> split <;> dsimp [X, Y, L] at * <;> omega
  have he (Q : Int) : chordOffset k Q (q - z - 3) (q - s - 4) = orderedChordOffset k Q a b := by
    unfold chordOffset onRepresentatives
    dsimp [a, b, X, Y, L]
    rw [Int.min_comm, Int.max_comm]
  rw [he q, he (q - 1)]
  by_cases hc : orderedChordOffset k q a b = orderedChordOffset k (q - 1) a b
  · exact Or.inl hc
  · right
    have hgeom := bounds_of_orderedChordOffset_ne k q a b hq.1 hv hc
    have ha : q - 2 ≤ a := hgeom.1
    have hnegX : X < 0 := by
      by_cases hh : X < 0
      · exact hh
      · rw [ite_eq_right hh] at hX
        dsimp [a] at ha
        rw [hX] at ha
        dsimp [X] at *; omega
    have hnegY : Y < 0 := by
      by_cases hh : Y < 0
      · exact hh
      · rw [ite_eq_right hh] at hY
        dsimp [a] at ha
        rw [hY] at ha
        dsimp [Y] at *; omega
    rw [ite_eq_left hnegX] at hX
    rw [ite_eq_left hnegY] at hY
    have haeq : a = X + L := by
      dsimp [a]; rw [hX, hY]; omega
    have hbeq : b = Y + L := by
      dsimp [b]; rw [hX, hY]; omega
    have ha2 : 2 ≤ a := by rw [haeq]; dsimp [X, L]; omega
    have hsrc : chordOffset k q (q - s - 3) (q - r - 4) = orderedChordOffset k q (q - r - 4 + L)
      (a + 1) := by
      unfold chordOffset onRepresentatives
      have hnegS : q - s - 3 < 0 := by dsimp [Y] at hnegY; omega
      rw [emod_negative L (q - s - 3) (by dsimp [L]; omega) hnegS,
        emod_negative L (q - r - 4) (by dsimp [L]; omega) (by omega)]
      rw [haeq]
      congr 1 <;> dsimp [X, L] <;> omega
    rw [hsrc, orderedChordOffset_eq_margin_sub_five k q (q - r - 4 + L) (a + 1)
      (by dsimp [L]; omega) (by unfold IsValidChord at hv; omega)]
    have hnew := sub_le_orderedChordOffset_of_six_le_gap k q a b hv ha2 hgeom.2.1 hgeom.2.2
    have hold := sub_le_orderedChordOffset_of_six_le_gap k (q - 1) a b hv ha2 hgeom.2.1 hgeom.2.2
    omega

end CastleNim.Strip.Chord
