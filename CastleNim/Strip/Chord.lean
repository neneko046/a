import Init
import CastleNim.Formula
import CastleNim.Strip.Offset
import CastleNim.Arithmetic

namespace CastleNim.AdjacentStrip.Band

def IsValidChord (k a b : Int) : Prop := 0≤a ∧ a+2≤b ∧ b<k+2 ∧ b-a≤k

def IsChordMove (k a b x y : Int) : Prop :=
  (1≤a ∧ x=a-1 ∧ a+1≤y ∧ y≤b-1) ∨
  (a=0 ∧ 1≤x ∧ x≤b-1 ∧ y=k+1) ∨
  (0≤x ∧ x<a ∧ y=b-1) ∨
  (x=b-1 ∧ b+1≤y ∧ y<k+2)

theorem IsChordMove.isValidChord (k a b x y : Int) (hv : IsValidChord k a b) (he : IsChordMove k a b x y) : IsValidChord k x y := by
  unfold IsValidChord at *; unfold IsChordMove at he; omega

end CastleNim.AdjacentStrip.Band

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

namespace CastleNim.AdjacentStrip.Periodic

def MexAt (f : Int → Int → Int) (k t h : Int) : Prop :=
  OffsetMex k h (f t (t-h))
    (fun j => f (t-h-1) (t-h-1+j)) (fun j => f (t-1) (t-1-j))

end CastleNim.AdjacentStrip.Periodic

namespace CastleNim.AdjacentStrip.Periodic

theorem onRepresentatives_comm (k : Int) (f : Int → Int → Int) (x y : Int) :
    onRepresentatives k f x y = onRepresentatives k f y x := by
  simp only [onRepresentatives, Int.min_comm, Int.max_comm]

theorem onRepresentatives_add_period_right (k : Int) (f : Int → Int → Int) (x y : Int) :
    onRepresentatives k f x (y+(k+2)) = onRepresentatives k f x y := by
  unfold onRepresentatives
  rw [← Int.emod_eq_add_self_emod]

theorem onRepresentatives_add_offsets_emod (k : Int) (f : Int → Int → Int) (t a b : Int) :
    onRepresentatives k f (t+a) (t+b) =
      onRepresentatives k f (t%(k+2)+a) (t%(k+2)+b) := by
  unfold onRepresentatives
  simp only [Int.emod_add_emod]

theorem offset_comm (k x y : Int) : offset k x y = offset k y x :=
  onRepresentatives_comm k _ x y

theorem offset_add_period_right (k x y : Int) : offset k x (y+(k+2)) = offset k x y :=
  onRepresentatives_add_period_right k _ x y

theorem offset_add_offsets_emod (k t a b : Int) :
    offset k (t+a) (t+b) = offset k (t%(k+2)+a) (t%(k+2)+b) :=
  onRepresentatives_add_offsets_emod k _ t a b

-- Source and successor labels can differ; only their common circular normalization matters.
theorem offsetMex_emod_iff (f g : Int → Int → Int) (k t h : Int)
    (hf : ∀ t a b : Int, f (t+a) (t+b) = f (t%(k+2)+a) (t%(k+2)+b))
    (hg : ∀ t a b : Int, g (t+a) (t+b) = g (t%(k+2)+a) (t%(k+2)+b)) :
    OffsetMex k h (f t (t-h)) (fun j => g (t-h-1) (t-h-1+j)) (fun j => g (t-1) (t-1-j)) ↔
    OffsetMex k h (f (t%(k+2)) (t%(k+2)-h))
      (fun j => g (t%(k+2)-h-1) (t%(k+2)-h-1+j)) (fun j => g (t%(k+2)-1) (t%(k+2)-1-j)) := by
  have hc : f t (t-h) = f (t%(k+2)) (t%(k+2)-h) := by
    simpa only [Int.add_zero, Int.sub_eq_add_neg] using hf t 0 (-h)
  have ha (j : Int) : g (t-h-1) (t-h-1+j) =
      g (t%(k+2)-h-1) (t%(k+2)-h-1+j) := by
    calc
      _ = g (t+(-h-1)) (t+(-h-1+j)) := by congr 1 <;> omega
      _ = g (t%(k+2)+(-h-1)) (t%(k+2)+(-h-1+j)) := hg t (-h-1) (-h-1+j)
      _ = _ := by congr 1 <;> omega
  have hb (j : Int) : g (t-1) (t-1-j) = g (t%(k+2)-1) (t%(k+2)-1-j) := by
    calc
      _ = g (t+(-1)) (t+(-1-j)) := by congr 1 <;> omega
      _ = g (t%(k+2)+(-1)) (t%(k+2)+(-1-j)) := hg t (-1) (-1-j)
      _ = _ := by congr 1 <;> omega
  simp only [OffsetMex, HitsOffset, hc, ha, hb]

theorem mexAt_emod_iff (f : Int → Int → Int) (k t h : Int)
    (hoff : ∀ t a b : Int, f (t+a) (t+b) = f (t%(k+2)+a) (t%(k+2)+b)) :
    MexAt f k (t%(k+2)) h ↔ MexAt f k t h :=
  (offsetMex_emod_iff f f k t h hoff hoff).symm

theorem normalizeStrip_eq_onRepresentatives (f : Int → Int → Int) (k raw h : Int)
    (hk : 0 < k) (hhlo : 2 ≤ h) (hhhi : h ≤ k) :
    normalizeStrip k raw h (fun p g _ => f p (p+g)) =
      Periodic.onRepresentatives k f raw (raw-h) := by
  let L := k+2
  let z := raw%L
  have hL : 0 < L := by dsimp [L]; omega
  have hz0 : 0 ≤ z := Int.emod_nonneg raw (by omega)
  have hzU : z < L := Int.emod_lt_of_pos raw hL
  have hmod : (raw-h)%L = (z-h)%L := by
    exact (Int.emod_sub_emod raw L h).symm
  change f (if z < h then z else z-h)
     ((if z < h then z else z-h)+(if z < h then L-h else h)) =
     f (min z ((raw-h)%L)) (max z ((raw-h)%L))
  rw [hmod, emod_centered L (z-h) (by omega) (by omega)]
  by_cases hz : z < h
  · simp only [ite_eq_left hz, ite_eq_left (show z-h<0 by omega)]
    congr 1 <;> omega
  · simp only [ite_eq_right hz, ite_eq_right (show ¬ z-h<0 by omega)]
    congr 1 <;> omega

end CastleNim.AdjacentStrip.Periodic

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


-- Uniform evaluation lemmas, independent of the transition number.
theorem orderedChordOffset_zero_left (k q b : Int) (hq : 2≤q) : orderedChordOffset k q 0 b = 0 := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.AdjacentStrip.Periodic.bandOffset
  simp (disch := omega) only [ite_eq_right, ite_true]

theorem orderedChordOffset_eq_margin_sub_five (k q a b : Int) (ha : 1≤a) (hn : 5<k+2-b) :
    orderedChordOffset k q a b = k+2-b-5 := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem orderedChordOffset_eq_margin_of_gap_le_five (k q a b : Int) (ha : 1≤a) (hg : b-a≤5)
    (hn : k+2-b≤5) : orderedChordOffset k q a b = k+2-b := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem orderedChordOffset_one_left (k q b : Int) (hn : k+2-b≤5) (hq : 3≤q) :
    orderedChordOffset k q 1 b = k+2-b := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, true_or]
  repeat' first | omega | split

theorem orderedChordOffset_eq_of_seven_le_gap (k q a b : Int) (ha : 2≤a) (hg : 7≤b-a)
    (hn : k+2-b≤5) (h : 3≤a ∨ 6≤k-3-a) :
    orderedChordOffset k q a b = k-3-a := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem orderedChordOffset_eq_of_not_exceptional (k q a b : Int) (ha : 2≤a) (hg : 6≤b-a)
    (hn : 1≤k+2-b ∧ k+2-b≤5) (hq : 3≤q)
    (hr : ¬(4≤q ∧ k+2-b≤4 ∧ (b-a=6 ∨ a=2))) :
    orderedChordOffset k q a b = k-3-a := by
  -- q=3 is necessarily in the initial branch (a≥2).
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset CastleNim.earlyRidgeOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem orderedChordOffset_eq_max_of_left_eq_two (k q a b : Int) (ha : a=2) (hg : 7≤b-a)
    (hn : k+2-b≤4) (hq : 4≤q) : orderedChordOffset k q a b = max (k-5) 6 := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem orderedChordOffset_eq_six_of_margin_eq_five (k q a b : Int) (ha : 2≤a) (hg : b-a=6)
    (hn : k+2-b=5) : orderedChordOffset k q a b = 6 := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem orderedChordOffset_eq_six_of_step_le_eleven (k q b : Int) (hk : k≤11) (hg : 6≤b-2)
    (hn : 2≤k+2-b ∧ k+2-b≤4) (hq : 4≤q) : orderedChordOffset k q 2 b = 6 := by
  unfold orderedChordOffset bandOffsetWithStep; (try dsimp only); unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset CastleNim.earlyRidgeOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right, true_and]
  repeat' first | omega | split

end CastleNim.AdjacentStrip.Band

namespace CastleNim.AdjacentStrip.Band
open CastleNim
open CastleNim.AdjacentStrip.Periodic

def chordOffset (k q x y : Int) : Int := onRepresentatives k (orderedChordOffset k q) x y

theorem chordOffset_eq_orderedChordOffset (k q x y : Int) (hx : 0≤x) (hxy : x≤y) (hy : y<k+2) :
    chordOffset k q x y = orderedChordOffset k q x y := by
  unfold chordOffset onRepresentatives
  rw [Int.emod_eq_of_lt hx (by omega), Int.emod_eq_of_lt (by omega : 0≤y) hy,
    show min x y=x by omega, show max x y=y by omega]

theorem stripOffsetFromNormalized_eq_orderedChordOffset (k q p g n raw : Int) (hk : 5≤k) (hq : 2≤q)
    (hp : 0≤p) (hg : 2≤g) (hn : 1≤n) (hsum : p+g+n=k+2)
    (hraw : raw<0 ↔ q-1≤p) :
    stripOffsetFromNormalized k p g False (stripPositiveOffset k q raw p g n) = orderedChordOffset k q p (p+g) := by
  have he : k+2-(p+g)=n := by omega
  have heg : p+g-p=g := by omega
  unfold orderedChordOffset bandOffsetWithStep; try dsimp only
  rw [he,heg]
  unfold stripOffsetFromNormalized stripPositiveOffset
  simp only [ite_eq_right (show ¬ k≤3 by omega), ite_false, ite_eq_right (show ¬ (k=4 ∧ g=2 ∧ p≤2) by omega)]
  by_cases hz : p=0
  · subst p
    simp (disch := omega) only [ite_eq_right, ite_true, Periodic.bandOffset]
  · rw [ite_eq_right hz]
    by_cases hinit : q≤3 ∧ q-1≤p
    · rw [ite_eq_left hinit]
      unfold positiveStripOffset
      rw [ite_eq_left (Or.inr ⟨hraw.mpr hinit.2,hinit.1⟩)]
    · rw [ite_eq_right hinit]
      by_cases hridge : 4≤q ∧ q-1≤p ∧ g=6 ∧ q+n≤7
      · rw [ite_eq_left hridge]
        unfold positiveStripOffset
        rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
        try dsimp only
        rw [ite_eq_left (by omega)]
      · rw [ite_eq_right hridge]
        have hu : (n>5 ∨ raw<0 ∧ q≤3) ↔ n>5 := by omega
        have hr : ¬(g=6 ∧ raw<0 ∧ q+n≤7) := by omega
        simp only [hu,ite_eq_right hr]
        exact positiveStripOffset_eq_bandOffset p g n (by omega) hg (by omega)

-- The actual strip chart agrees with the original formula on every early layer.
theorem stripOffset_eq_chordOffset (k q r s : Int) (hk : 5≤k) (hq : 2≤q ∧ q≤7)
    (hs : 0≤s) (hrs : s<r) (hrk : r<k) :
    stripOffset k q r s = chordOffset k q (q-s-3) (q-r-4) := by
  let L := k+2
  let raw := q-s-3
  let h := r-s+1
  let z := raw%L
  let p := if z<h then z else z-h
  let g := if z<h then L-h else h
  let n := L-p-g
  have hz0 : 0≤z := Int.emod_nonneg _ (by dsimp [L]; omega)
  have hz1 : z<L := Int.emod_lt_of_pos _ (by dsimp [L]; omega)
  have hg : 2≤g ∧ g≤k := by dsimp [g,L,h]; split <;> omega
  have hp : 0≤p := by dsimp [p]; split <;> omega
  have hn : 1≤n := by dsimp [n,p,g]; split <;> omega
  have hsum : p+g+n=k+2 := by dsimp [n,L]; omega
  have hw : raw<0 ↔ q-1≤p := by
    have hz : z = if raw<0 then raw+L else raw := emod_centered L raw (by dsimp [L,raw]; omega) (by dsimp [L,raw]; omega)
    by_cases hneg : raw<0
    · rw [ite_eq_left hneg] at hz
      have hzh : ¬ z<h := by dsimp [raw,L,h] at hz; omega
      simp only [p,ite_eq_right hzh]
      dsimp [raw,L,h] at *; omega
    · rw [ite_eq_right hneg] at hz
      dsimp [p]; split <;> dsimp [raw,L,h] at * <;> omega
  have hordered : chordOffset k q (q-s-3) (q-r-4) = orderedChordOffset k q p (p+g) := by
    rw [show q-r-4=raw-h by dsimp [raw,h]; omega]
    exact (normalizeStrip_eq_onRepresentatives (orderedChordOffset k q) k raw h (by omega)
      (by dsimp [h]; omega) (by dsimp [h]; omega)).symm
  rw [hordered]
  change stripOffsetFromNormalized k p g (k=4 ∧ q=2 ∧ r=3 ∧ s=1) (stripPositiveOffset k q raw p g n) = _
  simp only [show ¬(k=4 ∧ q=2 ∧ r=3 ∧ s=1) by omega]
  exact stripOffsetFromNormalized_eq_orderedChordOffset k q p g n raw hk hq.1 hp hg.1 hn hsum hw

-- A changing label is necessarily on a long chord with small right margin.
theorem chordOffset_ne_imp_bounds (k q a b : Int) (hq : 3≤q)
    (hv : IsValidChord k a b) (hc : orderedChordOffset k q a b ≠ orderedChordOffset k (q-1) a b) :
    q-2≤a ∧ 6≤b-a ∧ k+2-b≤5 := by
  unfold IsValidChord at hv
  have ha : q-2≤a := by
    by_cases h : q-2≤a
    · exact h
    · exfalso
      apply hc
      unfold orderedChordOffset bandOffsetWithStep; try dsimp only
      simp (disch := omega) only [ite_eq_right]
  have hpos : 1≤a := by omega
  have hn : k+2-b≤5 := by
    by_cases h : k+2-b≤5
    · exact h
    · exfalso
      exact hc ((orderedChordOffset_eq_margin_sub_five k q a b hpos (by omega)).trans (orderedChordOffset_eq_margin_sub_five k (q-1) a b hpos (by omega)).symm)
  have hg : 6≤b-a := by
    by_cases h : 6≤b-a
    · exact h
    · exfalso
      exact hc ((orderedChordOffset_eq_margin_of_gap_le_five k q a b hpos (by omega) hn).trans (orderedChordOffset_eq_margin_of_gap_le_five k (q-1) a b hpos (by omega) hn).symm)
  exact ⟨ha,hg,hn⟩

theorem sub_le_orderedChordOffset_of_six_le_gap (k q a b : Int)
    (hv : IsValidChord k a b) (ha : 2≤a) (hg : 6≤b-a) (hn : k+2-b≤5) :
    k-3-a ≤ orderedChordOffset k q a b := by
  unfold IsValidChord at hv
  unfold orderedChordOffset bandOffsetWithStep
  try dsimp only
  unfold CastleNim.stripBaseOffset CastleNim.AdjacentStrip.Periodic.bandOffset CastleNim.earlyRidgeOffset
  simp (disch := omega) only [ite_eq_left,ite_eq_right]
  repeat' first | omega | split

-- Only changed labels above the source's mex can occur on a same-layer ray.
theorem chordOffset_eq_or_lt_of_same_layer_move (k q r s z : Int) (hk : 5≤k) (hq : 3≤q ∧ q≤7)
    (hz : 0≤z) (hzs : z<s) (hsr : s<r) (hr : r<k) :
    let old := chordOffset k (q-1) (q-z-3) (q-s-4)
    let new := chordOffset k q (q-z-3) (q-s-4)
    let src := chordOffset k q (q-s-3) (q-r-4)
    new=old ∨ (src<new ∧ src<old) := by
  try dsimp only
  let L := k+2
  let X := q-s-4
  let Y := q-z-3
  let a := min (X%L) (Y%L)
  let b := max (X%L) (Y%L)
  have hX : X%L = if X<0 then X+L else X := emod_centered L X (by dsimp [X,L]; omega) (by dsimp [X,L]; omega)
  have hY : Y%L = if Y<0 then Y+L else Y := emod_centered L Y (by dsimp [Y,L]; omega) (by dsimp [Y,L]; omega)
  have hv : IsValidChord k a b := by
    unfold IsValidChord
    dsimp [a,b]
    rw [hX,hY]
    split <;> split <;> dsimp [X,Y,L] at * <;> omega
  have he (Q : Int) : chordOffset k Q (q-z-3) (q-s-4) = orderedChordOffset k Q a b := by
    unfold chordOffset onRepresentatives
    dsimp [a,b,X,Y,L]
    rw [Int.min_comm,Int.max_comm]
  rw [he q,he (q-1)]
  by_cases hc : orderedChordOffset k q a b = orderedChordOffset k (q-1) a b
  · exact Or.inl hc
  · right
    have hgeom := chordOffset_ne_imp_bounds k q a b hq.1 hv hc
    have ha : q-2≤a := hgeom.1
    have hnegX : X<0 := by
      by_cases hh : X<0
      · exact hh
      · rw [ite_eq_right hh] at hX
        dsimp [a] at ha
        rw [hX] at ha
        dsimp [X] at *; omega
    have hnegY : Y<0 := by
      by_cases hh : Y<0
      · exact hh
      · rw [ite_eq_right hh] at hY
        dsimp [a] at ha
        rw [hY] at ha
        dsimp [Y] at *; omega
    rw [ite_eq_left hnegX] at hX
    rw [ite_eq_left hnegY] at hY
    have haeq : a=X+L := by
      dsimp [a]; rw [hX,hY]; omega
    have hbeq : b=Y+L := by
      dsimp [b]; rw [hX,hY]; omega
    have ha2 : 2≤a := by rw [haeq]; dsimp [X,L]; omega
    have hsrc : chordOffset k q (q-s-3) (q-r-4) = orderedChordOffset k q (q-r-4+L) (a+1) := by
      unfold chordOffset onRepresentatives
      have hnegS : q-s-3<0 := by dsimp [Y] at hnegY; omega
      rw [emod_negative L (q-s-3) (by dsimp [L]; omega) hnegS,
        emod_negative L (q-r-4) (by dsimp [L]; omega) (by omega)]
      rw [haeq]
      congr 1 <;> dsimp [X,L] <;> omega
    rw [hsrc,orderedChordOffset_eq_margin_sub_five k q (q-r-4+L) (a+1) (by dsimp [L]; omega) (by unfold IsValidChord at hv; omega)]
    have hnew := sub_le_orderedChordOffset_of_six_le_gap k q a b hv ha2 hgeom.2.1 hgeom.2.2
    have hold := sub_le_orderedChordOffset_of_six_le_gap k (q-1) a b hv ha2 hgeom.2.1 hgeom.2.2
    omega

end CastleNim.AdjacentStrip.Band
