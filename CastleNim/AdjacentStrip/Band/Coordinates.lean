import CastleNim.AdjacentStrip.Band.Value
import CastleNim.Formula.Value
import CastleNim.AdjacentStrip.Periodic.Coordinates

namespace CastleNim.AdjacentStrip.Band
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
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
    simp (disch := omega) only [ite_eq_left,ite_eq_right, ite_true, Periodic.bandOffset]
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
  simp only [show ¬(k=4 ∧ q=2 ∧ r=3 ∧ s=1) by omega, ite_false]
  exact stripOffsetFromNormalized_eq_orderedChordOffset k q p g n raw hk hq.1 hp hg.1 hn hsum hw

-- A changing label is necessarily on a long chord with small right margin.
theorem chordOffset_ne_imp_bounds (k q a b : Int) (hk : 5≤k) (hq : 3≤q)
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
      exact hc ((orderedChordOffset_eq_margin_sub_five k q a b hpos (by omega) (by omega)).trans (orderedChordOffset_eq_margin_sub_five k (q-1) a b hpos (by omega) (by omega)).symm)
  have hg : 6≤b-a := by
    by_cases h : 6≤b-a
    · exact h
    · exfalso
      exact hc ((orderedChordOffset_eq_margin_of_gap_le_five k q a b hpos (by omega) hn (by omega)).trans (orderedChordOffset_eq_margin_of_gap_le_five k (q-1) a b hpos (by omega) hn (by omega)).symm)
  exact ⟨ha,hg,hn⟩

theorem sub_le_orderedChordOffset_of_six_le_gap (k q a b : Int) (hk : 5≤k) (hq : 2≤q)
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
    have hgeom := chordOffset_ne_imp_bounds k q a b hk hq.1 hv hc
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
    rw [hsrc,orderedChordOffset_eq_margin_sub_five k q (q-r-4+L) (a+1) (by dsimp [L]; omega) (by unfold IsValidChord at hv; omega) (by omega)]
    have hnew := sub_le_orderedChordOffset_of_six_le_gap k q a b hk (by omega) hv ha2 hgeom.2.1 hgeom.2.2
    have hold := sub_le_orderedChordOffset_of_six_le_gap k (q-1) a b hk (by omega) hv ha2 hgeom.2.1 hgeom.2.2
    omega

end CastleNim.AdjacentStrip.Band
