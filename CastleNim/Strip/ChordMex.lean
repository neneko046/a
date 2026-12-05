import CastleNim.Strip.Chord
import CastleNim.Strip.Offset
import CastleNim.Strip.LayerExclusion
import CastleNim.Strip.LayerCoverage

namespace CastleNim.Strip.Chord
open CastleNim
open CastleNim.Strip
open CastleNim.Strip.Stationary

theorem chordOffset_comm (k q x y : Int) : chordOffset k q x y = chordOffset k q y x := by
  exact onRepresentatives_comm k _ x y
theorem chordOffset_add_period_right (k q x y : Int) : chordOffset k q x (y + (k + 2)) =
    chordOffset k q x y := by
  exact onRepresentatives_add_period_right k _ x y
theorem chordOffset_add_period_left (k q x y : Int) : chordOffset k q (x + (k + 2)) y =
    chordOffset k q x y := by
  rw [chordOffset_comm k q (x + (k + 2)) y, chordOffset_add_period_right, chordOffset_comm]

theorem chordMexAt_of_ordered (k q a b : Int) (hv : IsValidChord k a b) (nh : NoHit k q)
    (hw : ∀ m, 0 ≤ m → m < orderedChordOffset k q a b → HitsChordOffset k q a b m)
      : ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k b (b - a) := by
  have hv' := hv
  unfold IsValidChord at hv'
  have ha (j : Int) (hj : 2 ≤ j) (hjh : j ≤ b - a) (hp : 1 ≤ a) :
      chordOffset k (q - 1) (a - 1) (a - 1 + j) = orderedChordOffset k (q - 1) (a - 1)
        (a - 1 + j) :=
    chordOffset_eq_orderedChordOffset k (q - 1) _ _ (by omega) (by omega) (by omega)
  have ha0 (j : Int) (hj : 2 ≤ j) (hjh : j ≤ b - a) (hp : a = 0) :
      chordOffset k (q - 1) (a - 1) (a - 1 + j) = orderedChordOffset k (q - 1) (j - 1) (k + 1) := by
    rw [hp, ← chordOffset_add_period_left k (q - 1), chordOffset_comm]
    rw [show 0 - 1 + j = j - 1 by omega, show 0 - 1 + (k + 2) = k + 1 by omega]
    exact chordOffset_eq_orderedChordOffset k (q - 1) _ _ (by omega) (by omega) (by omega)
  have hbL (x : Int) (hx : 0 ≤ x) (hx' : x < a) :
      chordOffset k (q - 1) (b - 1) x = orderedChordOffset k (q - 1) x (b - 1) := by
    rw [chordOffset_comm]; exact chordOffset_eq_orderedChordOffset k (q - 1) _ _ hx (by omega)
      (by omega)
  have hbR (y : Int) (hy : b + 1 ≤ y) (hy' : y < k + 2) :
      chordOffset k (q - 1) (b - 1) (y - (k + 2)) = orderedChordOffset k (q - 1) (b - 1) y := by
    rw [← chordOffset_add_period_right k (q - 1), show y - (k + 2) + (k + 2) = y by omega]
    exact chordOffset_eq_orderedChordOffset k (q - 1) _ _ (by omega) (by omega) hy'
  simp only [ChordMexAt, OffsetMex, HitsOffset]
  rw [show b - (b - a) = a by omega, chordOffset_comm k q b a,
    chordOffset_eq_orderedChordOffset k q a b (by omega) (by omega) (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj hjh
    by_cases hp : a = 0
    · rw [ha0 j hj hjh hp]; exact nh _ _ _ _ hv (by unfold IsChordMove; omega)
    · rw [ha j hj hjh (by omega)]; exact nh _ _ _ _ hv (by unfold IsChordMove; omega)
  · intro j hj hjk
    by_cases h : j < b
    · rw [hbL (b - 1 - j) (by omega) (by omega)]
      exact nh _ _ _ _ hv (by unfold IsChordMove; omega)
    · rw [show b - 1 - j = (b - 1 - j + (k + 2)) - (k + 2) by omega,
        hbR (b - 1 - j + (k + 2)) (by omega) (by omega)]
      exact nh _ _ _ _ hv (by unfold IsChordMove; omega)
  · intro m hm hlt
    obtain ⟨x, y, he, heq⟩ := hw m hm hlt
    unfold IsChordMove at he
    rcases he with ⟨hp, hx, hy, hy'⟩ | ⟨hp, hx, hx', hy⟩ | ⟨hx, hx', hy⟩ | ⟨hx, hy, hy'⟩
    · left; refine ⟨y - a + 1, by omega, by omega, ?_⟩
      rw [ha (y - a + 1) (by omega) (by omega) hp, show a - 1 + (y - a + 1) = y by omega, ← hx, heq]
    · left; refine ⟨x + 1, by omega, by omega, ?_⟩
      rw [ha0 (x + 1) (by omega) (by omega) hp, show x + 1 - 1 = x by omega, ← hy, heq]
    · right; refine ⟨b - 1 - x, by omega, by omega, ?_⟩
      rw [show b - 1 - (b - 1 - x) = x by omega, hbL x hx hx', ← hy, heq]
    · right; refine ⟨b - 1 - y + (k + 2), by omega, by omega, ?_⟩
      rw [show b - 1 - (b - 1 - y + (k + 2)) = y - (k + 2) by omega, hbR y hy hy', ← hx, heq]

-- Normalization and swap are independent of the layer labels.
theorem chordOffset_add_offsets_emod (k q t u v : Int) :
    chordOffset k q (t + u) (t + v) = chordOffset k q (t % (k + 2) + u) (t % (k + 2) + v) := by
  exact onRepresentatives_add_offsets_emod k _ t u v

theorem chordMexAt_chordOffset_emod_iff (k q t h : Int)
    : ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k t h ↔
    ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k (t % (k + 2)) h :=
  chordMexAt_emod_iff (chordOffset k q) (chordOffset k
    (q - 1)) k t h (chordOffset_add_offsets_emod k q) (chordOffset_add_offsets_emod k (q - 1))

theorem chordMexAt_chordOffset_swap_iff (k q t h : Int)
    : ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k (t - h) (k + 2 - h) ↔
    ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k t h := by
  have hc : chordOffset k q (t - h) (t - h - (k + 2 - h)) = chordOffset k q t (t - h) := by
    rw [show t - h - (k + 2 - h) = t - (k + 2) by omega, ← chordOffset_add_period_right k q (t - h),
      show t - (k + 2) + (k + 2) = t by omega, chordOffset_comm]
  have ha (j : Int) : chordOffset k (q - 1) (t - h - (k + 2 - h) - 1) (t - h - (k + 2 - h) - 1 + j)=
      chordOffset k (q - 1) (t - 1) (t - 1 - (k + 2 - j)) := by
    rw [show t - h - (k + 2 - h) - 1 = t - 1 - (k + 2) by omega,
      ← chordOffset_add_period_left k (q - 1),
      show t - 1 - (k + 2) + (k + 2) = t - 1 by omega]
    congr 1 <;> omega
  have hb (j : Int) : chordOffset k (q - 1) (t - h - 1) (t - h - 1 - j)=
      chordOffset k (q - 1) (t - h - 1) (t - h - 1 + (k + 2 - j)) := by
    rw [← chordOffset_add_period_right k (q - 1) (t - h - 1)]; congr 1 <;> omega
  simp only [ChordMexAt, OffsetMex, HitsOffset, hc, ha, hb]
  constructor
  · rintro ⟨ha, hb, hw⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hj hj'; have H := hb (k + 2 - j) (by omega)
        (by omega); rwa [show k + 2 - (k + 2 - j) = j by omega] at H
    · intro j hj hj'; have H := ha (k + 2 - j) (by omega)
        (by omega); rwa [show k + 2 - (k + 2 - j) = j by omega] at H
    · intro m hm hm'; rcases hw m hm hm' with ⟨j, hj, hj', he⟩ | ⟨j, hj, hj', he⟩
      · exact Or.inr ⟨k + 2 - j, by omega, by omega, he⟩
      · exact Or.inl ⟨k + 2 - j, by omega, by omega, he⟩
  · rintro ⟨ha, hb, hw⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hj hj'; exact hb (k + 2 - j) (by omega) (by omega)
    · intro j hj hj'; exact ha (k + 2 - j) (by omega) (by omega)
    · intro m hm hm'; rcases hw m hm hm' with ⟨j, hj, hj', he⟩ | ⟨j, hj, hj', he⟩
      · exact Or.inr ⟨k + 2 - j, by omega, by omega,
          by simpa only [show k + 2 - (k + 2 - j) = j by omega] using he⟩
      · exact Or.inl ⟨k + 2 - j, by omega, by omega,
          by simpa only [show k + 2 - (k + 2 - j) = j by omega] using he⟩

theorem chordMexAt_of_noHit_of_witness (k q t h : Int) (hk : 5 ≤ k) (hh : 2 ≤ h) (hh' : h ≤ k) (nh
    : NoHit k q)
    (hw : ∀ a b m, IsValidChord k a b → 0 ≤ m → m < orderedChordOffset k q a b →
      HitsChordOffset k q a b m) : ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k t h := by
  apply (chordMexAt_chordOffset_emod_iff k q t h).mpr
  let z := t % (k + 2)
  have hz0 : 0 ≤ z := Int.emod_nonneg _ (by omega)
  have hz1 : z < k + 2 := Int.emod_lt_of_pos _ (by omega)
  change ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k z h
  by_cases hz : h ≤ z
  · have hv : IsValidChord k (z - h) z := by unfold IsValidChord; omega
    have H := chordMexAt_of_ordered k q (z - h) z hv nh (fun m hm hlt => hw _ _ m hv hm hlt)
    simpa only [show z - (z - h) = h by omega] using H
  · apply (chordMexAt_chordOffset_swap_iff k q z h).mp
    apply (chordMexAt_chordOffset_emod_iff k q (z - h) (k + 2 - h)).mpr
    rw [emod_negative (k + 2) (z - h) (by omega) (by omega)]
    have hv : IsValidChord k z (z - h + (k + 2)) := by unfold IsValidChord; omega
    have H := chordMexAt_of_ordered k q z (z - h + (k + 2)) hv nh
      (fun m hm hlt => hw _ _ m hv hm hlt)
    simpa only [show z - h + (k + 2) - z = k + 2 - h by omega] using H

-- From layer seven onward the ordered chart is stationary on all representatives.
theorem chordOffset_eq_offset_of_seven_le (k q x y : Int) (hk : 5 ≤ k) (hq : 7 ≤ q) :
    chordOffset k q x y = Stationary.offset k x y := by
  unfold chordOffset Stationary.offset onRepresentatives
  apply orderedChordOffset_eq_stationary k q _ _ hq
  have hx := Int.emod_lt_of_pos x (show 0 < k + 2 by omega)
  have hy := Int.emod_lt_of_pos y (show 0 < k + 2 by omega)
  omega

-- One layer-to-layer mex theorem covers all transitions.
theorem chordMexAt_chordOffset (k q t h : Int) (hk : 5 ≤ k) (hq : 3 ≤ q)
    (hh : 2 ≤ h) (hhk : h ≤ k) : ChordMexAt (chordOffset k q) (chordOffset k (q - 1)) k t h := by
  have early (Q : Int) (hQ : 3 ≤ Q ∧
    Q ≤ 8) : ChordMexAt (chordOffset k Q) (chordOffset k (Q - 1)) k t h :=
    chordMexAt_of_noHit_of_witness k Q t h hk hh hhk (Direct.noHit k Q hQ.1)
      (fun a b m hv hm hlt => hitsChordOffset_of_lt k Q a b m hk hQ hv hm hlt)
  by_cases hq8 : q ≤ 8
  · exact early q ⟨hq, hq8⟩
  · have H := early 8 (by omega)
    simp only [ChordMexAt, show (8 : Int) - 1 = 7 by decide,
      chordOffset_eq_offset_of_seven_le k 8 _ _ hk (by omega),
        chordOffset_eq_offset_of_seven_le k 7 _ _ hk (by omega)] at H
    simpa only [ChordMexAt, chordOffset_eq_offset_of_seven_le k q _ _ hk (by omega),
      chordOffset_eq_offset_of_seven_le k (q - 1) _ _ hk (by omega)] using H

-- The original mature mex theorem is a specialization of the layer theorem.
theorem chordMexAt_offset (k t h : Int) (hk : 5 ≤ k) (hh : 2 ≤ h) (hhk : h ≤ k) :
    ChordMexAt (Stationary.offset k) (Stationary.offset k) k t h := by
  have H := chordMexAt_chordOffset k 8 t h hk (by omega) hh hhk
  simpa only [ChordMexAt, show (8 : Int) - 1 = 7 by decide,
    chordOffset_eq_offset_of_seven_le k 8 _ _ hk (by omega),
      chordOffset_eq_offset_of_seven_le k 7 _ _ hk (by omega)] using H

end CastleNim.Strip.Chord

namespace CastleNim.Strip.Stationary

-- The finite chart check is the mex proposition restricted to bounded indices.
abbrev FiniteChordMex (f g : Int → Int → Int) (k : Nat) : Prop :=
  ∀ t : Fin (k + 2), ∀ i : Fin (k - 1),
    let T : Int := t.val
    let h : Int := (i.val : Int) + 2
    let v := f T (T - h)
    (∀ j : Fin (k + 1), 2 ≤ (j.val : Int) → (j.val : Int) ≤ h → g (T - h - 1)
      (T - h - 1 + j.val) ≠ v) ∧
    (∀ j : Fin (k + 1), h ≤ (j.val : Int) → g (T - 1) (T - 1 - j.val) ≠ v) ∧
    (∀ m : Fin v.toNat,
      (∃ j : Fin (k + 1), 2 ≤ (j.val : Int) ∧ (j.val : Int) ≤ h ∧
        g (T - h - 1) (T - h - 1 + j.val) = m.val) ∨
      (∃ j : Fin (k + 1), h ≤ (j.val : Int) ∧ g (T - 1) (T - 1 - j.val) = m.val))

theorem chordMexAt_of_finiteChordMex (f g : Int → Int → Int) (k : Nat) (t h : Int) (hk : 2 ≤ k)
    (hh0 : 2 ≤ h) (hh1 : h ≤ k)
    (hf : ∀ t a b : Int, f (t + a) (t + b) = f (t % (k + 2) + a) (t % (k + 2) + b))
    (hg : ∀ t a b : Int, g (t + a) (t + b) = g (t % (k + 2) + a) (t % (k + 2) + b))
    (hc : FiniteChordMex f g k) : ChordMexAt f g k t h := by
  apply (chordMexAt_emod_iff f g k t h hf hg).mpr
  let z := t % ((k : Int) + 2)
  have hz0 := Int.emod_nonneg t (show (k : Int) + 2 ≠ 0 by omega)
  have hz1 := Int.emod_lt_of_pos t (show 0 < (k : Int) + 2 by omega)
  have H := hc ⟨z.toNat, by dsimp [z]; omega⟩ ⟨(h - 2).toNat, by omega⟩
  have ez : (z.toNat : Int) = z := by dsimp [z]; omega
  have eh : ((h - 2).toNat : Int) + 2 = h := by omega
  dsimp only at H
  rw [ez, eh] at H
  change ChordMexAt f g k z h
  refine ⟨?_, ?_, ?_⟩
  · intro j hj0 hj1
    let i : Fin (k + 1) := ⟨j.toNat, by omega⟩
    have ei : (i.val : Int) = j := by dsimp [i]; omega
    simpa only [ei] using H.1 i (by omega) (by omega)
  · intro j hj0 hj1
    let i : Fin (k + 1) := ⟨j.toNat, by omega⟩
    have ei : (i.val : Int) = j := by dsimp [i]; omega
    simpa only [ei] using H.2.1 i (by omega)
  · intro m hm0 hm
    let i : Fin (f z (z - h)).toNat := ⟨m.toNat, by omega⟩
    have ei : (i.val : Int) = m := by dsimp [i]; omega
    rcases H.2.2 i with ⟨j, hj0, hj1, he⟩ | ⟨j, hj0, he⟩
    · exact Or.inl ⟨j.val, hj0, hj1, by rwa [ei] at he⟩
    · exact Or.inr ⟨j.val, hj0, by have := j.isLt; omega, by rwa [ei] at he⟩

end CastleNim.Strip.Stationary

namespace CastleNim.Strip
open Stationary

private theorem layerOffset_eq_smallLayerOffset (k q x y : Int) (hk : k ≤ 4) :
    let a := min (x % (k + 2)) (y % (k + 2))
    let b := max (x % (k + 2)) (y % (k + 2))
    layerOffset k q x y = smallLayerOffset k q a b := by
  simp [layerOffset, onRepresentatives, hk]

private theorem layerOffset_eq_of_ne_two (k q : Int) (hk : k ≤ 4) (hq : q ≠ 2) :
    layerOffset k q = layerOffset k 4 := by
  funext x y
  rw [layerOffset_eq_smallLayerOffset k q x y hk, layerOffset_eq_smallLayerOffset k 4 x y hk]
  simp [smallLayerOffset, hq]

private theorem chordMexAt_layerOffset_of_le_four (k q t h : Int) (hk : k ≤ 4) (hq : 3 ≤ q)
    (hh : 2 ≤ h) (hhk : h ≤ k) : ChordMexAt (layerOffset k q) (layerOffset k (q - 1)) k t h := by
  have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have early (Q : Int) (hQ : Q = 3 ∨
    Q = 4) : ChordMexAt (layerOffset k Q) (layerOffset k (Q - 1)) k t h := by
    rcases hcases with rfl | rfl | rfl <;> rcases hQ with rfl | rfl <;>
      exact chordMexAt_of_finiteChordMex _ _ _ t h (by decide) hh hhk
        (onRepresentatives_add_offsets_emod _ _) (onRepresentatives_add_offsets_emod _ _)
          (by decide)
  by_cases h3 : q = 3
  · exact early q (Or.inl h3)
  · rw [layerOffset_eq_of_ne_two k q hk (by omega), layerOffset_eq_of_ne_two k (q - 1) hk
      (by omega)]
    have H := early 4 (Or.inr rfl)
    rwa [layerOffset_eq_of_ne_two k (4 - 1) hk (by omega)] at H

private theorem layerOffset_eq_prev_of_le_four (k q r s t : Int) (hk : k ≤ 4) (hq : 3 ≤ q)
    (ht : 0 ≤ t) (hts : t < s) (hsr : s < r) (hr : r < k) :
    layerOffset k q (q - t - 3) (q - s - 4) = layerOffset k (q - 1) (q - t - 3) (q - s - 4) := by
  by_cases h3 : q = 3
  · subst q
    rw [layerOffset_eq_smallLayerOffset k 3 _ _ hk,
      layerOffset_eq_smallLayerOffset k (3 - 1) _ _ hk]
    by_cases h4 : k = 4
    · subst k
      have H : ¬ (min ((3 - t - 3) % 6) ((3 - s - 4) % 6) = 1 ∧
        max ((3 - t - 3) % 6) ((3 - s - 4) % 6) = 4) := by omega
      simp [smallLayerOffset, H]
    · simp [smallLayerOffset, h4]
  · rw [layerOffset_eq_of_ne_two k q hk (by omega), layerOffset_eq_of_ne_two k (q - 1) hk
      (by omega)]

private theorem layerOffset_eq_chordOffset (k q : Int) (hk : 5 ≤ k) :
    layerOffset k q = Chord.chordOffset k q := by
  funext x y
  simp [layerOffset, Chord.chordOffset, onRepresentatives, show ¬ k ≤ 4 by omega]

theorem chordMexAt_layerOffset (k q t h : Int) (hq : 3 ≤ q) (hh : 2 ≤ h) (hhk : h ≤ k) :
    ChordMexAt (layerOffset k q) (layerOffset k (q - 1)) k t h := by
  by_cases hk4 : k ≤ 4
  · exact chordMexAt_layerOffset_of_le_four k q t h hk4 hq hh hhk
  · rw [layerOffset_eq_chordOffset k q (by omega), layerOffset_eq_chordOffset k (q - 1) (by omega)]
    exact Chord.chordMexAt_chordOffset k q t h (by omega) hq hh hhk

private theorem layerOffset_eq_or_lt_of_same_layer_move (k q r s z : Int) (hq : 3 ≤ q)
    (hz : 0 ≤ z) (hzs : z < s) (hsr : s < r) (hr : r < k) :
    let old := layerOffset k (q - 1) (q - z - 3) (q - s - 4)
    let new := layerOffset k q (q - z - 3) (q - s - 4)
    let src := layerOffset k q (q - s - 3) (q - r - 4)
    new = old ∨ (src < new ∧ src < old) := by
  dsimp only
  by_cases hk4 : k ≤ 4
  · exact Or.inl (layerOffset_eq_prev_of_le_four k q r s z hk4 hq hz hzs hsr hr)
  · rw [layerOffset_eq_chordOffset k q (by omega), layerOffset_eq_chordOffset k (q - 1) (by omega)]
    by_cases hq7 : q ≤ 7
    · exact Chord.chordOffset_eq_or_lt_of_same_layer_move k q r s z (by omega) ⟨hq,
        hq7⟩ hz hzs hsr hr
    · exact Or.inl (by rw [Chord.chordOffset_eq_offset_of_seven_le k q _ _ (by omega) (by omega),
        Chord.chordOffset_eq_offset_of_seven_le k (q - 1) _ _ (by omega) (by omega)])

theorem stripMexAt (k q r s : Int) (hq : 3 ≤ q) (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    StripMexAt k q r s := by
  apply stripMexAt_of_chord_successors k q r s (layerOffset k q) (layerOffset k (q - 1))
    (onRepresentatives_comm k _) (onRepresentatives_add_period_right k _) hq hs hrs hrk rfl _
    (chordMexAt_layerOffset k q _ _ hq (by omega) (by omega))
  intro Q R S hQ hS hSR hRk hmv
  unfold stripOffset
  rcases hmv with h | h | h
  · rw [h.1]; exact Or.inl rfl
  · rw [h.1]; exact Or.inl rfl
  · rw [h.1, ← h.2]
    exact layerOffset_eq_or_lt_of_same_layer_move k q r s S hq hS (by omega) hrs hrk

end CastleNim.Strip
