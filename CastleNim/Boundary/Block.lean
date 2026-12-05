import CastleNim.Formula
import CastleNim.Block.NonStrip

namespace CastleNim.Finite
open Block

def boundaryBlockValue (k c u v r s : Int) : Int :=
  if u = 2 ∧ v = 3 then boundaryStripValue c r s
  else if u = 3 ∧ v = 2 then boundaryStripValue c s r
  else blockValue k u v r s

def InsideBoundary (k c u r : Int) : Prop :=
  0 ≤ u ∧ 0 ≤ r ∧ r < k ∧ (u < 3 ∨ u = 3 ∧ r ≤ c)

def IsBoundaryBlockMove (k c u v r s w z t h : Int) : Prop :=
  InsideBoundary k c w t ∧ InsideBoundary k c z h ∧
  ((w = u - 1 ∧ t = r ∧ IsBlockShift v s z h) ∨ (z = v - 1 ∧ h = s ∧ IsBlockShift u r w t))

def HitsBlockValue (k c u v r s m : Int) : Prop :=
  ∃ w z t h : Int, IsBoundaryBlockMove k c u v r s w z t h ∧ boundaryBlockValue k c w z t h = m

/-- The boundary-strip successor image consists of an initial interval and two possible outliers. -/
def StripValueImage (k c r s m : Int) : Prop :=
  (0 ≤ m ∧ m < max (3 + c + s) (r + 1)) ∨ (r ≥ 2 ∧ m = k + 2) ∨ (s = 0 ∧ m = k + 3)

theorem hitsBlockValue_iff_stripValueImage (k c r s m : Int) (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1)
    (hs : 0 ≤ s ∧ s ≤ c) (hr : s < r ∧ r < k) :
    HitsBlockValue k c 2 3 r s m ↔ StripValueImage k c r s m := by
  constructor
  · rintro ⟨w, z, t, h, ⟨hw, hz, hm⟩, hv⟩
    unfold InsideBoundary at hw hz
    unfold IsBlockShift at hm
    have hg : (w = 1 ∧ z = 2 ∧ ((t = r ∧ s ≤ h) ∨ (h = s ∧ r ≤ t))) ∨
        (w = 1 ∧ z = 3 ∧ t = r) ∨ (w = 2 ∧ z = 2) ∨ (w = 3 ∧ z = 2 ∧ h = s ∧ t < r) := by omega
    unfold StripValueImage
    rcases hg with ⟨rfl, rfl, H⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, H⟩ <;>
      simp [boundaryBlockValue, blockValue, orderedBlockValue, quotientParity, quotientOneValue,
        boundaryStripValue, Int.max_def] at hv ⊢ <;>
      (repeat' first | omega | split at hv | split)
  · intro hm
    unfold StripValueImage at hm
    simp only [Int.max_def] at hm
    by_cases h0 : m = 0
    · refine ⟨2, 2, 0, s, ?_, ?_⟩
      · unfold IsBoundaryBlockMove InsideBoundary IsBlockShift; omega
      · simp [boundaryBlockValue, blockValue, orderedBlockValue, quotientParity, h0]
    by_cases hrev : m = 1 ∨ (m = 4 ∧ s = 1)
    · let j := if m = 1 then s else 0
      refine ⟨3, 2, j, s, ?_, ?_⟩
      · unfold IsBoundaryBlockMove InsideBoundary IsBlockShift
        dsimp [j]; split <;> omega
      · simp [boundaryBlockValue, boundaryStripValue, Int.max_def]
        dsimp [j]; repeat' first | omega | split
    by_cases hlo : m = 2 ∨ (m = 3 ∧ c = 1)
    · refine ⟨1, 3, r, m - 2, ?_, ?_⟩
      · unfold IsBoundaryBlockMove InsideBoundary IsBlockShift; omega
      · simp [boundaryBlockValue, blockValue, orderedBlockValue, quotientOneValue]
        repeat' first | omega | split
    let j := if m = k + 3 then 0 else if m = k + 2 then 1 else m - 1
    have hj : s ≤ j ∧ j < r := by
      dsimp [j]; repeat' first | omega | split | split at hm
    refine ⟨1, 2, r, j, ?_, ?_⟩
    · unfold IsBoundaryBlockMove InsideBoundary IsBlockShift; omega
    · simp [boundaryBlockValue, blockValue, orderedBlockValue, quotientOneValue]
      dsimp [j]; repeat' first | omega | split | split at hm

-- The finite target restriction is exactly the original block move with a cap.
theorem isBoundaryBlockMove_iff (k c u v r s w z t h : Int) :
    IsBoundaryBlockMove k c u v r s w z t h ↔ IsBlockMove k u v r s w z t h ∧
      LexLE w t 3 c ∧ LexLE z h 3 c := by
  unfold IsBoundaryBlockMove InsideBoundary IsBlockMove LexLE
  constructor
  · rintro ⟨⟨hw, ht, htk, hc1⟩, ⟨hz, hh, hhk, hc2⟩, hm⟩
    exact ⟨⟨hw, hz, ⟨ht, htk⟩, ⟨hh, hhk⟩, hm⟩, hc1, hc2⟩
  · rintro ⟨⟨hw, hz, ⟨ht, htk⟩, ⟨hh, hhk⟩, hm⟩, hc1, hc2⟩
    exact ⟨⟨hw, ht, htk, hc1⟩, ⟨hz, hh, hhk, hc2⟩, hm⟩

-- At any ordered nonstrip source, the corrected source value is unchanged.
theorem boundaryBlockValue_eq_blockValue_of_not_mem_strip (k c u v r s : Int) (ho : u ≤ v)
    (hn : ¬(u = 2 ∧ v = 3 ∧ s < r)) : boundaryBlockValue k c u v r s = blockValue k u v r s := by
  unfold boundaryBlockValue
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    simp [boundaryStripValue, blockValue, orderedBlockValue, quotientParity, show ¬ s < r by omega,
      show r ≤ s by omega]
  · rw [ite_eq_right (by omega)]

-- A corrected strip target can only be reached from a source of small value.
private theorem nonstrip_source_value_le_two (k u v r s : Int)
    (hsrc : (u = 2 ∧ v = 3 ∧ r ≤ s) ∨ (u = 3 ∧ v = 3)) :
    blockValue k u v r s ≤ 2 := by
  rcases hsrc with ⟨rfl, rfl, hrs⟩ | ⟨rfl, rfl⟩
  · simp [blockValue, orderedBlockValue, quotientParity, show ¬ s < r by omega]
  · simp [blockValue, orderedBlockValue, quotientParity]

-- Both value functions exceed two on an accessible corrected strip target.
private theorem strip_target_values_gt_two (k c r s : Int)
    (hk : 0 < k) (hc : 0 ≤ c) (hs : 0 ≤ s) (hrs : s < r) :
    2 < blockValue k 2 3 r s ∧ 2 < boundaryStripValue c r s := by
  have hn := Formula.stripOffset_nonneg k 2 r s hk
  simp [blockValue, orderedBlockValue, adjacentStripValue, boundaryStripValue, hrs,
    show ¬ r ≤ s by omega]
  omega

-- Any change accessible from a nonstrip source is above its mex.
theorem blockValue_le_two_of_boundaryBlockValue_ne (k c u v r s w z t h : Int)
    (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1) (hu : InsideBoundary k c u r) (hv : InsideBoundary k c v s)
    (ho : u ≤ v) (hn : ¬(u = 2 ∧ v = 3 ∧ s < r))
    (hm : IsBoundaryBlockMove k c u v r s w z t h)
    (hd : blockValue k w z t h ≠ boundaryBlockValue k c w z t h) :
    blockValue k u v r s ≤ 2 ∧ 2 < blockValue k w z t h ∧ 2 < boundaryBlockValue k c w z t h := by
  have hstrip : (w = 2 ∧ z = 3 ∧ h < t) ∨ (w = 3 ∧ z = 2 ∧ t < h) := by
    unfold boundaryBlockValue at hd
    split at hd
    · rename_i h23
      obtain ⟨rfl, rfl⟩ := h23
      left; refine ⟨rfl, rfl, ?_⟩
      by_cases hlt : h < t
      · exact hlt
      · exact False.elim (hd (by simp [blockValue, orderedBlockValue, quotientParity,
          boundaryStripValue, hlt, show t ≤ h by omega]))
    · split at hd
      · rename_i h32
        obtain ⟨rfl, rfl⟩ := h32
        right; refine ⟨rfl, rfl, ?_⟩
        by_cases hlt : t < h
        · exact hlt
        · exact False.elim (hd (by simp [blockValue, orderedBlockValue, quotientParity,
            boundaryStripValue, hlt, show h ≤ t by omega]))
      · exact False.elim (hd rfl)
  have hsrc : (u = 2 ∧ v = 3 ∧ r ≤ s) ∨ (u = 3 ∧ v = 3) := by
    unfold IsBoundaryBlockMove InsideBoundary IsBlockShift at hm
    unfold InsideBoundary at hu hv
    omega
  refine ⟨nonstrip_source_value_le_two k u v r s hsrc, ?_⟩
  rcases hstrip with ⟨rfl, rfl, hlt⟩ | ⟨rfl, rfl, hlt⟩
  · have hvals := strip_target_values_gt_two k c t h (by omega) hc.1 hm.2.1.2.1 hlt
    simpa [boundaryBlockValue] using hvals
  · have hvals := strip_target_values_gt_two k c h t (by omega) hc.1 hm.1.2.1 hlt
    have he : blockValue k 3 2 t h = blockValue k 2 3 h t := by simp [blockValue]
    simpa [boundaryBlockValue, he] using hvals

-- No separate nonstrip hypothesis: use the original source-height theorem.
theorem isMex_boundaryBlockValue (k c u v r s : Int) (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1)
    (hcase : c = 0 ∨ 4 ≤ k) (hu : InsideBoundary k c u r) (hv : InsideBoundary k c v s)
    (ho : u ≤ v) (hsort : u < v ∨ r ≤ s) :
    ¬HitsBlockValue k c u v r s (boundaryBlockValue k c u v r s) ∧
    ∀ m : Int, 0 ≤ m → m < boundaryBlockValue k c u v r s → HitsBlockValue k c u v r s m := by
  by_cases hstrip : u = 2 ∧ v = 3 ∧ s < r
  · obtain ⟨rfl, rfl, hrs⟩ := hstrip
    have hs : 0 ≤ s ∧ s ≤ c := by unfold InsideBoundary at hv; omega
    have hr : s < r ∧ r < k := ⟨hrs, hu.2.2.1⟩
    have he : boundaryBlockValue k c 2 3 r s = max (3 + c + s) (r + 1) := by
      simp [boundaryBlockValue, boundaryStripValue, show ¬ r ≤ s by omega]
    rw [he, hitsBlockValue_iff_stripValueImage k c r s _ hk hc hs hr]
    constructor
    · unfold StripValueImage; simp only [Int.max_def]; split <;> omega
    · intro m hm0 hm
      exact (hitsBlockValue_iff_stripValueImage k c r s m hk hc hs hr).2 (Or.inl ⟨hm0, hm⟩)
  · rw [boundaryBlockValue_eq_blockValue_of_not_mem_strip k c u v r s ho hstrip]
    have hn : ¬(2 ≤ u ∧ v = u + 1 ∧ s < r) := by unfold InsideBoundary at hu hv; omega
    obtain ⟨hno, hw⟩ := Block.NonStrip.mexAtSourceHeight k u v r s (by omega) hu.1 ho hsort
      ⟨hu.2.1, hu.2.2.1⟩ ⟨hv.2.1, hv.2.2.1⟩ hn
    constructor
    · rintro ⟨w, z, t, h, hm, he⟩
      by_cases hd : blockValue k w z t h = boundaryBlockValue k c w z t h
      · exact hno w z t h ((isBoundaryBlockMove_iff k c u v r s w z t h).1 hm).1 (hd.trans he)
      · have hb := blockValue_le_two_of_boundaryBlockValue_ne k c u v r s
          w z t h hk hc hu hv ho hstrip hm hd
        omega
    · intro m hm0 hm
      obtain ⟨w, z, t, h, hmv, hw, hz, he⟩ := hw m hm0 hm
      have hcap : LexLE v s 3 c := hv.2.2.2
      have hmove := (isBoundaryBlockMove_iff k c u v r s w z t h).2
        ⟨hmv, hw.trans hcap, hz.trans hcap⟩
      refine ⟨w, z, t, h, hmove, ?_⟩
      by_cases hd : blockValue k w z t h = boundaryBlockValue k c w z t h
      · omega
      · have hb := blockValue_le_two_of_boundaryBlockValue_ne k c u v r s
          w z t h hk hc hu hv ho hstrip hmove hd
        omega

end CastleNim.Finite
