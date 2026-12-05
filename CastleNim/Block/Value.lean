import CastleNim.Formula
import CastleNim.Block.Coordinates

namespace CastleNim.Block

def blockValue (k u v r s : Int) : Int :=
  if u ≤ v then orderedBlockValue k u v r s else orderedBlockValue k v u s r

theorem blockValue_quotientOne (k v r s : Int) (hv : 1 ≤ v) :
    blockValue k 1 v r s = quotientOneValue k v r s := by
  simp [blockValue, orderedBlockValue, show (1 : Int) ≤ v by omega]

theorem blockValue_quotientZero (k v r s : Int) (hv : 0 ≤ v) :
    blockValue k 0 v r s = if v = 1 ∧ s < r then s + 2 else v % 2 := by
  simp [blockValue, orderedBlockValue, hv, adjacentStripValue, quotientParity]

theorem blockValue_eq_quotientParity (k u v r s : Int) (hu : 2 ≤ u) (huv : u ≤ v)
    (hd : ¬ (v = u + 1 ∧ s < r)) : blockValue k u v r s = quotientParity u v := by
  simp [blockValue, orderedBlockValue, huv, show u ≠ 1 by omega, hd]

private theorem infiniteGrundyFormulaInt_eq_orderedBlockValue (k u v r s : Int) (hk : 0 < k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) (h : LexLE u r v s) :
    infiniteGrundyFormulaInt k (u * k + r) (v * k + s) = orderedBlockValue k u v r s := by
  have hle := (blockCoord_le_iff_lexLE k u v r s hk hr hs).2 h
  obtain ⟨hu, hr'⟩ := div_mul_add_mod k u r hk hr.1 hr.2
  obtain ⟨hv, hs'⟩ := div_mul_add_mod k v s hk hs.1 hs.2
  simp only [infiniteGrundyFormulaInt, Int.min_eq_left hle,
    Int.max_eq_right hle, hu, hv, hr', hs', orderedBlockValue]

theorem infiniteGrundyFormulaInt_eq_blockValue (k u v r s : Int) (hk : 0 < k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) :
    infiniteGrundyFormulaInt k (u * k + r) (v * k + s) = blockValue k u v r s := by
  rcases Int.lt_trichotomy u v with h | h | h
  · simp only [blockValue, ite_eq_left (by omega : u ≤ v)]
    exact infiniteGrundyFormulaInt_eq_orderedBlockValue k u v r s hk hr hs (Or.inl h)
  · subst v
    simp only [blockValue, ite_eq_left (by omega : u ≤ u)]
    by_cases h' : r ≤ s
    · exact infiniteGrundyFormulaInt_eq_orderedBlockValue k u u r s hk hr hs (Or.inr ⟨rfl, h'⟩)
    · rw [infiniteGrundyFormulaInt_comm,
        infiniteGrundyFormulaInt_eq_orderedBlockValue k u u s r hk hs hr (Or.inr ⟨rfl, by omega⟩)]
      by_cases hu : u = 1
      · subst u; simp [orderedBlockValue, quotientOneValue, Int.max_comm]
      · simp [orderedBlockValue, hu, show u ≠ u + 1 by omega]
  · simp only [blockValue, ite_eq_right (by omega : ¬ u ≤ v)]
    rw [infiniteGrundyFormulaInt_comm]
    exact infiniteGrundyFormulaInt_eq_orderedBlockValue k v u s r hk hs hr (Or.inl h)

end CastleNim.Block
