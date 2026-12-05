import CastleNim.Formula
import CastleNim.Arithmetic
import CastleNim.Block.Value
import CastleNim.Block.Mex

namespace CastleNim.Strip.Initial

-- The initial layer can be evaluated directly, without the old transient case framework.
theorem stripOffset_two (k r s : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    stripOffset k 2 r s = if s ≤ 4 then max (r - 3) (s + 1) else s - 4 := by
  unfold stripOffset layerOffset Stationary.onRepresentatives
  dsimp only
  rw [ite_eq_right (show ¬ k ≤ 4 by omega),
    emod_negative (k + 2) (2 - s - 3) (by omega) (by omega),
    emod_negative (k + 2) (2 - r - 4) (by omega) (by omega)]
  rw [show min (2 - s - 3 + (k + 2)) (2 - r - 4 + (k + 2)) = 2 - r - 4 + (k + 2) by omega,
    show max (2 - s - 3 + (k + 2)) (2 - r - 4 + (k + 2)) = 2 - s - 3 + (k + 2) by omega]
  unfold Chord.orderedChordOffset Chord.layerBandOffset stripBaseOffset
  simp (disch := omega) only [ite_eq_left]
  repeat' first | omega | split


def value (r s : Int) : Int :=
  if s ≤ 4 then max (s + 5) (r + 1) else s

private theorem infiniteGrundyFormulaInt_boundary (k r s : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    infiniteGrundyFormulaInt k (2 * k + r) (3 * k + s) = value r s := by
  rw [Block.infiniteGrundyFormulaInt_eq_blockValue k 2 3 r s (by omega) (by omega) (by omega)]
  simp [Block.blockValue, orderedBlockValue, adjacentStripValue, hrs]
  rw [CastleNim.Strip.Initial.stripOffset_two k r s hk hs hrs hrk]
  unfold value
  repeat' first | omega | split

open Block

theorem blockValue_quotient_two_of_five_le (k r s : Int) (hk : 5 ≤ k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) :
    blockValue k 2 3 r s = if s < r then value r s else 1 := by
  by_cases h : s < r
  · rw [ite_eq_left h, ← infiniteGrundyFormulaInt_eq_blockValue k 2 3 r s (by omega) hr hs]
    exact infiniteGrundyFormulaInt_boundary k r s hk hs.1 h hr.2
  · simp [blockValue, orderedBlockValue, h, quotientParity]

def smallWidthValue (k r s : Int) : Int :=
  if r ≤ s then 1 else
  if k = 2 then 4 else if k = 3 then (if s = 1 then 6 else 4)
  else if s = 0 then 5 else if s = 1 then 7 else 6

theorem blockValue_eq_smallWidthValue (k r s : Int) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) :
    blockValue k 2 3 r s = smallWidthValue k r s := by
  by_cases h : r ≤ s
  · simp [blockValue, orderedBlockValue, quotientParity, smallWidthValue, h, show ¬ s < r by omega]
  · have hc : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hc with rfl | rfl | rfl <;>
      simp [blockValue, orderedBlockValue, adjacentStripValue, smallWidthValue, stripOffset,
        layerOffset, Stationary.onRepresentatives, smallLayerOffset, h, show s < r by omega] <;>
      (repeat' first | omega | split)

theorem blockValue_quotient_two (k r s : Int) (hk : 2 ≤ k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) :
    blockValue k 2 3 r s =
      if k ≤ 4 then smallWidthValue k r s else
        if s < r then value r s else 1 := by
  by_cases h : k ≤ 4
  · rw [ite_eq_left h, blockValue_eq_smallWidthValue k r s hk h hr hs]
  · rw [ite_eq_right h, blockValue_quotient_two_of_five_le k r s (by omega) hr hs]

open Block

theorem move_values (k r s w z t h : Int)
    (hm : IsBlockMove k 2 3 r s w z t h) :
    ((z = 2 ∨ z = 3 ∨ z = 4) ∧ CastleNim.Block.IsBlockShift 3 s z h ∧
      blockValue k w z t h = quotientOneValue k z r h) ∨
    (r ≤ t ∧ blockValue k w z t h = quotientOneValue k 2 t s) ∨
    blockValue k w z t h = 0 ∨
    (t < r ∧ blockValue k w z t h = blockValue k 2 3 s t) := by
  obtain ⟨_, _, _, _, hm⟩ := hm
  rcases hm with ⟨hw, ht, hsh⟩ | ⟨hz, hh, hsh⟩
  · subst w; subst t
    have hz' : z = 2 ∨ z = 3 ∨ z = 4 := by unfold CastleNim.Block.IsBlockShift at hsh; omega
    exact Or.inl ⟨hz', hsh, blockValue_quotientOne k z r h (by omega)⟩
  · subst z; subst h
    unfold CastleNim.Block.IsBlockShift at hsh
    rcases hsh with ⟨hw, hrt⟩ | hw | ⟨hw, htr⟩
    · subst w; exact Or.inr (Or.inl ⟨hrt, blockValue_quotientOne k 2 t s (by omega)⟩)
    · subst w; exact Or.inr (Or.inr (Or.inl rfl))
    · subst w; exact Or.inr (Or.inr (Or.inr ⟨htr, rfl⟩))

theorem no_hit (k r s w z t h : Int) (hk : 2 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hm : IsBlockMove k 2 3 r s w z t h) :
    blockValue k w z t h ≠ blockValue k 2 3 r s := by
  rw [blockValue_quotient_two k r s hk (by omega) (by omega)]
  have ht := hm.2.2.1
  have hh := hm.2.2.2.1
  rcases move_values k r s w z t h hm with ⟨hz, hsh, he⟩ | ⟨hrt, he⟩ | he | ⟨htr, he⟩
  · rw [he]; unfold CastleNim.Block.IsBlockShift at hsh
    rcases hz with rfl | rfl | rfl <;> by_cases hk4 : k ≤ 4 <;>
      simp [quotientOneValue, value, smallWidthValue, hk4, hrs, show ¬ r ≤ s by omega,
        Int.max_def] <;>
      (repeat' first | omega | split)
  · rw [he]; by_cases hk4 : k ≤ 4 <;>
      simp [quotientOneValue, value, smallWidthValue, hk4, hrs, show ¬ r ≤ s by omega,
        Int.max_def] <;>
      (repeat' first | omega | split)
  · rw [he]; by_cases hk4 : k ≤ 4 <;>
      simp [value, smallWidthValue, hk4, hrs, show ¬ r ≤ s by omega, Int.max_def] <;>
      (repeat' first | omega | split)
  · rw [he, blockValue_quotient_two k s t hk (by omega) ht]
    by_cases hk4 : k ≤ 4 <;>
      simp [value, smallWidthValue, hk4, hrs, show ¬ r ≤ s by omega, Int.max_def] <;>
      (repeat' first | omega | split)

theorem low_witness (k r s cap m : Int) (hs : 0 ≤ s)
    (hrs : s < r) (hrk : r < k) (hsc : s ≤ cap)
    (hck : cap < k) (hm0 : 0 ≤ m) (hm4 : m ≤ 4)
    (hmc : m ≤ cap + 2) (hfour : m = 4 → 4 ≤ k) :
    ∃ w z t h, IsBlockMove k 2 3 r s w z t h ∧
      LexLE w t 3 cap ∧ LexLE z h 3 cap ∧ blockValue k w z t h = m := by
  by_cases hz : m = 0
  · refine ⟨2, 2, 0, s, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
      | (unfold LexLE; omega)
      | skip
    change (0 : Int) = m; omega
  by_cases ho : m = 1
  · refine ⟨3, 2, s, s, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
      | (unfold LexLE; omega)
      | skip
    change blockValue k 2 3 s s = m
    simp [blockValue, orderedBlockValue, quotientParity, ho]
  · refine ⟨1, 3, r, m - 2, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
      | (unfold LexLE; omega)
      | skip
    rw [blockValue_quotientOne k 3 r (m - 2) (by omega)]
    simp [quotientOneValue]
    repeat' first | omega | split

open Block

/-- One inverse witness rule for all initial-layer widths. -/
private theorem initial_witness (k r s m : Int) (hk : 2 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) (hm0 : 0 ≤ m)
    (hm : m < blockValue k 2 3 r s) :
    ∃ w z t h, IsBlockMove k 2 3 r s w z t h ∧
      LexLE w t 3 (max s (if k ≤ 3 then 1 else 2)) ∧
      LexLE z h 3 (max s (if k ≤ 3 then 1 else 2)) ∧ blockValue k w z t h = m := by
  have hc : s ≤ max s (if k ≤ 3 then 1 else 2) := Int.le_max_left _ _
  have hcap : max s (if k ≤ 3 then 1 else 2) < k := by split <;> omega
  rw [blockValue_quotient_two k r s hk (by omega) (by omega), ite_eq_left hrs] at hm
  by_cases hl : m ≤ 3 ∨ (m = 4 ∧ 4 ≤ k)
  · exact low_witness k r s _ m hs hrs hrk hc hcap hm0 (by omega)
      (by split <;> omega) (by omega)
  by_cases h12 : (k ≤ 4 ∧ m = k + 2) ∨ (5 ≤ k ∧ s ≤ 4 ∧ s + 5 ≤ m)
  · let t := if k ≤ 4 then 1 else m - 1
    have ht : s ≤ t ∧ t < r := by
      dsimp [t]; unfold value smallWidthValue at hm
      repeat' first | omega | split | split at hm
    refine ⟨1, 2, r, t, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
      | (unfold LexLE; omega)
      | skip
    rw [blockValue_quotientOne k 2 r t (by omega)]
    dsimp [t]; unfold quotientOneValue value smallWidthValue at *
    simp only [Int.reduceEq, ite_true, ite_false]
    repeat' first | omega | split | split at hm
  · let t := if k ≤ 4 then 0 else if s ≤ 4 then m - 5 else m
    have ht : 0 ≤ t ∧ t < s := by
      dsimp [t]; unfold value smallWidthValue at hm
      repeat' first | omega | split | split at hm
    refine ⟨3, 2, t, s, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
      | (unfold LexLE; omega)
      | skip
    change blockValue k 2 3 s t = m
    rw [blockValue_quotient_two k s t hk (by omega) (by omega), ite_eq_left ht.2]
    dsimp [t]; unfold value smallWidthValue at hm ⊢
    repeat' first | omega | split | split at hm

theorem mexWithHeightBound_of_le_four (k r s : Int) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < r) :
    Block.MexWithHeightBound k 2 3 r s 3 ((if k ≤ 3 then 1 else 2)) := by
  refine ⟨fun w z t h hm => no_hit k r s w z t h hk hs.1 hs.2 hr.2 hm, ?_⟩
  intro m hm0 hm
  have hcap : max s (if k ≤ 3 then 1 else 2) = (if k ≤ 3 then 1 else 2) := by split <;> omega
  simpa only [hcap] using initial_witness k r s m hk hs.1 hs.2 hr.2 hm0 hm

theorem small_boundary_int_mex (k r s : Int) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < r) :
    IntPosition.MexWithHeightBound k (2 * k + r) (3 * k + s) (3 * k + (if k ≤ 3 then 1 else 2)) :=
  mexWithHeightBound_toInt k 2 3 r s 3 ((if k ≤ 3 then 1 else 2)) (by omega) hr
    (by omega) (by split <;> omega)
    (mexWithHeightBound_of_le_four k r s hk hk4 hr hs)

theorem mexAtWitnessCap_of_le_four (k r s : Nat) (hk : 0 < k) (hk4 : k ≤ 4)
    (hrs : s < r) (hrk : r < k) : MexAtWitnessCap k (2 * k + r, 3 * k + s) := by
  apply IntPosition.MexWithHeightBound.toWitnessCap k _ _ (3 * (k : Int) + (if (k
    : Int) ≤ 3 then 1 else 2)) hk
  · unfold witnessCap
    simp only [Nat.max_eq_right (show 2 * k + r ≤ 3 * k + s by omega), ite_eq_right (show ¬ (k ≤ 1 ∨
      3 * k + s < 3 * k) by omega)]
    by_cases h3 : k ≤ 3
    · simp only [ite_eq_left h3, ite_eq_left (show (k : Int) ≤ 3 by omega)]
      omega
    · simp only [ite_eq_right h3, ite_eq_right (show ¬ (k : Int) ≤ 3 by omega)]
      omega
  · simpa only [Int.natCast_add, Int.natCast_mul, show ((2 : Nat) : Int) = (2 : Int) by rfl,
      show ((3 : Nat) : Int) = (3 : Int) by rfl] using
      small_boundary_int_mex k r s (by omega) (by omega) (by omega) (by omega)

open Block

theorem mexWithHeightBound (k r s : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    Block.MexWithHeightBound k 2 3 r s 3 (max s 2) := by
  refine ⟨fun w z t h hm => no_hit k r s w z t h (by omega) hs hrs hrk hm, ?_⟩
  intro m hm0 hm
  simpa only [ite_eq_right (show ¬ k ≤ 3 by omega)] using
    initial_witness k r s m (by omega) hs hrs hrk hm0 hm

theorem mexAtWitnessCap (k r s : Nat) (hk : 5 ≤ k)
    (hrs : s < r) (hrk : r < k) :
    MexAtWitnessCap k (2 * k + r, 2 * k + k + s) := by
  have hh := mexWithHeightBound_toInt (k : Int) 2 3 r s 3 (max (s : Int) 2)
    (by omega) (by omega) (by omega) (by omega)
    (mexWithHeightBound k r s (by omega) (by omega) (by omega) (by omega))
  have hcap : 3 * (k : Int) + max (s : Int) 2 = max (3 * (k : Int) + s) (3 * (k : Int) + 2) := by
    rw [Int.max_def, Int.max_def]; split <;> split <;> omega
  rw [hcap] at hh
  have ho : 2 * k + r ≤ 2 * k + k + s := by omega
  have hc : witnessCap k (2 * k + r, 2 * k + k + s) = max (2 * k + k + s) (3 * k + 2) := by
    unfold witnessCap
    simp only [Nat.max_eq_right ho, ite_eq_right (show ¬ (k ≤ 1 ∨ 2 * k + k + s < 3 * k) by omega),
      ite_eq_right (show ¬ k ≤ 3 by omega)]
  apply IntPosition.MexWithHeightBound.toWitnessCap k _ _
    (max (3 * (k : Int) + s) (3 * (k : Int) + 2)) (by omega)
  · rw [hc]
    have h1 := Nat.le_max_left (2 * k + k + s) (3 * k + 2)
    have h2 := Nat.le_max_right (2 * k + k + s) (3 * k + 2)
    omega
  · simpa only [Int.natCast_add, Int.natCast_mul,
      show ((2 : Nat) : Int) = (2 : Int) by rfl, show ((3 : Nat) : Int) = (3 : Int) by rfl,
      show ∀ x : Int, 2 * x + x = 3 * x from fun x => by omega] using hh

end CastleNim.Strip.Initial
