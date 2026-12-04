import CastleNim.Formula
import CastleNim.Arithmetic
import CastleNim.Block.Value
import CastleNim.Block.Mex

namespace CastleNim.AdjacentStrip.Early

-- The initial layer can be evaluated directly, without the old transient case framework.
theorem stripOffset_quotient_two (k r s : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    stripOffset k 2 r s = if s ≤ 4 then max (r-3) (s+1) else s-4 := by
  rw [stripOffset_eq_normalized]
  unfold normalizeStrip
  dsimp only
  rw [emod_negative (k+2) (2-s-3) (by omega) (by omega)]
  rw [ite_eq_right (show ¬ 2-s-3+(k+2)<r-s+1 by omega)]
  simp (disch := omega) only [stripOffsetFromNormalized, ite_eq_right,
    stripPositiveOffset, positiveStripOffset, ite_eq_left, stripBaseOffset]
  repeat' first | omega | split

end CastleNim.AdjacentStrip.Early

namespace CastleNim.AdjacentStrip.QuotientTwo

def value (r s : Int) : Int :=
  if s ≤ 4 then max (s+5) (r+1) else s

private theorem infiniteGrundyFormulaInt_boundary (k r s : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    infiniteGrundyFormulaInt k (2*k+r) (3*k+s) = value r s := by
  rw [Block.infiniteGrundyFormulaInt_eq_blockValue k 2 3 r s (by omega) (by omega) (by omega)]
  simp [Block.blockValue, orderedBlockValue, adjacentStripValue, hrs]
  rw [CastleNim.AdjacentStrip.Early.stripOffset_quotient_two k r s hk hs hrs hrk]
  unfold value
  repeat' first | omega | split

open Block

theorem boundary_block_value (k r s : Int) (hk : 5 ≤ k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) :
    blockValue k 2 3 r s = if s < r then value r s else 1 := by
  by_cases h : s < r
  · rw [ite_eq_left h, ← infiniteGrundyFormulaInt_eq_blockValue k 2 3 r s (by omega) hr hs]
    exact infiniteGrundyFormulaInt_boundary k r s hk hs.1 h hr.2
  · simp [blockValue, orderedBlockValue, h, quotientParity]

def smallKValue (k r s : Int) : Int :=
  if r ≤ s then 1 else
  if k = 2 then 4 else if k = 3 then (if s = 1 then 6 else 4)
  else if s = 0 then 5 else if s = 1 then 7 else 6

theorem small_boundary_value (k r s : Int) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) :
    blockValue k 2 3 r s = smallKValue k r s := by
  by_cases h : r ≤ s
  · simp [blockValue, orderedBlockValue, quotientParity, smallKValue, h, show ¬ s < r by omega]
  · have hc : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hc with rfl | rfl | rfl <;>
      simp [blockValue, orderedBlockValue, adjacentStripValue, smallKValue, stripOffset_eq_normalized, normalizeStrip, stripOffsetFromNormalized, stripPositiveOffset, positiveStripOffset, ridgeOffset, stripBaseOffset, h, show s < r by omega] <;>
      (repeat' first | omega | split)

theorem block_value (k r s : Int) (hk : 2 ≤ k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) :
    blockValue k 2 3 r s =
      if k ≤ 4 then smallKValue k r s else
        if s < r then value r s else 1 := by
  by_cases h : k ≤ 4
  · rw [ite_eq_left h, small_boundary_value k r s hk h hr hs]
  · rw [ite_eq_right h, boundary_block_value k r s (by omega) hr hs]

end CastleNim.AdjacentStrip.QuotientTwo

namespace CastleNim.AdjacentStrip.QuotientTwo
open Block

theorem move_values (k r s w z t h : Int)
    (hm : IsBlockMove k 2 3 r s w z t h) :
    ((z=2 ∨ z=3 ∨ z=4) ∧ CastleNim.Block.IsBlockShift 3 s z h ∧
      blockValue k w z t h = quotientOneValue k z r h) ∨
    (r ≤ t ∧ blockValue k w z t h = quotientOneValue k 2 t s) ∨
    blockValue k w z t h = 0 ∨
    (t < r ∧ blockValue k w z t h = blockValue k 2 3 s t) := by
  obtain ⟨_,_,_,_,hm⟩ := hm
  rcases hm with ⟨hw,ht,hsh⟩ | ⟨hz,hh,hsh⟩
  · subst w; subst t
    have hz' : z=2 ∨ z=3 ∨ z=4 := by unfold CastleNim.Block.IsBlockShift at hsh; omega
    exact Or.inl ⟨hz',hsh,blockValue_quotientOne k z r h (by omega)⟩
  · subst z; subst h
    unfold CastleNim.Block.IsBlockShift at hsh
    rcases hsh with ⟨hw,hrt⟩ | hw | ⟨hw,htr⟩
    · subst w; exact Or.inr (Or.inl ⟨hrt,blockValue_quotientOne k 2 t s (by omega)⟩)
    · subst w; exact Or.inr (Or.inr (Or.inl rfl))
    · subst w; exact Or.inr (Or.inr (Or.inr ⟨htr,rfl⟩))

theorem no_hit (k r s w z t h : Int) (hk : 2 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hm : IsBlockMove k 2 3 r s w z t h) :
    blockValue k w z t h ≠ blockValue k 2 3 r s := by
  rw [block_value k r s hk (by omega) (by omega)]
  have ht := hm.2.2.1
  have hh := hm.2.2.2.1
  rcases move_values k r s w z t h hm with ⟨hz,hsh,he⟩ | ⟨hrt,he⟩ | he | ⟨htr,he⟩
  · rw [he]; unfold CastleNim.Block.IsBlockShift at hsh
    rcases hz with rfl | rfl | rfl <;> by_cases hk4 : k ≤ 4 <;>
      simp [quotientOneValue, value, smallKValue, hk4, hrs, show ¬ r ≤ s by omega, Int.max_def] <;>
      (repeat' first | omega | split)
  · rw [he]; by_cases hk4 : k ≤ 4 <;>
      simp [quotientOneValue, value, smallKValue, hk4, hrs, show ¬ r ≤ s by omega, Int.max_def] <;>
      (repeat' first | omega | split)
  · rw [he]; by_cases hk4 : k ≤ 4 <;>
      simp [value, smallKValue, hk4, hrs, show ¬ r ≤ s by omega, Int.max_def] <;>
      (repeat' first | omega | split)
  · rw [he, block_value k s t hk (by omega) ht]
    by_cases hk4 : k ≤ 4 <;>
      simp [value, smallKValue, hk4, hrs, show ¬ r ≤ s by omega, Int.max_def] <;>
      (repeat' first | omega | split)

theorem low_witness (k r s cap m : Int) (hs : 0 ≤ s)
    (hrs : s < r) (hrk : r < k) (hsc : s ≤ cap)
    (hck : cap < k) (hm0 : 0 ≤ m) (hm4 : m ≤ 4)
    (hmc : m ≤ cap+2) (hfour : m=4 → 4 ≤ k) :
    ∃ w z t h, IsBlockMove k 2 3 r s w z t h ∧
      LexLE w t 3 cap ∧ LexLE z h 3 cap ∧ blockValue k w z t h = m := by
  by_cases hz : m=0
  · refine ⟨2,2,0,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
    change (0:Int)=m; omega
  by_cases ho : m=1
  · refine ⟨3,2,s,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
    change blockValue k 2 3 s s=m
    simp [blockValue, orderedBlockValue, quotientParity, ho]
  · refine ⟨1,3,r,m-2,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
    rw [blockValue_quotientOne k 3 r (m-2) (by omega)]
    simp [quotientOneValue]
    repeat' first | omega | split

end CastleNim.AdjacentStrip.QuotientTwo

namespace CastleNim.AdjacentStrip.QuotientTwo
open Block

theorem mex_with_height_bound_small (k r s : Int) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < r) :
    Block.MexWithHeightBound k 2 3 r s 3 ((if k≤3 then 1 else 2)) := by
  refine ⟨fun w z t h hm => no_hit k r s w z t h hk hs.1 hs.2 hr.2 hm, ?_⟩
  intro m hm0 hm
  rw [small_boundary_value k r s hk hk4 hr (by omega)] at hm
  have hs2 : s ≤ (if k≤3 then 1 else 2) := by split <;> omega
  by_cases hlow : m≤3 ∨ (m=4 ∧ k=4)
  · exact low_witness k r s (if k≤3 then 1 else 2) m hs.1 hs.2 hr.2 hs2
      (by split <;> omega) hm0 (by omega) (by split <;> omega) (by omega)
  by_cases hlast : m=k+2
  · have hh : s=1 := by
      unfold smallKValue at hm
      repeat' first | omega | split at hm
    refine ⟨1,2,r,1,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
    rw [blockValue_quotientOne k 2 r 1 (by omega)]
    simp [quotientOneValue, show 1 < r by omega] <;> omega
  · have hs1 : 0 < s := by
      unfold smallKValue at hm
      repeat' first | omega | split at hm
    refine ⟨3,2,0,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
    change blockValue k 2 3 s 0=m
    rw [small_boundary_value k s 0 hk hk4 (by omega) (by omega)]
    simp [smallKValue, show ¬ s ≤ 0 by omega]
    unfold smallKValue at hm
    repeat' first | omega | split | split at hm

theorem small_boundary_int_mex (k r s : Int) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < r) :
    IntPosition.MexWithHeightBound k (2*k+r) (3*k+s) (3*k+(if k≤3 then 1 else 2)) :=
  toInt_mex_with_height_bound k 2 3 r s 3 ((if k≤3 then 1 else 2)) (by omega) hr (by omega) (by split <;> omega)
    (mex_with_height_bound_small k r s hk hk4 hr hs)

theorem mex_at_witness_cap_small (k r s : Nat) (hk : 0 < k) (hk4 : k ≤ 4)
    (hrs : s < r) (hrk : r < k) : MexAtWitnessCap k (2*k+r,3*k+s) := by
  apply IntPosition.MexWithHeightBound.toWitnessCap k _ _ (3*(k:Int)+(if (k:Int)≤3 then 1 else 2)) hk
  · unfold witnessCap
    simp only [Nat.max_eq_right (show 2*k+r ≤ 3*k+s by omega), ite_eq_right (show ¬ 3*k+s < 3*k by omega)]
    split <;> omega
  · simpa only [Int.natCast_add, Int.natCast_mul, show ((2:Nat):Int) = (2:Int) by rfl,
      show ((3:Nat):Int) = (3:Int) by rfl] using
      small_boundary_int_mex k r s (by omega) (by omega) (by omega) (by omega)

end CastleNim.AdjacentStrip.QuotientTwo

namespace CastleNim.AdjacentStrip.QuotientTwo
open Block

private theorem boundary_block_witness (k r s m : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k)
    (hm0 : 0 ≤ m) (hm : m < blockValue k 2 3 r s) :
    ∃ w z t h, IsBlockMove k 2 3 r s w z t h ∧
      LexLE w t 3 (max s 2) ∧ LexLE z h 3 (max s 2) ∧ blockValue k w z t h = m := by
  rw [boundary_block_value k r s hk (by omega) (by omega), ite_eq_left hrs] at hm
  have hcap0 := Int.le_max_left s 2
  have hcap2 := Int.le_max_right s 2
  by_cases hsmall : m ≤ 4
  · exact low_witness k r s (max s 2) m hs hrs hrk hcap0
      (by omega) hm0 hsmall (by omega) (by omega)
  by_cases hs4 : s ≤ 4
  · by_cases hml : m < s+5
    · refine ⟨3,2,m-5,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      change blockValue k 2 3 s (m-5)=m
      rw [boundary_block_value k s (m-5) hk (by omega) (by omega), ite_eq_left (by omega)]
      unfold value
      simp only [Int.max_def]
      repeat' first | omega | split
    · have hmr : m < r+1 := by
        unfold value at hm
        rw [ite_eq_left hs4, Int.max_def] at hm
        split at hm <;> omega
      refine ⟨1,2,r,m-1,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      rw [blockValue_quotientOne k 2 r (m-1) (by omega)]
      simp only [quotientOneValue, Int.reduceEq, ite_true, ite_false]
      repeat' first | omega | split
  · have hms : m<s := by simpa [value, hs4] using hm
    refine ⟨3,2,m,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
    change blockValue k 2 3 s m=m
    rw [boundary_block_value k s m hk (by omega) (by omega), ite_eq_left hms]
    simp [value, show ¬ m ≤ 4 by omega]

theorem mex_with_height_bound (k r s : Int) (hk : 5 ≤ k)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) :
    Block.MexWithHeightBound k 2 3 r s 3 (max s 2) :=
  ⟨fun w z t h hm => no_hit k r s w z t h (by omega) hs hrs hrk hm,
    fun m hm0 hm => boundary_block_witness k r s m hk hs hrs hrk hm0 hm⟩

theorem mex_at_witness_cap (k r s : Nat) (hk : 5 ≤ k)
    (hrs : s < r) (hrk : r < k) :
    MexAtWitnessCap k (2*k+r,2*k+k+s) := by
  have hh := toInt_mex_with_height_bound (k : Int) 2 3 r s 3 (max (s : Int) 2)
    (by omega) (by omega) (by omega) (by omega)
    (mex_with_height_bound k r s (by omega) (by omega) (by omega) (by omega))
  have hcap : 3*(k : Int)+max (s : Int) 2 = max (3*(k : Int)+s) (3*(k : Int)+2) := by
    rw [Int.max_def, Int.max_def]; split <;> split <;> omega
  rw [hcap] at hh
  have ho : 2*k+r ≤ 2*k+k+s := by omega
  have hc : witnessCap k (2*k+r,2*k+k+s) = max (2*k+k+s) (3*k+2) := by
    unfold witnessCap
    simp only [Nat.max_eq_right ho, ite_eq_right (show ¬ 2*k+k+s < 3*k by omega)]
  apply IntPosition.MexWithHeightBound.toWitnessCap k _ _
    (max (3*(k : Int)+s) (3*(k : Int)+2)) (by omega)
  · rw [hc]
    have h1 := Nat.le_max_left (2*k+k+s) (3*k+2)
    have h2 := Nat.le_max_right (2*k+k+s) (3*k+2)
    omega
  · simpa only [Int.natCast_add, Int.natCast_mul,
      show ((2:Nat):Int)=(2:Int) by rfl, show ((3:Nat):Int)=(3:Int) by rfl,
      show ∀ x : Int, 2*x+x = 3*x from fun x => by omega] using hh

end CastleNim.AdjacentStrip.QuotientTwo
