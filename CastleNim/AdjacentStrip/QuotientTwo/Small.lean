import CastleNim.AdjacentStrip.QuotientTwo.Move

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
