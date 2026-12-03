import CastleNim.AdjacentStrip.QuotientTwo.Move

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
