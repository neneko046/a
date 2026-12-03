import CastleNim.AdjacentStrip.QuotientTwo.Small
import CastleNim.Finite.Transfer
import CastleNim.Block.NonStrip.Mex

namespace CastleNim

open AdjacentStrip Block

private theorem boundary_value_gt (k s : Int) (hk : 2 ≤ k) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hcase : s=0 ∨ 4≤k) :
    s + 3 < infiniteGrundyFormulaInt k (2*k+(s+1)) (3*k+s) := by
  rw [infiniteGrundyFormulaInt_eq_blockValue k 2 3 (s+1) s (by omega) (by omega) (by omega),
    CastleNim.AdjacentStrip.QuotientTwo.block_value k (s+1) s hk (by omega) (by omega)]
  unfold CastleNim.AdjacentStrip.QuotientTwo.value CastleNim.AdjacentStrip.QuotientTwo.smallKValue
  simp only [Int.max_def]
  repeat' first | omega | split

private theorem boundary_block_missing (k s w z t h : Int) (hk : 2 ≤ k)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hcase : s=0 ∨ 4≤k) (hb : LexLE z h 3 s)
    (hm : IsBlockMove k 2 3 (s+1) s w z t h) :
    blockValue k w z t h ≠ s+3 := by
  have ht := hm.2.2.1
  have hh := hm.2.2.2.1
  unfold LexLE at hb
  rcases CastleNim.AdjacentStrip.QuotientTwo.move_values k (s+1) s w z t h hm with ⟨hz,hsh,he⟩ | ⟨hrt,he⟩ | he | ⟨htr,he⟩
  · rw [he]; unfold CastleNim.Block.IsBlockShift at hsh
    unfold quotientOneValue
    repeat' first | omega | split
  · rw [he]; simp [quotientOneValue]
    repeat' first | omega | split
  · rw [he]; omega
  · rw [he, CastleNim.AdjacentStrip.QuotientTwo.block_value k s t hk (by omega) ht]
    unfold CastleNim.AdjacentStrip.QuotientTwo.value CastleNim.AdjacentStrip.QuotientTwo.smallKValue
    simp only [Int.max_def]
    repeat' first | omega | split

private theorem boundary_move_ne (k s a b : Int) (hk : 2 ≤ k) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hcase : s=0 ∨ 4≤k) (hb : b ≤ 3*k+s) (hm : IntPosition.IsMove k (2*k+(s+1)) (3*k+s) a b) :
    infiniteGrundyFormulaInt k a b ≠ s+3 := by
  let w := a / k
  let z := b / k
  let t := a % k
  let h := b % k
  have ht := remainder_bounds k a (by omega)
  have hh := remainder_bounds k b (by omega)
  have ea : w*k+t = a := by simpa [w,t,Int.mul_comm] using quotient_remainder_eq k a
  have eb : z*k+h = b := by simpa [z,h,Int.mul_comm] using quotient_remainder_eq k b
  rw [← ea, ← eb] at hm ⊢
  rw [infiniteGrundyFormulaInt_eq_blockValue k w z t h (by omega) ht hh]
  apply boundary_block_missing k s w z t h hk hs hs' hcase
  · exact (blockCoord_le_iff_lexLE k z 3 h s (by omega) hh (by omega)).1 (by omega)
  · exact (intMove_iff_isBlockMove k 2 3 (s+1) s w z t h (by omega) (by omega) (by omega) ht hh).1 hm

theorem finite_boundary_missing_witness (k s : Nat) (hk : 2 ≤ k) (hs : s ≤ 1)
    (hcase : s=0 ∨ 4≤k) :
    ∃ p m, InsideBoard (3*k+s+1) p ∧ m < infiniteGrundyFormula k p.1 p.2 ∧
      ∀ q, IsFiniteMove k (3*k+s+1) p q → infiniteGrundyFormula k q.1 q.2 ≠ m := by
  refine ⟨(2*k+(s+1),3*k+s), s+3, ⟨by omega, by omega⟩, ?_, ?_⟩
  · have h := boundary_value_gt (k : Int) (s : Int) (by omega) (by omega) (by omega) (by omega)
    rw [infiniteGrundyFormula_eq_toNat]
    change s+3 < (infiniteGrundyFormulaInt (k : Int)
      (2*(k:Int)+((s:Int)+1)) (3*(k:Int)+(s:Int))).toNat
    omega
  · intro q hq heq
    obtain ⟨_, hm, _, hb⟩ := hq
    have h := boundary_move_ne (k : Int) (s : Int) q.1 q.2 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by simpa using (isMove_iff_intPositionIsMove k _ q).mp hm)
    rw [infiniteGrundyFormula_eq_toNat] at heq
    change (infiniteGrundyFormulaInt (k : Int) q.1 q.2).toNat = s+3 at heq
    exact h (by omega)

private theorem finite_mex_of_int_height (k N a b : Nat) (hk : 0 < k)
    (hp : InsideBoard N (a,b)) (cap : Int) (hcap : cap < N)
    (hmex : IntPosition.MexWithHeightBound k a b cap) : IsMex (IsFiniteMove k N (a,b)) (fun q => infiniteGrundyFormula k q.1 q.2)
      (infiniteGrundyFormula k a b) := by
  have hN : 0 < N := by have := hp.1; omega
  exact finite_mex_of_height_bound k N (a,b) (N-1) hp
    (IntPosition.MexWithHeightBound.toNat k a b cap (N-1) hk (by omega) hmex) (by omega)

private theorem finite_small_ordered_block (k N u v r s : Nat) (hk : 0<k)
    (hsmall : (k=1 ∧ (N=4 ∨ N=5)) ∨ (k=2 ∧ N=8) ∨ (k=3 ∧ N=11))
    (huv : u≤v) (hr : r<k) (hs : s<k) (ho : u*k+r≤v*k+s) (hb : v*k+s<N) :
    IsMex (IsFiniteMove k N (u*k+r,v*k+s)) (fun q => infiniteGrundyFormula k q.1 q.2)
      (infiniteGrundyFormula k (u*k+r) (v*k+s)) := by
  have horder : (u:Int)<v ∨ (r:Int)≤s :=
    (blockCoord_le_iff_lexLE k u v r s (by omega) (by omega) (by omega)).1 (by omega) |>.elim
      Or.inl (fun h => Or.inr h.2)
  have hp : InsideBoard N (u*k+r,v*k+s) := ⟨by omega,hb⟩
  have transfer (hm : Block.MexAtSourceHeight k u v r s) : IsMex (IsFiniteMove k N (u*k+r,v*k+s)) (fun q => infiniteGrundyFormula k q.1 q.2)
      (infiniteGrundyFormula k (u*k+r) (v*k+s)) := by
    apply finite_mex_of_int_height k N _ _ hk hp ((v:Int)*k+s) (by omega)
    simpa only [Int.natCast_add,Int.natCast_mul] using
      toInt_mex_at_source_height k u v r s (by omega) (by omega) (by omega) hm
  by_cases hstrip : 2 ≤ u ∧ v=u+1 ∧ s<r
  · have hk2 : 2≤k := by omega
    have hv : v≤3 := by
      by_cases h : v≤3
      · exact h
      · have hh := Nat.mul_le_mul_right k (show 4≤v by omega)
        omega
    have hu2 : u=2 := by omega
    have hv3 : v=3 := by omega
    subst u; subst v
    apply finite_mex_of_int_height k N _ _ hk hp (3*(k:Int)+(if (k:Int)≤3 then 1 else 2)) (by split <;> omega)
    simpa only [Int.natCast_add,Int.natCast_mul, show ((2:Nat):Int)=(2:Int) by rfl,
      show ((3:Nat):Int)=(3:Int) by rfl] using
      CastleNim.AdjacentStrip.QuotientTwo.small_boundary_int_mex k r s (by omega) (by omega) (by omega) (by omega)
  · exact transfer (CastleNim.Block.NonStrip.mex_at_source_height k u v r s (by omega) (by omega) (by omega)
      horder (by omega) (by omega) (by omega))

theorem finite_boundary_mex_of_small (k N : Nat)
    (h : (k = 1 ∧ (N = 4 ∨ N = 5)) ∨ (k = 2 ∧ N = 8) ∨ (k = 3 ∧ N = 11))
    (p : Nat × Nat) (hp : InsideBoard N p) : IsMex (IsFiniteMove k N p) (fun q => infiniteGrundyFormula k q.1 q.2)
      (infiniteGrundyFormula k p.1 p.2) := by
  have hk : 0<k := by omega
  have ordered (a b : Nat) (ho : a≤b) (hb : b<N) : IsMex (IsFiniteMove k N (a,b)) (fun q => infiniteGrundyFormula k q.1 q.2)
      (infiniteGrundyFormula k a b) := by
    have ea : a/k*k+a%k=a := by simpa only [Nat.mul_comm] using Nat.div_add_mod a k
    have eb : b/k*k+b%k=b := by simpa only [Nat.mul_comm] using Nat.div_add_mod b k
    simpa only [ea,eb] using finite_small_ordered_block k N (a/k) (b/k) (a%k) (b%k) hk h
      (Nat.div_le_div_right ho) (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) (by omega) (by omega)
  rcases p with ⟨a,b⟩
  obtain ⟨ha,hb⟩ := hp
  by_cases ho : a≤b
  · exact ordered a b ho hb
  · obtain ⟨hn,hw⟩ := ordered b a (by omega) ha
    constructor
    · intro q hq heq
      exact hn (q.2,q.1) ((isFiniteMove_swap_iff k N (a,b) q).mp hq)
        (by simpa only [infiniteGrundyFormula_comm] using heq)
    · intro m hm
      rw [infiniteGrundyFormula_comm k a b] at hm
      obtain ⟨q,hq,hv⟩ := hw m hm
      refine ⟨(q.2,q.1), (isFiniteMove_swap_iff k N (b,a) q).mp hq, ?_⟩
      exact (infiniteGrundyFormula_comm k q.2 q.1).trans hv

end CastleNim
