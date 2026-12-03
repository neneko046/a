import CastleNim.AdjacentStrip.QuotientTwo.Small
import CastleNim.Finite.Transfer
import CastleNim.Block.NonStrip.Mex

namespace CastleNim

open AdjacentStrip Block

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
