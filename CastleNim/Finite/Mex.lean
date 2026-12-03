import CastleNim.Formula.Bounds
import CastleNim.Finite.BlockValue
import CastleNim.Correctness.Mex
import CastleNim.Finite.Boundary
namespace CastleNim
namespace Finite
open Block

theorem boundaryValueInt_eq_boundaryBlockValue (k c u v r s : Int) (hk : 0<k)
    (hr : 0≤r ∧ r<k) (hs : 0≤s ∧ s<k) :
    boundaryValueInt k c (u*k+r) (v*k+s) = boundaryBlockValue k c u v r s := by
  obtain ⟨hu,hr'⟩ := div_mul_add_mod k u r hk hr.1 hr.2
  obtain ⟨hv,hs'⟩ := div_mul_add_mod k v s hk hs.1 hs.2
  simp only [boundaryValueInt, hu, hr', hv, hs', boundaryBlockValue, infiniteGrundyFormulaInt_eq_blockValue k u v r s hk hr hs]

theorem insideBoundary_iff (k c u r : Int) (hk : 0<k) (hc : 0≤c ∧ c<k)
    (hr : 0≤r ∧ r<k) : InsideBoundary k c u r ↔ 0≤u*k+r ∧ u*k+r≤3*k+c := by
  have hlo := blockCoord_le_iff_lexLE k 0 u 0 r hk (by omega) hr
  have hhi := blockCoord_le_iff_lexLE k u 3 r c hk hr hc
  simp only [Int.zero_mul,Int.zero_add] at hlo
  rw [hlo,hhi]
  unfold InsideBoundary LexLE
  omega

-- Transport the complete block-coordinate result to the actual move relation.
theorem boundaryValueInt_mex (k c a b : Int) (hk : 2≤k) (hc : 0≤c ∧ c≤1)
    (hcase : c=0 ∨ 4≤k) (ha : 0≤a) (hab : a≤b) (hb : b≤3*k+c) :
    (∀ x y, IntPosition.IsMove k a b x y → x≤3*k+c → y≤3*k+c →
      boundaryValueInt k c x y ≠ boundaryValueInt k c a b) ∧
    (∀ m, 0≤m → m<boundaryValueInt k c a b →
      ∃ x y, IntPosition.IsMove k a b x y ∧ x≤3*k+c ∧ y≤3*k+c ∧ boundaryValueInt k c x y=m) := by
  let u := a/k; let v := b/k; let r := a%k; let s := b%k
  have hr := remainder_bounds k a (by omega)
  have hs := remainder_bounds k b (by omega)
  have ea : u*k+r=a := by simpa [u,r,Int.mul_comm] using quotient_remainder_eq k a
  have eb : v*k+s=b := by simpa [v,s,Int.mul_comm] using quotient_remainder_eq k b
  have hsort := (blockCoord_le_iff_lexLE k u v r s (by omega) hr hs).1 (by omega)
  have huv : u≤v := by unfold LexLE at hsort; omega
  have ho : u<v ∨ r≤s := by unfold LexLE at hsort; omega
  have hu : InsideBoundary k c u r := (insideBoundary_iff k c u r (by omega) (by omega) hr).2 (by omega)
  have hv : InsideBoundary k c v s := (insideBoundary_iff k c v s (by omega) (by omega) hs).2 (by omega)
  obtain ⟨hn,hw⟩ := isMex_boundaryBlockValue k c u v r s hk hc hcase hu hv huv ho
  rw [← ea, ← eb, boundaryValueInt_eq_boundaryBlockValue k c u v r s (by omega) hr hs]
  constructor
  · intro x y hm hx hy he
    let w := x/k; let z := y/k; let t := x%k; let h := y%k
    have ht := remainder_bounds k x (by omega)
    have hh := remainder_bounds k y (by omega)
    have ex : w*k+t=x := by simpa [w,t,Int.mul_comm] using quotient_remainder_eq k x
    have ey : z*k+h=y := by simpa [z,h,Int.mul_comm] using quotient_remainder_eq k y
    obtain ⟨hx0,hy0⟩ := IntPosition.IsMove.target_nonneg _ _ _ _ _ hm
    rw [← ex,← ey] at hm he
    rw [boundaryValueInt_eq_boundaryBlockValue k c w z t h (by omega) ht hh] at he
    have hm' := (intMove_iff_isBlockMove k u v r s w z t h (by omega) hr hs ht hh).1 hm
    have hwt := (insideBoundary_iff k c w t (by omega) (by omega) ht).2 (by omega)
    have hzh := (insideBoundary_iff k c z h (by omega) (by omega) hh).2 (by omega)
    exact hn ⟨w,z,t,h,⟨hwt,hzh,hm'.2.2.2.2⟩,he⟩
  · intro m hm0 hm
    obtain ⟨w,z,t,h,hmv,he⟩ := hw m hm0 hm
    have ht : 0≤t ∧ t<k := ⟨hmv.1.2.1,hmv.1.2.2.1⟩
    have hh : 0≤h ∧ h<k := ⟨hmv.2.1.2.1,hmv.2.1.2.2.1⟩
    have hmv' := (isBoundaryBlockMove_iff k c u v r s w z t h).1 hmv
    refine ⟨w*k+t,z*k+h,(intMove_iff_isBlockMove k u v r s w z t h (by omega) hr hs ht hh).2 hmv'.1,?_,?_,?_⟩
    · exact ((insideBoundary_iff k c w t (by omega) (by omega) ht).1 hmv.1).2
    · exact ((insideBoundary_iff k c z h (by omega) (by omega) hh).1 hmv.2.1).2
    · rw [boundaryValueInt_eq_boundaryBlockValue k c w z t h (by omega) ht hh,he]

theorem isMex_boundaryValue (k c : Nat) (hk : 2≤k) (hc : c≤1)
    (hcase : c=0 ∨ 4≤k) (p : Nat × Nat) (hp : InsideBoard (3*k+1+c) p) :
    IsMex (IsFiniteMove k (3*k+1+c) p) (fun q => boundaryValue k c q.1 q.2)
      (boundaryValue k c p.1 p.2) := by
  have ordered (a b : Nat) (hab : a≤b) (hb : b<3*k+1+c) :
      IsMex (IsFiniteMove k (3*k+1+c) (a,b)) (fun q => boundaryValue k c q.1 q.2)
        (boundaryValue k c a b) := by
    obtain ⟨hn,hw⟩ := boundaryValueInt_mex k c a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    constructor
    · intro q hq he
      have h1 := boundaryValueInt_nonneg k c a b (by omega) (by omega)
      have h2 := boundaryValueInt_nonneg k c q.1 q.2 (by omega) (by omega)
      have hm := (isMove_iff_intPositionIsMove k (a,b) q).1 hq.2.1
      have hqa := hq.2.2.1
      have hqb := hq.2.2.2
      change (boundaryValueInt k c q.1 q.2).toNat = (boundaryValueInt k c a b).toNat at he
      exact hn q.1 q.2 hm (by omega) (by omega) (by omega)
    · intro m hm
      unfold boundaryValue at hm
      obtain ⟨x,y,hmove,hx,hy,he⟩ := hw m (by omega) (by omega)
      obtain ⟨hx0,hy0⟩ := IntPosition.IsMove.target_nonneg _ _ _ _ _ hmove
      have ex : (x.toNat:Int)=x := by omega
      have ey : (y.toNat:Int)=y := by omega
      refine ⟨(x.toNat,y.toNat),⟨⟨by omega,hb⟩,?_,by omega,by omega⟩,?_⟩
      · apply (isMove_iff_intPositionIsMove k (a,b) (x.toNat,y.toNat)).2
        change IntPosition.IsMove k a b (x.toNat:Int) (y.toNat:Int)
        rwa [ex,ey]
      · change (boundaryValueInt k c (x.toNat:Int) (y.toNat:Int)).toNat = m
        rw [ex,ey,he]; omega
  rcases p with ⟨a,b⟩
  obtain ⟨ha,hb⟩ := hp
  by_cases h : a≤b
  · exact ordered a b h hb
  · obtain ⟨hn,hw⟩ := ordered b a (by omega) ha
    have comm (x y : Nat) : boundaryValue k c x y = boundaryValue k c y x := by
      unfold boundaryValue; rw [boundaryValueInt_comm]
    constructor
    · intro q hq he
      exact hn (q.2,q.1) ((isFiniteMove_swap_iff k (3*k+1+c) _ _).1 hq) (by simpa only [comm] using he)
    · intro m hm
      rw [comm a b] at hm
      obtain ⟨q,hq,he⟩ := hw m hm
      exact ⟨(q.2,q.1),(isFiniteMove_swap_iff k (3*k+1+c) _ _).1 hq,(comm q.2 q.1).trans he⟩
end Finite

theorem isMex_finiteGrundyFormula (k N : Nat) (hk : 0<k) (p : Nat × Nat) (hp : InsideBoard N p) :
    IsMex (IsFiniteMove k N p) (fun q => finiteGrundyFormula k N q.1 q.2)
      (finiteGrundyFormula k N p.1 p.2) := by
  by_cases h1 : 2≤k ∧ N=3*k+1
  · simp only [finiteGrundyFormula, ite_eq_left h1]
    simpa only [h1.2,Nat.add_zero] using Finite.isMex_boundaryValue k 0 h1.1 (by omega) (by omega) p (by simpa only [h1.2,Nat.add_zero] using hp)
  · by_cases h2 : 4≤k ∧ N=3*k+2
    · simp only [finiteGrundyFormula, ite_eq_right h1, ite_eq_left h2]
      simpa only [h2.2,show 3*k+1+1=3*k+2 by omega] using Finite.isMex_boundaryValue k 1 (by omega) (by omega) (by omega) p (by simpa only [h2.2,show 3*k+1+1=3*k+2 by omega] using hp)
    · simp only [finiteGrundyFormula, ite_eq_right h1, ite_eq_right h2]
      by_cases h : N≤3*k ∨ 3*k+3≤N
      · exact finite_mex_of_witness_cap k N p hp h (mexAtWitnessCap_infiniteGrundyFormula k hk p)
      · exact finite_boundary_mex_of_small k N (by omega) p hp

end CastleNim
