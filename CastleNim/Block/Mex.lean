import CastleNim.Block.Move
import CastleNim.Block.Value
import CastleNim.Mex

namespace CastleNim.Block

def MexWithHeightBound (k u v r s capq capr : Int) : Prop :=
  (∀ w z t h, IsBlockMove k u v r s w z t h →
    blockValue k w z t h ≠ blockValue k u v r s) ∧
  (∀ m, 0 ≤ m → m < blockValue k u v r s →
    ∃ w z t h, IsBlockMove k u v r s w z t h ∧
      LexLE w t capq capr ∧ LexLE z h capq capr ∧ blockValue k w z t h = m)

def MexAtSourceHeight (k u v r s : Int) : Prop := Block.MexWithHeightBound k u v r s v s

/-- Attainable labels are invariant under quotient–remainder coordinates.
    The cap may restrict the move relation or be ignored. -/
theorem hits_iff (k u v r s capq capr m : Int) (hk : 0 < k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) (hcap : 0 ≤ capr ∧ capr < k)
    (F : Int → Int → Int) (B : Int → Int → Int → Int → Int) (bounded : Prop)
    (hvalue : ∀ w z t h, 0 ≤ t ∧ t < k → 0 ≤ h ∧ h < k → F (w*k+t) (z*k+h) = B w z t h) :
    (∃ a b, IntPosition.IsMove k (u*k+r) (v*k+s) a b ∧
      (bounded → max a b ≤ capq*k+capr) ∧ F a b = m) ↔
    (∃ w z t h, IsBlockMove k u v r s w z t h ∧
      (bounded → LexLE w t capq capr ∧ LexLE z h capq capr) ∧ B w z t h = m) := by
  constructor
  · rintro ⟨a,b,hm,hb,he⟩
    have ht := remainder_bounds k a hk
    have hh := remainder_bounds k b hk
    have ea : a/k*k+a%k = a := by simpa [Int.mul_comm] using quotient_remainder_eq k a
    have eb : b/k*k+b%k = b := by simpa [Int.mul_comm] using quotient_remainder_eq k b
    refine ⟨a/k,b/k,a%k,b%k,(intMove_iff_isBlockMove k u v r s _ _ _ _ hk hr hs ht hh).1 (by rwa [ea,eb]),?_,?_⟩
    · intro hc
      have H := hb hc
      exact ⟨(blockCoord_le_iff_lexLE k _ _ _ _ hk ht hcap).1 (by rw [ea]; omega),
        (blockCoord_le_iff_lexLE k _ _ _ _ hk hh hcap).1 (by rw [eb]; omega)⟩
    · rwa [← hvalue _ _ _ _ ht hh,ea,eb]
  · rintro ⟨w,z,t,h,hm,hb,he⟩
    have ht := hm.2.2.1; have hh := hm.2.2.2.1
    refine ⟨w*k+t,z*k+h,(intMove_iff_isBlockMove k u v r s w z t h hk hr hs ht hh).2 hm,?_,by rwa [hvalue w z t h ht hh]⟩
    · intro hc
      obtain ⟨hw,hz⟩ := hb hc
      have hw' := (blockCoord_le_iff_lexLE k w capq t capr hk ht hcap).2 hw
      have hz' := (blockCoord_le_iff_lexLE k z capq h capr hk hh hcap).2 hz
      omega

theorem toInt_mex_with_height_bound (k u v r s capq capr : Int) (hk : 0 < k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k)
    (hcap : 0 ≤ capr ∧ capr < k)
    (hmex : Block.MexWithHeightBound k u v r s capq capr) :
    IntPosition.MexWithHeightBound k (u*k+r) (v*k+s) (capq*k+capr) := by
  have H m bounded := hits_iff k u v r s capq capr m hk hr hs hcap
    (infiniteGrundyFormulaInt k) (blockValue k) bounded
    (fun w z t h => infiniteGrundyFormulaInt_eq_blockValue k w z t h hk)
  have he := infiniteGrundyFormulaInt_eq_blockValue k u v r s hk hr hs
  constructor
  · intro a b hm hv
    obtain ⟨w,z,t,h,hmv,_,hv'⟩ := (H _ False).1 ⟨a,b,hm,fun h => False.elim h,hv.trans he⟩
    exact hmex.1 w z t h hmv hv'
  · intro m hm0 hm
    rw [he] at hm
    obtain ⟨w,z,t,h,hmv,hw,hz,hv⟩ := hmex.2 m hm0 hm
    obtain ⟨a,b,ha,hb,hv'⟩ := (H m True).2 ⟨w,z,t,h,hmv,fun _ => ⟨hw,hz⟩,hv⟩
    exact ⟨a,b,ha,hb trivial,hv'⟩

theorem toInt_mex_at_source_height (k u v r s : Int) (hk : 0 < k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k)
    (hmex : Block.MexAtSourceHeight k u v r s) : IntPosition.MexWithHeightBound k (u*k+r) (v*k+s) (v*k+s) :=
  toInt_mex_with_height_bound k u v r s v s hk hr hs hs hmex

theorem mex_at_witness_cap (k u v r s : Nat) (hk : 0 < k)
    (hr : r < k) (hs : s < k) (hm : Block.MexAtSourceHeight k u v r s) :
    MexAtWitnessCap k (u*k+r,v*k+s) := by
  have hc := height_le_witnessCap k (u*k+r,v*k+s)
  apply IntPosition.MexWithHeightBound.toWitnessCap k _ _ ((v:Int)*k+s) hk
  · simp only [← Int.natCast_mul, ← Int.natCast_add]
    omega
  · simpa only [Int.natCast_add, Int.natCast_mul] using
      toInt_mex_at_source_height k u v r s (by omega) (by omega) (by omega) hm

end CastleNim.Block
