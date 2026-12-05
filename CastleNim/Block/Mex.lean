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

theorem mexWithHeightBound_toInt (k u v r s capq capr : Int) (hk : 0 < k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k)
    (hcap : 0 ≤ capr ∧ capr < k)
    (hmex : Block.MexWithHeightBound k u v r s capq capr) :
    IntPosition.MexWithHeightBound k (u * k + r) (v * k + s) (capq * k + capr) := by
  constructor
  · intro a b hm
    let w := a / k
    let z := b / k
    let t := a % k
    let h := b % k
    have ht := remainder_bounds k a hk
    have hh := remainder_bounds k b hk
    have ea : w * k + t = a := by simpa [w, t, Int.mul_comm] using quotient_remainder_eq k a
    have eb : z * k + h = b := by simpa [z, h, Int.mul_comm] using quotient_remainder_eq k b
    rw [← ea, ← eb] at hm ⊢
    rw [infiniteGrundyFormulaInt_eq_blockValue k w z t h hk ht hh,
      infiniteGrundyFormulaInt_eq_blockValue k u v r s hk hr hs]
    exact hmex.1 w z t h ((intMove_iff_isBlockMove k u v r s w z t h hk hr hs ht hh).1 hm)
  · intro m hm0 hm
    rw [infiniteGrundyFormulaInt_eq_blockValue k u v r s hk hr hs] at hm
    obtain ⟨w, z, t, h, hmove, hwt, hzh, hval⟩ := hmex.2 m hm0 hm
    have ht := hmove.2.2.1
    have hh := hmove.2.2.2.1
    refine ⟨w * k + t, z * k + h,
      (intMove_iff_isBlockMove k u v r s w z t h hk hr hs ht hh).2 hmove, ?_, ?_⟩
    · have hw := (blockCoord_le_iff_lexLE k w capq t capr hk ht hcap).2 hwt
      have hz := (blockCoord_le_iff_lexLE k z capq h capr hk hh hcap).2 hzh
      omega
    · rw [infiniteGrundyFormulaInt_eq_blockValue k w z t h hk ht hh, hval]

theorem mexAtSourceHeight_toInt (k u v r s : Int) (hk : 0 < k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k)
    (hmex : Block.MexAtSourceHeight k u v r s)
      : IntPosition.MexWithHeightBound k (u * k + r) (v * k + s) (v * k + s) :=
  mexWithHeightBound_toInt k u v r s v s hk hr hs hs hmex

theorem mexAtWitnessCap (k u v r s : Nat) (hk : 0 < k)
    (hr : r < k) (hs : s < k) (hm : Block.MexAtSourceHeight k u v r s) :
    MexAtWitnessCap k (u * k + r, v * k + s) := by
  have hc := height_le_witnessCap k (u * k + r, v * k + s)
  apply IntPosition.MexWithHeightBound.toWitnessCap k _ _ ((v : Int) * k + s) hk
  · simp only [← Int.natCast_mul, ← Int.natCast_add]
    omega
  · simpa only [Int.natCast_add, Int.natCast_mul] using
      mexAtSourceHeight_toInt k u v r s (by omega) (by omega) (by omega) hm

end CastleNim.Block
