import CastleNim.Mex.Position
import CastleNim.Formula.Bounds

namespace CastleNim

def IntPosition.MexWithHeightBound (k a b cap : Int) : Prop :=
  (∀ c d, IntPosition.IsMove k a b c d → infiniteGrundyFormulaInt k c d ≠ infiniteGrundyFormulaInt k a b) ∧
  (∀ m, 0 ≤ m → m < infiniteGrundyFormulaInt k a b →
    ∃ c d, IntPosition.IsMove k a b c d ∧ max c d ≤ cap ∧ infiniteGrundyFormulaInt k c d = m)

theorem nat_no_hit_of_int (k x y : Nat) (hk : 0 < k)
    (hnohit : ∀ a b : Int, IntPosition.IsMove k x y a b →
      infiniteGrundyFormulaInt k a b ≠ infiniteGrundyFormulaInt k x y)
    (q : Nat × Nat) (hq : IsMove k (x,y) q) :
    infiniteGrundyFormula k q.1 q.2 ≠ infiniteGrundyFormula k x y := by
  intro heq
  have hs := Formula.infiniteGrundyFormulaInt_nonneg k x y (by omega)
  have ht := Formula.infiniteGrundyFormulaInt_nonneg k q.1 q.2 (by omega)
  simp only [infiniteGrundyFormula_eq_toNat] at heq
  exact hnohit q.1 q.2 ((isMove_iff_intPositionIsMove k (x,y) q).mp hq) (by omega)

theorem nat_witness_of_int (k x y : Nat) (cap : Int)
    (hwit : ∀ m : Int, 0 ≤ m → m < infiniteGrundyFormulaInt k x y →
      ∃ a b : Int, IntPosition.IsMove k x y a b ∧ max a b ≤ cap ∧ infiniteGrundyFormulaInt k a b = m)
    (m : Nat) (hm : m < infiniteGrundyFormula k x y) :
    ∃ q : Nat × Nat, IsMove k (x,y) q ∧ infiniteGrundyFormula k q.1 q.2 = m ∧
      (max q.1 q.2 : Int) ≤ cap := by
  rw [infiniteGrundyFormula_eq_toNat] at hm
  obtain ⟨a,b,hmove,hheight,hval⟩ := hwit m (by omega) (by omega)
  obtain ⟨ha,hb⟩ := IntPosition.IsMove.target_nonneg _ _ _ _ _ hmove
  have ea : (a.toNat : Int) = a := by omega
  have eb : (b.toNat : Int) = b := by omega
  refine ⟨(a.toNat,b.toNat), ?_, ?_, ?_⟩
  · apply (isMove_iff_intPositionIsMove k (x,y) (a.toNat,b.toNat)).mpr
    change IntPosition.IsMove k x y (a.toNat : Int) (b.toNat : Int)
    rwa [ea, eb]
  · rw [infiniteGrundyFormula_eq_toNat]
    change (infiniteGrundyFormulaInt k (a.toNat : Int) (b.toNat : Int)).toNat = m
    rw [ea, eb, hval]
    omega
  · change (max a.toNat b.toNat : Int) ≤ cap
    omega

theorem IntPosition.MexWithHeightBound.toNat (k x y : Nat) (cap : Int) (C : Nat)
    (hk : 0 < k) (hc : cap ≤ C) (hm : IntPosition.MexWithHeightBound k x y cap) :
    CastleNim.MexWithHeightBound k (x,y) C := by
  refine ⟨nat_no_hit_of_int k x y hk hm.1, ?_⟩
  intro m hlt
  obtain ⟨q,hmove,hval,hcap⟩ := nat_witness_of_int k x y cap hm.2 m hlt
  exact ⟨q,hmove,hval,by omega⟩

theorem IntPosition.MexWithHeightBound.toWitnessCap (k x y : Nat) (cap : Int) (hk : 0 < k)
    (hc : cap ≤ witnessCap k (x,y)) (hm : IntPosition.MexWithHeightBound k x y cap) :
    MexAtWitnessCap k (x,y) :=
  IntPosition.MexWithHeightBound.toNat k x y cap (witnessCap k (x,y)) hk hc hm

end CastleNim
