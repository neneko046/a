import CastleNim.Mex.Position
import CastleNim.Formula.Bounds

namespace CastleNim

def IntPosition.MexWithHeightBound (k a b cap : Int) : Prop :=
  (∀ c d, IntPosition.IsMove k a b c d → candidateValueInt k c d ≠ candidateValueInt k a b) ∧
  (∀ m, 0 ≤ m → m < candidateValueInt k a b →
    ∃ c d, IntPosition.IsMove k a b c d ∧ max c d ≤ cap ∧ candidateValueInt k c d = m)

theorem nat_no_hit_of_int (k x y : Nat) (hk : 0 < k)
    (hnohit : ∀ a b : Int, IntPosition.IsMove k x y a b →
      candidateValueInt k a b ≠ candidateValueInt k x y)
    (q : Nat × Nat) (hq : IsMove k (x,y) q) :
    candidateValue k q.1 q.2 ≠ candidateValue k x y := by
  intro heq
  have hs := Formula.candidateValueInt_nonneg k x y (by omega)
  have ht := Formula.candidateValueInt_nonneg k q.1 q.2 (by omega)
  simp only [candidateValue_eq_toNat] at heq
  exact hnohit q.1 q.2 ((isMove_iff_intMove k (x,y) q).mp hq) (by omega)

theorem nat_witness_of_int (k x y : Nat) (cap : Int)
    (hwit : ∀ m : Int, 0 ≤ m → m < candidateValueInt k x y →
      ∃ a b : Int, IntPosition.IsMove k x y a b ∧ max a b ≤ cap ∧ candidateValueInt k a b = m)
    (m : Nat) (hm : m < candidateValue k x y) :
    ∃ q : Nat × Nat, IsMove k (x,y) q ∧ candidateValue k q.1 q.2 = m ∧
      (max q.1 q.2 : Int) ≤ cap := by
  rw [candidateValue_eq_toNat] at hm
  obtain ⟨a,b,hmove,hheight,hval⟩ := hwit m (by omega) (by omega)
  obtain ⟨ha,hb⟩ := IntPosition.IsMove.target_nonneg _ _ _ _ _ hmove
  have ea : (a.toNat : Int) = a := by omega
  have eb : (b.toNat : Int) = b := by omega
  refine ⟨(a.toNat,b.toNat), ?_, ?_, ?_⟩
  · apply (isMove_iff_intMove k (x,y) (a.toNat,b.toNat)).mpr
    change IntPosition.IsMove k x y (a.toNat : Int) (b.toNat : Int)
    rwa [ea, eb]
  · rw [candidateValue_eq_toNat]
    change (candidateValueInt k (a.toNat : Int) (b.toNat : Int)).toNat = m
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
