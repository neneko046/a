import Init
import CastleNim.Game
import CastleNim.Formula

namespace CastleNim

def IsMex {α : Type} (move : α → Prop) (value : α → Nat) (n : Nat) : Prop :=
  (∀ q, move q → value q ≠ n) ∧
  (∀ m, m < n → ∃ q, move q ∧ value q = m)

end CastleNim

namespace CastleNim

def witnessCap (k : Nat) (p : Nat × Nat) : Nat :=
  let height := max p.1 p.2
  if height < 3 * k then height else max height (3 * k + 2)

theorem height_le_witnessCap (k : Nat) (p : Nat × Nat) :
    max p.1 p.2 ≤ witnessCap k p := by
  change max p.1 p.2 ≤
    (if max p.1 p.2 < 3*k then max p.1 p.2
     else max (max p.1 p.2) (3*k+2))
  by_cases hh : max p.1 p.2 < 3*k
  · simp [hh]
  · simpa only [hh, ite_false] using
      Nat.le_max_left (max p.1 p.2) (3*k+2)

def MexWithHeightBound (k : Nat) (p : Nat × Nat) (cap : Nat) : Prop :=
  (∀ q, IsMove k p q → infiniteGrundyFormula k q.1 q.2 ≠ infiniteGrundyFormula k p.1 p.2) ∧
  (∀ m, m < infiniteGrundyFormula k p.1 p.2 →
    ∃ q, IsMove k p q ∧ infiniteGrundyFormula k q.1 q.2 = m ∧ max q.1 q.2 ≤ cap)

def MexAtWitnessCap (k : Nat) (p : Nat × Nat) : Prop :=
  CastleNim.MexWithHeightBound k p (witnessCap k p)

theorem MexWithHeightBound.toIsMex (k : Nat) (p : Nat × Nat) (cap : Nat)
    (h : MexWithHeightBound k p cap) :
    IsMex (IsMove k p) (fun q => infiniteGrundyFormula k q.1 q.2) (infiniteGrundyFormula k p.1 p.2) := by
  constructor
  · exact h.1
  · intro m hm
    obtain ⟨q, hmove, hvalue, _⟩ := h.2 m hm
    exact ⟨q, hmove, hvalue⟩

end CastleNim

namespace CastleNim

theorem mexAtWitnessCap_swap (k x y : Nat)
    (h : MexAtWitnessCap k (x,y)) :
    MexAtWitnessCap k (y,x) := by
  have hcap : witnessCap k (y,x) = witnessCap k (x,y) := by
    simp [witnessCap, Nat.max_comm]
  constructor
  · intro q hmove
    have hm := (isMove_swap_iff k (y,x) q).mp hmove
    simpa only [infiniteGrundyFormula_comm] using h.1 (q.2,q.1) hm
  · intro m hm
    rw [infiniteGrundyFormula_comm k y x] at hm
    obtain ⟨q,hq,hv,hh⟩ := h.2 m hm
    refine ⟨(q.2,q.1), (isMove_swap_iff k (x,y) q).mp hq, ?_, ?_⟩
    · simpa only [infiniteGrundyFormula_comm] using hv
    · simpa only [hcap, Nat.max_comm] using hh

end CastleNim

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

namespace CastleNim

theorem finite_mex_of_height_bound (k N : Nat) (p : Nat × Nat) (cap : Nat)
    (hp : InsideBoard N p) (h : CastleNim.MexWithHeightBound k p cap)
    (hc : cap < N) : IsMex (IsFiniteMove k N p) (fun q => infiniteGrundyFormula k q.1 q.2)
      (infiniteGrundyFormula k p.1 p.2) := by
  refine ⟨fun q hmove => h.1 q hmove.2.1, ?_⟩
  intro m hm
  obtain ⟨q,hmove,hvalue,hheight⟩ := h.2 m hm
  exact ⟨q,⟨hp,hmove,by unfold InsideBoard; constructor <;> omega⟩,hvalue⟩

theorem witnessCap_lt_of_good_board (k N : Nat) (p : Nat × Nat)
    (hp : InsideBoard N p)
    (hN : N ≤ 3 * k ∨ 3 * k + 3 ≤ N) : witnessCap k p < N := by
  obtain ⟨hp1, hp2⟩ := hp
  have hheight : max p.1 p.2 < N := Nat.max_lt.mpr ⟨hp1, hp2⟩
  change (if max p.1 p.2 < 3 * k then max p.1 p.2
          else max (max p.1 p.2) (3 * k + 2)) < N
  by_cases hsmall : max p.1 p.2 < 3 * k
  · simp only [ite_eq_left hsmall]
    exact hheight
  · simp only [ite_eq_right hsmall]
    apply Nat.max_lt.mpr
    constructor
    · exact hheight
    · rcases hN with hN | hN
      · omega
      · omega

theorem finite_mex_of_witness_cap (k N : Nat) (p : Nat × Nat)
    (hp : InsideBoard N p)
    (hN : N ≤ 3 * k ∨ 3 * k + 3 ≤ N)
    (hstrong : MexAtWitnessCap k p) : IsMex (IsFiniteMove k N p) (fun q => infiniteGrundyFormula k q.1 q.2)
      (infiniteGrundyFormula k p.1 p.2) :=
  finite_mex_of_height_bound k N p (witnessCap k p) hp hstrong
    (witnessCap_lt_of_good_board k N p hp hN)

end CastleNim
