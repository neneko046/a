import CastleNim.Mex.Position
import CastleNim.Game.Board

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
