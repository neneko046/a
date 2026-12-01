import CastleNim.Correctness.GrundyFromMex
import CastleNim.Correctness.Mex
import CastleNim.Finite.Boundary

namespace CastleNim

theorem grundy_eq_candidate (k : Nat) (hk : 0 < k) (p : Nat × Nat) :
    IGame.Impartial.grundy (castleGame k p) = Nimber.of (candidateValue k p.1 p.2) :=
  grundy_eq_candidate_of_mex k (candidate_mex k hk) p

private theorem finite_grundy_eq_of_mex (k N : Nat)
    (hc : ∀ p, InsideBoard N p → IsMex (IsFiniteMove k N p) (fun q => candidateValue k q.1 q.2)
      (candidateValue k p.1 p.2)) (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteGame k p) =
      Nimber.of (candidateValue k p.1.val p.2.val) := by
  apply grundyAux_eq_of_mex (finiteGraph k N) (fun q => candidateValue k q.1.val q.2.val)
  intro x
  let coords := (x.1.val, x.2.val)
  have hx : InsideBoard N coords := ⟨x.1.isLt, x.2.isLt⟩
  obtain ⟨noHit, witness⟩ := hc coords hx
  constructor
  · intro q hq
    exact noHit (q.1.val, q.2.val) ⟨hx, hq, q.1.isLt, q.2.isLt⟩
  · intro n hn
    obtain ⟨q, ⟨_, hmove, hq₁, hq₂⟩, hvalue⟩ := witness n hn
    exact ⟨(⟨q.1, hq₁⟩, ⟨q.2, hq₂⟩), hmove, hvalue⟩

theorem finite_grundy_eq_candidate (k N : Nat) (hk : 0 < k)
    (hN : ¬ ((2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)))
    (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteGame k p) =
      Nimber.of (candidateValue k p.1.val p.2.val) := by
  apply finite_grundy_eq_of_mex k N _ p
  intro q hq
  by_cases h : N ≤ 3*k ∨ 3*k+3 ≤ N
  · exact finite_mex_of_witness_cap k N q hq h (candidate_mex_at_witness_cap k hk q)
  · apply finite_boundary_mex_of_small k N _ q hq
    omega

private theorem finite_grundy_ne_of_missing (k N : Nat) (p : Nat × Nat) (m : Nat)
    (hp : InsideBoard N p) (hm : m < candidateValue k p.1 p.2)
    (hmissing : ∀ q, IsFiniteMove k N p q → candidateValue k q.1 q.2 ≠ m) :
    ∃ q : Fin N × Fin N, IGame.Impartial.grundy (finiteGame k q) ≠
      Nimber.of (candidateValue k q.1.val q.2.val) := by
  by_contra! hall
  let x : Fin N × Fin N := (⟨p.1,hp.1⟩, ⟨p.2,hp.2⟩)
  have hlt : Nimber.of m < (finiteGame k x).grundyAux Player.right := by
    change Nimber.of m < IGame.Impartial.grundy (finiteGame k x)
    rw [hall x]
    exact Nimber.of.lt_iff_lt.mpr (Nat.cast_lt.mpr hm)
  have hmem := IGame.mem_grundyAux_image_of_lt hlt
  change Nimber.of m ∈ _ '' ((finiteGraph k N).toIGame x).moves Player.right at hmem
  rw [(finiteGraph k N).moves_toIGame] at hmem
  obtain ⟨_, ⟨q,hq,rfl⟩, heq⟩ := hmem
  change IGame.Impartial.grundy (finiteGame k q) = Nimber.of m at heq
  rw [hall q] at heq
  exact hmissing (q.1.val,q.2.val) ⟨hp,hq,q.1.isLt,q.2.isLt⟩
    (Nat.cast_injective (Nimber.of.injective heq))

theorem finite_grundy_ne_candidate (k N : Nat)
    (hN : (2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)) :
    ∃ p : Fin N × Fin N, IGame.Impartial.grundy (finiteGame k p) ≠
      Nimber.of (candidateValue k p.1.val p.2.val) := by
  have h : ∃ p m, InsideBoard N p ∧ m < candidateValue k p.1 p.2 ∧
      ∀ q, IsFiniteMove k N p q → candidateValue k q.1 q.2 ≠ m := by
    rcases hN with ⟨hk,rfl⟩ | ⟨hk,rfl⟩
    · simpa using finite_boundary_missing_witness k 0 hk (by omega) (by omega)
    · simpa only [show 3 * k + 1 + 1 = 3 * k + 2 by omega] using
        finite_boundary_missing_witness k 1 (by omega) (by omega) (by omega)
  obtain ⟨p,m,hp,hm,hmissing⟩ := h
  exact finite_grundy_ne_of_missing k N p m hp hm hmissing

end CastleNim
