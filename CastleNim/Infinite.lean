import CastleNim.Strip.Mex
import CastleNim.Block.NonStrip
import CastleNim.Grundy

namespace CastleNim

theorem mexAtWitnessCap_infiniteGrundyFormula (k : Nat) (hk : 0 < k) (p : Nat × Nat) :
    MexAtWitnessCap k p := by
  have sorted : ∀ a b : Nat, a ≤ b → MexAtWitnessCap k (a,b) := by
    intro a b hab
    have huv : a / k ≤ b / k := Nat.div_le_div_right hab
    have hrk := Nat.mod_lt a hk
    have hsk := Nat.mod_lt b hk
    have ha : a / k * k + a % k = a := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod a k
    have hb : b / k * k + b % k = b := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod b k
    by_cases h : 2 ≤ a/k ∧ b/k = a/k+1 ∧ b%k < a%k
    · obtain ⟨hu,hv,hrs⟩ := h
      have hs := CastleNim.AdjacentStrip.mex_at_witness_cap k (a/k) (a%k) (b%k) hk hu hrs hrk
      rw [hv, Nat.add_mul, Nat.one_mul] at hb
      simpa only [ha, hb] using hs
    · simpa only [ha, hb] using
        CastleNim.Block.NonStrip.mex_at_witness_cap k (a/k) (b/k) (a%k) (b%k) hk huv hrk hsk h
  rcases p with ⟨a,b⟩
  by_cases hab : a ≤ b
  · exact sorted a b hab
  · exact mexAtWitnessCap_swap k b a (sorted b a (by omega))

theorem isMex_infiniteGrundyFormula (k : Nat) (hk : 0 < k) (p : Nat × Nat) :
    IsMex (IsMove k p) (fun q => infiniteGrundyFormula k q.1 q.2) (infiniteGrundyFormula k p.1 p.2) :=
  MexWithHeightBound.toIsMex k p (witnessCap k p) (mexAtWitnessCap_infiniteGrundyFormula k hk p)

end CastleNim

/-!
# Infinite-board correctness and finite-board agreement

The infinite-board Grundy formula and the original finite-board agreement and discrepancy results.
-/

namespace CastleNim

theorem grundy_infiniteCastleGame (k : Nat) (hk : 0 < k) (p : Nat × Nat) :
    IGame.Impartial.grundy (infiniteCastleGame k p) = Nimber.of (infiniteGrundyFormula k p.1 p.2) :=
  grundy_infiniteCastleGame_of_isMex k (isMex_infiniteGrundyFormula k hk) p

end CastleNim
