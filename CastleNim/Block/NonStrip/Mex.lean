import CastleNim.Block.NonStrip.QuotientZero
import CastleNim.Block.NonStrip.QuotientOne
import CastleNim.Block.NonStrip.Parity

namespace CastleNim.Block.NonStrip

theorem mex_at_source_height (k u v r s : Int) (hk : 0 < k)
    (hu : 0 ≤ u) (huv : u ≤ v) (ho : u < v ∨ r ≤ s)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k)
    (hc : ¬ (2 ≤ u ∧ v = u+1 ∧ s < r)) : Block.MexAtSourceHeight k u v r s := by
  by_cases hu0 : u=0
  · subst u; exact mex_at_source_height_quotient_zero k v r s hk (by omega) hr hs
  by_cases hu1 : u=1
  · subst u; exact mex_at_source_height_quotient_one k v r s hk (by omega) hr hs (by omega)
  exact mex_at_source_height_parity k u v r s hk (by omega) huv ho (by omega) hr hs

end CastleNim.Block.NonStrip

namespace CastleNim.Block.NonStrip

theorem mex_at_witness_cap (k u v r s : Nat) (hk : 0 < k)
    (huv : u ≤ v) (hrk : r < k) (hsk : s < k)
    (hcase : ¬ (2 ≤ u ∧ v = u+1 ∧ s < r)) :
    MexAtWitnessCap k (u*k+r,v*k+s) := by
  by_cases ho : u=v ∧ s<r
  · obtain ⟨rfl,hrs⟩ := ho
    exact mexAtWitnessCap_swap k _ _ (Block.mex_at_witness_cap k u u s r hk hsk hrk
      (mex_at_source_height k u u s r (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)))
  · exact Block.mex_at_witness_cap k u v r s hk hrk hsk
      (mex_at_source_height k u v r s (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))

end CastleNim.Block.NonStrip
