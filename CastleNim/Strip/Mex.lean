import CastleNim.Strip.ChordMex
import CastleNim.Strip.Transfer
import CastleNim.Strip.Small
import CastleNim.Strip.Initial
import CastleNim.Strip.BlockMex

namespace CastleNim.AdjacentStrip.Early

theorem strip_mex (k q r s : Int) (hk : 5≤k)
    (hq0 : 3≤q) (hq1 : q≤7) (hs : 0≤s) (hrs : s<r) (hrk : r<k) : StripMexAt k q r s :=
  CastleNim.AdjacentStrip.Band.stripMexAt k q r s hk ⟨hq0,hq1⟩ hs hrs hrk

end CastleNim.AdjacentStrip.Early

namespace CastleNim.AdjacentStrip

private theorem strip_mex_of_periodic (k q r s : Int) (hk : 0 < k) (hq : 8 ≤ q)
    (hs : 0 ≤ s) (hrs : s < r) (hrk : r < k) : StripMexAt k q r s := by
  apply strip_mex_of_periodic_successors k q r s (by omega) hs hrs hrk
    (stripOffset_eq_periodicOffset k q r s hk (by omega) hs hrs hrk
      (Or.inl (strip_corrections_excluded_of_seven_le k q r s (by omega)))) _
    (Periodic.mex k (q-s-3) (r-s+1) (by omega) (by omega))
  intro Q R S hQ hS hSR hRk hmv
  have hQ7 : 7 ≤ Q := by rcases hmv with h | h | h <;> omega
  exact Or.inl (stripOffset_eq_periodicOffset k Q R S hk hQ hS hSR hRk
    (Or.inl (strip_corrections_excluded_of_seven_le k Q R S hQ7)))

private theorem mex_at_witness_cap_of_large_k (k q r s : Nat)
    (hk : 5 ≤ k) (hq : 3 ≤ q) (hrs : s < r) (hrk : r < k) :
    MexAtWitnessCap k (q*k+r,q*k+k+s) := by
  apply mex_at_witness_cap_of_strip_mex k q r s (by omega) hq hrs hrk
  by_cases hperiod : 8 ≤ q
  · exact strip_mex_of_periodic k q r s (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact CastleNim.AdjacentStrip.Early.strip_mex k q r s (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)

theorem mex_at_witness_cap (k q r s : Nat) (hk : 0 < k)
    (hq : 2 ≤ q) (hrs : s < r) (hrk : r < k) :
    MexAtWitnessCap k (q*k+r,q*k+k+s) := by
  by_cases hsmall : k ≤ 4
  · simpa only [Nat.add_mul, Nat.one_mul] using
      mex_at_witness_cap_small_k k q r s hk hsmall (by omega) hrk hrs
  by_cases hq3 : 3 ≤ q
  · exact mex_at_witness_cap_of_large_k k q r s (by omega) hq3 hrs hrk
  have he : q=2 := by omega
  subst q
  exact CastleNim.AdjacentStrip.QuotientTwo.mex_at_witness_cap k r s (by omega) hrs hrk

end CastleNim.AdjacentStrip
