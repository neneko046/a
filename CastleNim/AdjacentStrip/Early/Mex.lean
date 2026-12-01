import CastleNim.AdjacentStrip.Early.QuotientThree
import CastleNim.AdjacentStrip.Early.QuotientFour
import CastleNim.AdjacentStrip.Early.Ridge
import CastleNim.AdjacentStrip.Early.PeriodicTransfer
import CastleNim.AdjacentStrip.Periodic.Mex

namespace CastleNim.AdjacentStrip.Early

theorem strip_mex_positive_ridge (k q r s : Int) (hk : 5≤k)
    (hq0 : 5≤q) (hq1 : q≤7) (hs : 0≤s) (hrs : s<r) (hrk : r<k)
    (hb : q-2≤s) (hsmall : s≤q+1) (hridge : r-s=5) : StripMexAt k q r s := by
  obtain ⟨ha,hb'⟩ := strip_no_hit_positive_ridge k q r s hk hq0 hq1 hs hrs hrk hb hsmall hridge
  exact ⟨ha,hb',fun m hm0 hm => strip_witness_positive_ridge k q r s m hk hq0 hq1 hs hrs hrk hb hsmall hridge hm0 hm⟩

theorem strip_mex (k q r s : Int) (hk : 5≤k)
    (hq0 : 3≤q) (hq1 : q≤7) (hs : 0≤s) (hrs : s<r) (hrk : r<k) : StripMexAt k q r s := by
  by_cases h3 : q=3
  · subst q
    exact strip_mex_q_three k r s hk hs hrs hrk
  · by_cases h4 : q=4
    · subst q
      exact strip_mex_q_four k r s hk hs hrs hrk
    · by_cases hc : StripCorrectionsExcluded k q r s
      · exact strip_mex_of_corrections_excluded k q r s hk (by omega) hq1 hs hrs hrk hc
          (Periodic.mex k (q-s-3) (r-s+1) (by omega) (by omega))
      · unfold StripCorrectionsExcluded at hc
        exact strip_mex_positive_ridge k q r s hk (by omega) hq1 hs hrs hrk (by omega) (by omega) (by omega)

end CastleNim.AdjacentStrip.Early
