import CastleNim.Strip.ChordMex
import CastleNim.Strip.Initial
import CastleNim.Strip.BlockMex

namespace CastleNim.Strip

theorem mex_at_witness_cap (k q r s : Nat) (hk : 0 < k)
    (hq : 2 ≤ q) (hrs : s < r) (hrk : r < k) :
    MexAtWitnessCap k (q * k + r, q * k + k + s) := by
  by_cases hq3 : 3 ≤ q
  · apply mex_at_witness_cap_of_strip_mex k q r s hk hq3 hrs hrk
    exact stripMexAt k q r s (by omega) (by omega) (by omega) (by omega)
  have he : q = 2 := by omega
  subst q
  by_cases hk4 : k ≤ 4
  · simpa only [show 2 * k + k + s = 3 * k + s by omega] using Initial.mex_at_witness_cap_small k r s hk hk4 hrs hrk
  · exact Initial.mex_at_witness_cap k r s (by omega) hrs hrk

end CastleNim.Strip
