import CastleNim.Strip.ChordMex
import CastleNim.Strip.Initial
import CastleNim.Strip.BlockMex

namespace CastleNim.Strip

theorem mexAtWitnessCap (k q r s : Nat) (hk : 0 < k)
    (hq : 2 ≤ q) (hrs : s < r) (hrk : r < k) :
    MexAtWitnessCap k (q * k + r, q * k + k + s) := by
  by_cases hq3 : 3 ≤ q
  · apply mexAtWitnessCap_of_stripMexAt k q r s hk hq3 hrs hrk
    exact stripMexAt k q r s (by omega) (by omega) (by omega) (by omega)
  have he : q = 2 := by omega
  subst q
  exact Initial.mexAtWitnessCap k r s hk hrs hrk

end CastleNim.Strip
