import CastleNim.Strip.ChordMex
import CastleNim.Strip.Small
import CastleNim.Strip.Initial
import CastleNim.Strip.BlockMex

namespace CastleNim.Strip

private theorem mex_at_witness_cap_of_large_k (k q r s : Nat)
    (hk : 5 ≤ k) (hq : 3 ≤ q) (hrs : s < r) (hrk : r < k) :
    MexAtWitnessCap k (q*k+r,q*k+k+s) := by
  apply mex_at_witness_cap_of_strip_mex k q r s (by omega) hq hrs hrk
  exact CastleNim.Strip.Chord.stripMexAt k q r s (by omega) (by omega)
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
  exact CastleNim.Strip.Initial.mex_at_witness_cap k r s (by omega) hrs hrk

end CastleNim.Strip
