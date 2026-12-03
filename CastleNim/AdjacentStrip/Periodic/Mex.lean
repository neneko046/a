import CastleNim.AdjacentStrip.Band.Mex
import CastleNim.AdjacentStrip.Periodic.SmallCertificate

namespace CastleNim.AdjacentStrip.Periodic

private theorem certificate_of_small (k : Nat) (hk : 2 ≤ k) (hsmall : k ≤ 4) :
    certificate k = true := by
  have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

theorem mex (k t h : Int) (hh0 : 2 ≤ h) (hh1 : h ≤ k) : MexAt (offset k) k t h := by
  by_cases hk : 5 ≤ k
  · exact CastleNim.AdjacentStrip.Band.periodic_mexAt k t h hk hh0 hh1
  · have hkN : 2 ≤ k.toNat := by omega
    have hsmall : k.toNat ≤ 4 := by omega
    have hcast : (k.toNat:Int) = k := by omega
    have hm := mex_of_certificate k.toNat t h hkN hh0 (by omega)
      (certificate_of_small k.toNat hkN hsmall)
    simpa only [hcast] using hm

end CastleNim.AdjacentStrip.Periodic
