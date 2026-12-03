import CastleNim.AdjacentStrip.Band.Mex

namespace CastleNim.AdjacentStrip.Early

theorem strip_mex (k q r s : Int) (hk : 5≤k)
    (hq0 : 3≤q) (hq1 : q≤7) (hs : 0≤s) (hrs : s<r) (hrk : r<k) : StripMexAt k q r s :=
  CastleNim.AdjacentStrip.Band.stripMexAt k q r s hk ⟨hq0,hq1⟩ hs hrs hrk

end CastleNim.AdjacentStrip.Early
