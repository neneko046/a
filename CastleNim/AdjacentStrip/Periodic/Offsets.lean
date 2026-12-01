import CastleNim.AdjacentStrip.OffsetMex
import CastleNim.AdjacentStrip.Periodic.Value

namespace CastleNim.AdjacentStrip.Periodic

def MexAt (f : Int → Int → Int) (k t h : Int) : Prop :=
  OffsetMex k h (f t (t-h))
    (fun j => f (t-h-1) (t-h-1+j)) (fun j => f (t-1) (t-1-j))

end CastleNim.AdjacentStrip.Periodic
