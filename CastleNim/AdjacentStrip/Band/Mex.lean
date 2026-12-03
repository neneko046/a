import CastleNim.AdjacentStrip.Band.NoHit
import CastleNim.AdjacentStrip.Band.Witness
import CastleNim.AdjacentStrip.Band.MexTransfer

namespace CastleNim.AdjacentStrip.Band
open CastleNim.AdjacentStrip.Periodic

-- One layer-to-layer mex theorem covers the transient and stationary transitions.
theorem layerMexAt (k q t h : Int) (hk : 5≤k) (hq : 3≤q ∧ q≤8)
    (hh : 2≤h) (hhk : h≤k) : LayerMexAt k q t h :=
  layerMexAt_of_noHit_of_witness k q t h hk hh hhk (noHit k q hq.1) (fun a b m hv hm hlt => hitsChordOffset_of_lt k q a b m hk hq hv hm hlt)

-- Exact original early-layer interface.
theorem stripMexAt (k q r s : Int) (hk : 5≤k) (hq : 3≤q ∧ q≤7)
    (hs : 0≤s) (hrs : s<r) (hrk : r<k) : StripMexAt k q r s :=
  stripMexAt_of_layerMexAt k q r s hk hq hs hrs hrk (layerMexAt k q _ _ hk (by omega) (by omega) (by omega))

-- From layer seven onward the ordered chart is stationary on all representatives.
theorem chordOffset_eq_periodicOffset (k q x y : Int) (hk : 5≤k) (hq : 7≤q) :
    chordOffset k q x y = Periodic.offset k x y := by
  rw [offset_eq_bandModelOffset k x y hk]
  unfold chordOffset bandModelOffset onRepresentatives orderedChordOffset bandOffsetWithStep
  have hx := Int.emod_lt_of_pos x (show 0<k+2 by omega)
  have hy := Int.emod_lt_of_pos y (show 0<k+2 by omega)
  simp (disch := omega) only [ite_eq_right]

-- The original mature mex theorem is a specialization of the layer theorem.
theorem periodic_mexAt (k t h : Int) (hk : 5≤k) (hh : 2≤h) (hhk : h≤k) :
    Periodic.MexAt (Periodic.offset k) k t h := by
  have H := layerMexAt k 8 t h hk (by omega) hh hhk
  simpa only [LayerMexAt, Periodic.MexAt, show (8:Int)-1=7 by decide,
    chordOffset_eq_periodicOffset k 8 _ _ hk (by omega), chordOffset_eq_periodicOffset k 7 _ _ hk (by omega)] using H

end CastleNim.AdjacentStrip.Band
