import CastleNim.AdjacentStrip.Band.Coordinates
import CastleNim.AdjacentStrip.Offsets
import CastleNim.AdjacentStrip.Periodic.Coordinates

namespace CastleNim.AdjacentStrip.Band
open CastleNim
open CastleNim.AdjacentStrip
open CastleNim.AdjacentStrip.Periodic
set_option maxHeartbeats 2000000

def LayerMexAt (k q t h : Int) : Prop :=
  OffsetMex k h (chordOffset k q t (t-h))
    (fun j => chordOffset k (q-1) (t-h-1) (t-h-1+j))
    (fun j => chordOffset k (q-1) (t-1) (t-1-j))

theorem chordOffset_comm (k q x y : Int) : chordOffset k q x y=chordOffset k q y x := by
  exact onRepresentatives_comm k _ x y
theorem chordOffset_add_period_right (k q x y : Int) : chordOffset k q x (y+(k+2))=chordOffset k q x y := by
  exact onRepresentatives_add_period_right k _ x y
theorem chordOffset_add_period_left (k q x y : Int) : chordOffset k q (x+(k+2)) y=chordOffset k q x y := by
  rw [chordOffset_comm k q (x+(k+2)) y,chordOffset_add_period_right,chordOffset_comm]

theorem layerMexAt_of_ordered (k q a b : Int) (hv : IsValidChord k a b) (nh : NoHit k q)
    (hw : ∀ m, 0≤m → m<orderedChordOffset k q a b → HitsChordOffset k q a b m) : LayerMexAt k q b (b-a) := by
  have hv' := hv
  unfold IsValidChord at hv'
  have ha (j : Int) (hj : 2≤j) (hjh : j≤b-a) (hp : 1≤a) :
      chordOffset k (q-1) (a-1) (a-1+j) = orderedChordOffset k (q-1) (a-1) (a-1+j) :=
    chordOffset_eq_orderedChordOffset k (q-1) _ _ (by omega) (by omega) (by omega)
  have ha0 (j : Int) (hj : 2≤j) (hjh : j≤b-a) (hp : a=0) :
      chordOffset k (q-1) (a-1) (a-1+j) = orderedChordOffset k (q-1) (j-1) (k+1) := by
    rw [hp,← chordOffset_add_period_left k (q-1),chordOffset_comm]
    rw [show 0-1+j=j-1 by omega,show 0-1+(k+2)=k+1 by omega]
    exact chordOffset_eq_orderedChordOffset k (q-1) _ _ (by omega) (by omega) (by omega)
  have hbL (x : Int) (hx : 0≤x) (hx' : x<a) :
      chordOffset k (q-1) (b-1) x=orderedChordOffset k (q-1) x (b-1) := by
    rw [chordOffset_comm]; exact chordOffset_eq_orderedChordOffset k (q-1) _ _ hx (by omega) (by omega)
  have hbR (y : Int) (hy : b+1≤y) (hy' : y<k+2) :
      chordOffset k (q-1) (b-1) (y-(k+2))=orderedChordOffset k (q-1) (b-1) y := by
    rw [← chordOffset_add_period_right k (q-1),show y-(k+2)+(k+2)=y by omega]
    exact chordOffset_eq_orderedChordOffset k (q-1) _ _ (by omega) (by omega) hy'
  simp only [LayerMexAt,OffsetMex,HitsOffset]
  rw [show b-(b-a)=a by omega,chordOffset_comm k q b a,chordOffset_eq_orderedChordOffset k q a b (by omega) (by omega) (by omega)]
  refine ⟨?_,?_,?_⟩
  · intro j hj hjh
    by_cases hp : a=0
    · rw [ha0 j hj hjh hp]; exact nh _ _ _ _ hv (by unfold IsChordMove; omega)
    · rw [ha j hj hjh (by omega)]; exact nh _ _ _ _ hv (by unfold IsChordMove; omega)
  · intro j hj hjk
    by_cases h : j<b
    · rw [hbL (b-1-j) (by omega) (by omega)]
      exact nh _ _ _ _ hv (by unfold IsChordMove; omega)
    · rw [show b-1-j=(b-1-j+(k+2))-(k+2) by omega,
        hbR (b-1-j+(k+2)) (by omega) (by omega)]
      exact nh _ _ _ _ hv (by unfold IsChordMove; omega)
  · intro m hm hlt
    obtain ⟨x,y,he,heq⟩ := hw m hm hlt
    unfold IsChordMove at he
    rcases he with ⟨hp,hx,hy,hy'⟩ | ⟨hp,hx,hx',hy⟩ | ⟨hx,hx',hy⟩ | ⟨hx,hy,hy'⟩
    · left; refine ⟨y-a+1,by omega,by omega,?_⟩
      rw [ha (y-a+1) (by omega) (by omega) hp,show a-1+(y-a+1)=y by omega,← hx,heq]
    · left; refine ⟨x+1,by omega,by omega,?_⟩
      rw [ha0 (x+1) (by omega) (by omega) hp,show x+1-1=x by omega,← hy,heq]
    · right; refine ⟨b-1-x,by omega,by omega,?_⟩
      rw [show b-1-(b-1-x)=x by omega,hbL x hx hx',← hy,heq]
    · right; refine ⟨b-1-y+(k+2),by omega,by omega,?_⟩
      rw [show b-1-(b-1-y+(k+2))=y-(k+2) by omega,hbR y hy hy',← hx,heq]

-- Normalization and swap are independent of the layer labels.
theorem chordOffset_add_offsets_emod (k q t u v : Int) :
    chordOffset k q (t+u) (t+v)=chordOffset k q (t%(k+2)+u) (t%(k+2)+v) := by
  exact onRepresentatives_add_offsets_emod k _ t u v

theorem layerMexAt_emod_iff (k q t h : Int) : LayerMexAt k q t h ↔ LayerMexAt k q (t%(k+2)) h :=
  offsetMex_emod_iff (chordOffset k q) (chordOffset k (q-1)) k t h (chordOffset_add_offsets_emod k q) (chordOffset_add_offsets_emod k (q-1))

theorem layerMexAt_swap_iff (k q t h : Int) : LayerMexAt k q (t-h) (k+2-h) ↔ LayerMexAt k q t h := by
  have hc : chordOffset k q (t-h) (t-h-(k+2-h))=chordOffset k q t (t-h) := by
    rw [show t-h-(k+2-h)=t-(k+2) by omega, ← chordOffset_add_period_right k q (t-h),
      show t-(k+2)+(k+2)=t by omega, chordOffset_comm]
  have ha (j : Int) : chordOffset k (q-1) (t-h-(k+2-h)-1) (t-h-(k+2-h)-1+j)=
      chordOffset k (q-1) (t-1) (t-1-(k+2-j)) := by
    rw [show t-h-(k+2-h)-1=t-1-(k+2) by omega,← chordOffset_add_period_left k (q-1),
      show t-1-(k+2)+(k+2)=t-1 by omega]
    congr 1 <;> omega
  have hb (j : Int) : chordOffset k (q-1) (t-h-1) (t-h-1-j)=
      chordOffset k (q-1) (t-h-1) (t-h-1+(k+2-j)) := by
    rw [← chordOffset_add_period_right k (q-1) (t-h-1)]; congr 1 <;> omega
  simp only [LayerMexAt,OffsetMex,HitsOffset,hc,ha,hb]
  constructor
  · rintro ⟨ha,hb,hw⟩
    refine ⟨?_,?_,?_⟩
    · intro j hj hj'; have H := hb (k+2-j) (by omega) (by omega); rwa [show k+2-(k+2-j)=j by omega] at H
    · intro j hj hj'; have H := ha (k+2-j) (by omega) (by omega); rwa [show k+2-(k+2-j)=j by omega] at H
    · intro m hm hm'; rcases hw m hm hm' with ⟨j,hj,hj',he⟩ | ⟨j,hj,hj',he⟩
      · exact Or.inr ⟨k+2-j,by omega,by omega,he⟩
      · exact Or.inl ⟨k+2-j,by omega,by omega,he⟩
  · rintro ⟨ha,hb,hw⟩
    refine ⟨?_,?_,?_⟩
    · intro j hj hj'; exact hb (k+2-j) (by omega) (by omega)
    · intro j hj hj'; exact ha (k+2-j) (by omega) (by omega)
    · intro m hm hm'; rcases hw m hm hm' with ⟨j,hj,hj',he⟩ | ⟨j,hj,hj',he⟩
      · exact Or.inr ⟨k+2-j,by omega,by omega,by simpa only [show k+2-(k+2-j)=j by omega] using he⟩
      · exact Or.inl ⟨k+2-j,by omega,by omega,by simpa only [show k+2-(k+2-j)=j by omega] using he⟩

theorem layerMexAt_of_noHit_of_witness (k q t h : Int) (hk : 5≤k) (hh : 2≤h) (hh' : h≤k) (nh : NoHit k q)
    (hw : ∀ a b m, IsValidChord k a b → 0≤m → m<orderedChordOffset k q a b → HitsChordOffset k q a b m) : LayerMexAt k q t h := by
  apply (layerMexAt_emod_iff k q t h).mpr
  let z := t%(k+2)
  have hz0 : 0≤z := Int.emod_nonneg _ (by omega)
  have hz1 : z<k+2 := Int.emod_lt_of_pos _ (by omega)
  change LayerMexAt k q z h
  by_cases hz : h≤z
  · have hv : IsValidChord k (z-h) z := by unfold IsValidChord; omega
    have H := layerMexAt_of_ordered k q (z-h) z hv nh (fun m hm hlt => hw _ _ m hv hm hlt)
    simpa only [show z-(z-h)=h by omega] using H
  · apply (layerMexAt_swap_iff k q z h).mp
    apply (layerMexAt_emod_iff k q (z-h) (k+2-h)).mpr
    rw [emod_negative (k+2) (z-h) (by omega) (by omega)]
    have hv : IsValidChord k z (z-h+(k+2)) := by unfold IsValidChord; omega
    have H := layerMexAt_of_ordered k q z (z-h+(k+2)) hv nh (fun m hm hlt => hw _ _ m hv hm hlt)
    simpa only [show z-h+(k+2)-z=k+2-h by omega] using H

-- Directly deliver the original OffsetMex interface; no alternative game semantics.
theorem stripMexAt_of_layerMexAt (k q r s : Int) (hk : 5≤k) (hq : 3≤q ∧ q≤7)
    (hs : 0≤s) (hrs : s<r) (hrk : r<k)
    (hm : LayerMexAt k q (q-s-3) (r-s+1)) : StripMexAt k q r s := by
  have hc := stripOffset_eq_chordOffset k q r s hk (by omega) hs hrs hrk
  have ha (j : Int) (hj : 2≤j) (hj' : j≤r-s+1) : firstSuccessorOffset k q r j =
      chordOffset k (q-1) (q-r-5) (q-r-5+j) := by
    unfold firstSuccessorOffset
    rw [stripOffset_eq_chordOffset k (q-1) r (r+1-j) hk (by omega) (by omega) (by omega) hrk,chordOffset_comm]
    congr 1 <;> omega
  have hb (j m : Int) (hj : r-s+1≤j) (hj' : j≤k) (hm' : m≤stripOffset k q r s) :
      secondSuccessorOffset k q s j=m ↔ chordOffset k (q-1) (q-s-4) (q-s-4-j)=m := by
    unfold secondSuccessorOffset
    by_cases hj'' : j≤k-s
    · rw [ite_eq_left hj'',stripOffset_eq_chordOffset k (q-1) (s+j-1) s hk (by omega) hs (by omega) (by omega)]
      rw [show q-1-s-3=q-s-4 by omega,show q-1-(s+j-1)-4=q-s-4-j by omega]
    · rw [ite_eq_right hj'',stripOffset_eq_chordOffset k q s (s+j-1-k) hk (by omega) (by omega) (by omega) (by omega)]
      have H := chordOffset_eq_or_lt_of_same_layer_move k q r s (s+j-1-k) hk hq (by omega) (by omega) hrs hrk
      dsimp only at H
      rw [show q-(s+j-1-k)-3=q-s-4-j+(k+2) by omega,
        chordOffset_comm k q (q-s-4-j+(k+2)) (q-s-4),chordOffset_add_period_right,
        chordOffset_comm k (q-1) (q-s-4-j+(k+2)) (q-s-4),chordOffset_add_period_right] at H
      rw [chordOffset_comm k q _ (q-s-4),show q-(s+j-1-k)-3=q-s-4-j+(k+2) by omega,chordOffset_add_period_right]
      rw [hc] at hm'
      rcases H with H | H <;> omega
  unfold LayerMexAt at hm
  rw [show q-s-3-(r-s+1)=q-r-4 by omega,show q-r-4-1=q-r-5 by omega,show q-s-3-1=q-s-4 by omega,← hc] at hm
  exact OffsetMex.transport (fun j hj hj' m _ => by rw [ha j hj hj']) (fun j hj hj' m hm' => hb j m hj hj' hm') hm

end CastleNim.AdjacentStrip.Band
