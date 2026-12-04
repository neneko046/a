import CastleNim.Strip.Chord
import CastleNim.Strip.Offset
import CastleNim.Strip.NoHit
import CastleNim.Strip.Witness

namespace CastleNim.AdjacentStrip.Band
open CastleNim
open CastleNim.AdjacentStrip
open CastleNim.AdjacentStrip.Periodic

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

namespace CastleNim.AdjacentStrip.Periodic

def successorOffsets (k t h : Int) : List Int :=
  (List.range (h-1).toNat).map (fun (i : Nat) => offset k (t-h-1) (t-h-1+(i:Int)+2)) ++
  (List.range (k-h+1).toNat).map (fun (i : Nat) => offset k (t-1) (t-1-((i:Int)+h)))

theorem mem_successorOffsets_iff (k t h m : Int) :
    m ∈ successorOffsets k t h ↔
      (∃ j : Int, 2 ≤ j ∧ j ≤ h ∧ offset k (t-h-1) (t-h-1+j) = m) ∨
      (∃ j : Int, h ≤ j ∧ j ≤ k ∧ offset k (t-1) (t-1-j) = m) := by
  simp only [successorOffsets, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨i,hi,he⟩ | ⟨i,hi,he⟩)
    · exact Or.inl ⟨(i:Int)+2,by omega,by omega,by rw [← he]; congr 1 <;> omega⟩
    · exact Or.inr ⟨(i:Int)+h,by omega,by omega,he⟩
  · rintro (⟨j,hj0,hj1,he⟩ | ⟨j,hj0,hj1,he⟩)
    · refine Or.inl ⟨(j-2).toNat,by omega,?_⟩
      rw [← he]; congr 1 <;> omega
    · refine Or.inr ⟨(j-h).toNat,by omega,?_⟩
      rw [← he]; congr 1 <;> omega

def cellCertificate (k t h : Int) : Bool :=
  let v := offset k t (t-h)
  let vs := successorOffsets k t h
  vs.all (fun w => decide (w ≠ v)) && (List.range v.toNat).all (fun (m : Nat) => vs.any (fun w => decide (w = (m:Int))))

theorem cellCertificate_iff (k t h : Int) :
    cellCertificate k t h = true ↔ MexAt (offset k) k t h := by
  unfold cellCertificate MexAt OffsetMex HitsOffset
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨hn,hw⟩
    refine ⟨?_,?_,?_⟩
    · intro j hj0 hj1 he
      exact hn _ ((mem_successorOffsets_iff k t h _).2 (Or.inl ⟨j,hj0,hj1,rfl⟩)) he
    · intro j hj0 hj1 he
      exact hn _ ((mem_successorOffsets_iff k t h _).2 (Or.inr ⟨j,hj0,hj1,rfl⟩)) he
    · intro m hm0 hm
      obtain ⟨w,hw,he⟩ := hw m.toNat (by omega)
      have hc : (m.toNat:Int) = m := by omega
      rw [hc] at he
      rw [he] at hw
      exact (mem_successorOffsets_iff k t h m).1 hw
  · rintro ⟨ha,hb,hw⟩
    constructor
    · intro w hn he
      rw [he] at hn
      rcases (mem_successorOffsets_iff k t h _).1 hn with ⟨j,h0,h1,he'⟩ | ⟨j,h0,h1,he'⟩
      · exact ha j h0 h1 he'
      · exact hb j h0 h1 he'
    · intro m hm
      exact ⟨m,(mem_successorOffsets_iff k t h (m:Int)).2 (hw m (by omega) (by omega)),rfl⟩

def certificate (k : Nat) : Bool :=
  (List.range (k+2)).all (fun (t : Nat) => (List.range (k-1)).all (fun (i : Nat) => cellCertificate k t ((i:Int)+2)))

theorem mex_of_certificate (k : Nat) (t h : Int) (hk : 2 ≤ k)
    (hh0 : 2 ≤ h) (hh1 : h ≤ k) (hc : certificate k = true) :
    MexAt (offset k) k t h := by
  apply (mexAt_emod_iff (offset k) k t h (offset_add_offsets_emod k)).1
  have hz0 := Int.emod_nonneg t (show (k:Int)+2 ≠ 0 by omega)
  have hz1 := Int.emod_lt_of_pos t (show 0 < (k:Int)+2 by omega)
  unfold certificate at hc
  simp only [List.all_eq_true,List.mem_range] at hc
  have hp := hc (t%((k:Int)+2)).toNat (by omega) (h-2).toNat (by omega)
  apply (cellCertificate_iff _ _ _).1
  have he : ((t%((k:Int)+2)).toNat:Int) = t%((k:Int)+2) := by omega
  have hh : ((h-2).toNat:Int)+2 = h := by omega
  simpa only [he,hh] using hp

end CastleNim.AdjacentStrip.Periodic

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
