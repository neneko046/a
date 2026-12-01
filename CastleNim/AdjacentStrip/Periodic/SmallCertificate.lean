import CastleNim.AdjacentStrip.Periodic.Coordinates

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
