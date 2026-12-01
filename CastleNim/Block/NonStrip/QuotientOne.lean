import CastleNim.Block.Mex

namespace CastleNim.Block.NonStrip

private theorem blockValue_quotientOne_two (k v r s : Int) (hv : 2 ≤ v) :
    blockValue k 2 v r s = if v = 3 ∧ s < r then 4+candidateStrip k 2 r s else v%2 := by
  simp [blockValue, orderedBlockValue, hv, adjacentValue, quotientParity]

private theorem quotientOne_no_hit (k v r s w z t h : Int) (hk : 0 < k)
    (hv : 1 ≤ v) (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k)
    (hm : blockMove k 1 v r s w z t h) :
    blockValue k w z t h ≠ blockValue k 1 v r s := by
  rw [blockValue_quotientOne k v r s hv]
  obtain ⟨hw0,hz0,ht,hh,hm⟩ := hm
  have hsrc := Formula.candidateQuotientOne_ge_two k v r s hk hr.1 hs.1
  rcases hm with ⟨hw,he,hsh⟩ | ⟨hz,he,hsh⟩
  · have hw' : w = 0 := by omega
    subst w; subst t
    rw [hw']
    rw [blockValue_quotientZero k z r h hz0]
    unfold CastleNim.Block.IsBlockShift at hsh
    split
    · rename_i hz
      have hv' : v = 1 ∨ v = 2 := by omega
      rcases hv' with hv' | hv' <;> subst v <;> simp only [candidateQuotientOne, Int.reduceEq, ite_true, ite_false] at *
      · omega
      · repeat' first | omega | split
    · omega
  · subst z; subst h
    unfold CastleNim.Block.IsBlockShift at hsh
    have hw' : w = 0 ∨ w = 1 ∨ w = 2 := by omega
    rcases hw' with hw' | hw' | hw' <;> subst w
    · rw [blockValue_quotientZero k (v-1) t s (by omega)]
      split
      · rename_i he
        have hv' : v = 2 := by omega
        subst v
        simp only [candidateQuotientOne, Int.reduceEq, ite_false, ite_true]
        repeat' first | omega | split
      · omega
    · by_cases hv1 : v = 1
      · subst v
        have he : blockValue k 1 (1-1) t s = blockValue k 0 1 s t := by rfl
        rw [he, blockValue_quotientZero k 1 s t (by omega)]
        simp only [candidateQuotientOne, ite_true]
        split <;> omega
      · rw [blockValue_quotientOne k (v-1) t s (by omega)]
        unfold candidateQuotientOne
        repeat' first | omega | split
    · by_cases hv1 : v = 1
      · subst v
        have he : blockValue k 2 (1-1) t s = blockValue k 0 2 s t := by rfl
        rw [he, blockValue_quotientZero k 2 s t (by omega)]
        simp; omega
      · by_cases hv2 : v = 2
        · subst v
          have he : blockValue k 2 (2-1) t s = blockValue k 1 2 s t := by rfl
          rw [he, blockValue_quotientOne k 2 s t (by omega)]
          unfold candidateQuotientOne
          repeat' first | omega | split
        · rw [blockValue_quotientOne_two k (v-1) t s (by omega)]
          split
          · rename_i he
            have hn := Formula.candidateStrip_nonneg k 2 t s hk
            have hv4 : v = 4 := by omega
            subst v
            unfold candidateQuotientOne
            repeat' first | omega | split
          · omega

private theorem quotientOne_witness (k v r s m : Int) (hk : 0 < k)
    (hv : 1 ≤ v) (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k)
    (ho : v = 1 → r ≤ s) (hm0 : 0 ≤ m)
    (hm : m < blockValue k 1 v r s) :
    ∃ w z t h, blockMove k 1 v r s w z t h ∧
      lexLE w t v s ∧ lexLE z h v s ∧ blockValue k w z t h = m := by
  rw [blockValue_quotientOne k v r s hv] at hm
  by_cases hv1 : v = 1
  · subst v
    have hrs := ho rfl
    simp [candidateQuotientOne, Int.max_eq_right hrs] at hm
    by_cases hmz : m = 0
    · refine ⟨0,0,r,s,?_,?_,?_,?_⟩ <;> first | (unfold blockMove CastleNim.Block.IsBlockShift; omega) | (unfold lexLE; omega) | skip
      rw [blockValue_quotientZero k 0 r s (by omega)]; simp [hmz]
    let t := if m = 1 then s else m-2
    have ht : 0 ≤ t ∧ t ≤ s := by dsimp [t]; split <;> omega
    refine ⟨1,0,t,s,?_,?_,?_,?_⟩ <;> first | (unfold blockMove CastleNim.Block.IsBlockShift; omega) | (unfold lexLE; omega) | skip
    change blockValue k 0 1 s t = m
    rw [blockValue_quotientZero k 1 s t (by omega)]
    dsimp [t]
    repeat' first | omega | split
  by_cases hm01 : m ≤ 1
  · by_cases hp : m = v%2
    · refine ⟨0,v,r,0,?_,?_,?_,?_⟩ <;> first | (unfold blockMove CastleNim.Block.IsBlockShift; omega) | (unfold lexLE; omega) | skip
      rw [blockValue_quotientZero k v r 0 (by omega)]; simp [hv1, hp]
    · refine ⟨0,v-1,r,k-1,?_,?_,?_,?_⟩ <;> first | (unfold blockMove CastleNim.Block.IsBlockShift; omega) | (unfold lexLE; omega) | skip
      rw [blockValue_quotientZero k (v-1) r (k-1) (by omega)]
      rw [ite_eq_right (by omega)]; omega
  by_cases hv2 : v = 2
  · subst v
    simp only [candidateQuotientOne, Int.reduceEq, ite_false, ite_true] at hm
    have hcase : (2 ≤ s ∧ s < r ∧ m < s+1) ∨
        (s ≤ 1 ∧ (s < r ∨ (r=0 ∧ s=0)) ∧ m < k+3-s) := by
      repeat' first | omega | split at hm
    by_cases hcross : (0 < s ∧ m = 2) ∨ 2 ≤ s ∨ m = k+2
    · 
      let t := if m = 2 then s else if m = k+2 then 0 else m-1
      have ht : 0 ≤ t ∧ t ≤ s ∧ t < r := by
        dsimp [t]
        repeat' first | omega | split | split at hm
      refine ⟨2,1,t,s,?_,?_,?_,?_⟩ <;> first | (unfold blockMove CastleNim.Block.IsBlockShift; omega) | (unfold lexLE; omega) | skip
      change blockValue k 1 2 s t = m
      rw [blockValue_quotientOne k 2 s t (by omega)]
      dsimp [t]
      simp only [candidateQuotientOne, Int.reduceEq, ite_false, ite_true]
      repeat' first | omega | split
    · refine ⟨1,1,m-2,s,?_,?_,?_,?_⟩ <;> first | (unfold blockMove CastleNim.Block.IsBlockShift; omega) | (unfold lexLE; omega) | skip
      rw [blockValue_quotientOne k 1 (m-2) s (by omega)]
      simp [candidateQuotientOne, Int.max_eq_left (show s ≤ m-2 by omega)]
  
  let t := if v = 3 then (if m = 2 then 0 else 3) else r
  have ht : 0 ≤ t ∧ t < k := by
    dsimp [t]; unfold candidateQuotientOne at hm
    repeat' first | omega | split | split at hm
  refine ⟨1,v-1,t,s,?_,?_,?_,?_⟩ <;> first | (unfold blockMove CastleNim.Block.IsBlockShift; omega) | (unfold lexLE; omega) | skip
  rw [blockValue_quotientOne k (v-1) t s (by omega)]
  dsimp [t]
  unfold candidateQuotientOne at hm ⊢
  repeat' first | omega | split at hm | split

theorem mex_at_source_height_quotient_one (k v r s : Int) (hk : 0 < k) (hv : 1 ≤ v)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) (ho : v=1 → r ≤ s) :
    Block.MexAtSourceHeight k 1 v r s :=
  ⟨fun w z t h hm => quotientOne_no_hit k v r s w z t h hk hv hr hs hm,
    fun m hm0 hm => quotientOne_witness k v r s m hk hv hr hs ho hm0 hm⟩

end CastleNim.Block.NonStrip
