import CastleNim.Block.Mex

namespace CastleNim.Block.NonStrip

private theorem quotientZero_no_hit (k v r s w z t h : Int) (hk : 0 < k)
    (hv : 0 ≤ v) (hs : 0 ≤ s ∧ s < k)
    (hm : IsBlockMove k 0 v r s w z t h) :
    blockValue k w z t h ≠ blockValue k 0 v r s := by
  rw [blockValue_quotientZero k v r s hv]
  obtain ⟨hw,hz,ht,hh,hm⟩ := hm
  rcases hm with ⟨he,_,_⟩ | ⟨he,he',hshift⟩
  · omega
  subst z; subst h
  unfold CastleNim.Block.IsBlockShift at hshift
  have hw' : w=0 ∨ w=1 := by omega
  rcases hw' with hw' | hw' <;> subst w
  · rw [blockValue_quotientZero k (v-1) t s (by omega)]
    repeat' first | omega | split
  · by_cases hv1 : v=1
    · subst v
      change blockValue k 0 1 s t ≠ _
      rw [blockValue_quotientZero k 1 s t (by omega)]
      repeat' first | omega | split
    · rw [blockValue_quotientOne k (v-1) t s (by omega)]
      have hge := Formula.quotientOneValue_ge_two k (v-1) t s hk ht.1 hs.1
      rw [ite_eq_right (by omega)]
      omega

private theorem quotientZero_witness (k v r s m : Int) (hv : 0 ≤ v)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k)
    (hm0 : 0 ≤ m) (hm : m < blockValue k 0 v r s) :
    ∃ w z t h, IsBlockMove k 0 v r s w z t h ∧
      LexLE w t v s ∧ LexLE z h v s ∧ blockValue k w z t h = m := by
  rw [blockValue_quotientZero k v r s hv] at hm
  by_cases hv1 : v=1
  · subst v
    by_cases hmz : m=0
    · refine ⟨0,0,r,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      rw [blockValue_quotientZero k 0 r s (by omega)]; simp [hmz]
    have hsr : s < r := by split at hm <;> omega
    have hmb : m < s+2 := by split at hm <;> omega
    let t := if m=1 then s else m-2
    have ht : 0 ≤ t ∧ t ≤ s ∧ t < r := by dsimp [t]; split <;> omega
    refine ⟨1,0,t,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
    change blockValue k 0 1 s t = m
    rw [blockValue_quotientZero k 1 s t (by omega)]
    dsimp [t]; repeat' first | omega | split
  · rw [ite_eq_right (by omega)] at hm
    have hv2 : 3 ≤ v := by omega
    refine ⟨0,v-1,r,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
    rw [blockValue_quotientZero k (v-1) r s (by omega), ite_eq_right (by omega)]
    omega

theorem mex_at_source_height_quotient_zero (k v r s : Int) (hk : 0 < k) (hv : 0 ≤ v)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) : Block.MexAtSourceHeight k 0 v r s :=
  ⟨fun w z t h hm => quotientZero_no_hit k v r s w z t h hk hv hs hm,
    fun m hm0 hm => quotientZero_witness k v r s m hv hr hs hm0 hm⟩

end CastleNim.Block.NonStrip

namespace CastleNim.Block.NonStrip

private theorem blockValue_quotientOne_two (k v r s : Int) (hv : 2 ≤ v) :
    blockValue k 2 v r s = if v = 3 ∧ s < r then 4+stripOffset k 2 r s else v%2 := by
  simp [blockValue, orderedBlockValue, hv, adjacentStripValue, quotientParity]

private theorem quotientOne_no_hit (k v r s w z t h : Int) (hk : 0 < k)
    (hv : 1 ≤ v) (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k)
    (hm : IsBlockMove k 1 v r s w z t h) :
    blockValue k w z t h ≠ blockValue k 1 v r s := by
  rw [blockValue_quotientOne k v r s hv]
  obtain ⟨hw0,hz0,ht,hh,hm⟩ := hm
  have hsrc := Formula.quotientOneValue_ge_two k v r s hk hr.1 hs.1
  rcases hm with ⟨hw,he,hsh⟩ | ⟨hz,he,hsh⟩
  · have hw' : w = 0 := by omega
    subst w; subst t
    rw [hw']
    rw [blockValue_quotientZero k z r h hz0]
    unfold CastleNim.Block.IsBlockShift at hsh
    split
    · rename_i hz
      have hv' : v = 1 ∨ v = 2 := by omega
      rcases hv' with hv' | hv' <;> subst v <;> simp only [quotientOneValue, Int.reduceEq, ite_true, ite_false] at *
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
        simp only [quotientOneValue, Int.reduceEq, ite_false, ite_true]
        repeat' first | omega | split
      · omega
    · by_cases hv1 : v = 1
      · subst v
        have he : blockValue k 1 (1-1) t s = blockValue k 0 1 s t := by rfl
        rw [he, blockValue_quotientZero k 1 s t (by omega)]
        simp only [quotientOneValue, ite_true]
        split <;> omega
      · rw [blockValue_quotientOne k (v-1) t s (by omega)]
        unfold quotientOneValue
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
          unfold quotientOneValue
          repeat' first | omega | split
        · rw [blockValue_quotientOne_two k (v-1) t s (by omega)]
          split
          · rename_i he
            have hn := Formula.stripOffset_nonneg k 2 t s hk
            have hv4 : v = 4 := by omega
            subst v
            unfold quotientOneValue
            repeat' first | omega | split
          · omega

private theorem quotientOne_witness (k v r s m : Int) (hk : 0 < k)
    (hv : 1 ≤ v) (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k)
    (ho : v = 1 → r ≤ s) (hm0 : 0 ≤ m)
    (hm : m < blockValue k 1 v r s) :
    ∃ w z t h, IsBlockMove k 1 v r s w z t h ∧
      LexLE w t v s ∧ LexLE z h v s ∧ blockValue k w z t h = m := by
  rw [blockValue_quotientOne k v r s hv] at hm
  by_cases hv1 : v = 1
  · subst v
    have hrs := ho rfl
    simp [quotientOneValue, Int.max_eq_right hrs] at hm
    by_cases hmz : m = 0
    · refine ⟨0,0,r,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      rw [blockValue_quotientZero k 0 r s (by omega)]; simp [hmz]
    let t := if m = 1 then s else m-2
    have ht : 0 ≤ t ∧ t ≤ s := by dsimp [t]; split <;> omega
    refine ⟨1,0,t,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
    change blockValue k 0 1 s t = m
    rw [blockValue_quotientZero k 1 s t (by omega)]
    dsimp [t]
    repeat' first | omega | split
  by_cases hm01 : m ≤ 1
  · by_cases hp : m = v%2
    · refine ⟨0,v,r,0,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      rw [blockValue_quotientZero k v r 0 (by omega)]; simp [hv1, hp]
    · refine ⟨0,v-1,r,k-1,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      rw [blockValue_quotientZero k (v-1) r (k-1) (by omega)]
      rw [ite_eq_right (by omega)]; omega
  by_cases hv2 : v = 2
  · subst v
    simp only [quotientOneValue, Int.reduceEq, ite_false, ite_true] at hm
    have hcase : (2 ≤ s ∧ s < r ∧ m < s+1) ∨
        (s ≤ 1 ∧ (s < r ∨ (r=0 ∧ s=0)) ∧ m < k+3-s) := by
      repeat' first | omega | split at hm
    by_cases hcross : (0 < s ∧ m = 2) ∨ 2 ≤ s ∨ m = k+2
    · 
      let t := if m = 2 then s else if m = k+2 then 0 else m-1
      have ht : 0 ≤ t ∧ t ≤ s ∧ t < r := by
        dsimp [t]
        repeat' first | omega | split | split at hm
      refine ⟨2,1,t,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      change blockValue k 1 2 s t = m
      rw [blockValue_quotientOne k 2 s t (by omega)]
      dsimp [t]
      simp only [quotientOneValue, Int.reduceEq, ite_false, ite_true]
      repeat' first | omega | split
    · refine ⟨1,1,m-2,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
      rw [blockValue_quotientOne k 1 (m-2) s (by omega)]
      simp [quotientOneValue, Int.max_eq_left (show s ≤ m-2 by omega)]
  
  let t := if v = 3 then (if m = 2 then 0 else 3) else r
  have ht : 0 ≤ t ∧ t < k := by
    dsimp [t]; unfold quotientOneValue at hm
    repeat' first | omega | split | split at hm
  refine ⟨1,v-1,t,s,?_,?_,?_,?_⟩ <;> first | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega) | (unfold LexLE; omega) | skip
  rw [blockValue_quotientOne k (v-1) t s (by omega)]
  dsimp [t]
  unfold quotientOneValue at hm ⊢
  repeat' first | omega | split at hm | split

theorem mex_at_source_height_quotient_one (k v r s : Int) (hk : 0 < k) (hv : 1 ≤ v)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) (ho : v=1 → r ≤ s) :
    Block.MexAtSourceHeight k 1 v r s :=
  ⟨fun w z t h hm => quotientOne_no_hit k v r s w z t h hk hv hr hs hm,
    fun m hm0 hm => quotientOne_witness k v r s m hk hv hr hs ho hm0 hm⟩

end CastleNim.Block.NonStrip

namespace CastleNim.Block.NonStrip

private theorem parity_successor_ne (k u v w z t h : Int) (hk : 0 < k)
    (hu : 2 ≤ u) (hwz : w ≤ z)
    (ht : 0 ≤ t ∧ t < k) (hh : 0 ≤ h ∧ h < k)
    (hstep : w = u-1 ∨ w = u+1 ∨ (w=u ∧ z=v-1)) :
    blockValue k w z t h ≠ quotientParity u v := by
  rw [blockValue, ite_eq_left hwz]
  unfold orderedBlockValue
  have hc := Formula.quotientParity_bounded u v
  by_cases hw : w=1
  · rw [ite_eq_left hw]
    have hU : u=2 := by omega
    have hZ : 1 ≤ z := by omega
    have hlow := Formula.quotientOneValue_ge_two k z t h hk ht.1 hh.1
    unfold quotientParity
    omega
  · rw [ite_eq_right hw]
    split
    · rename_i ha
      have hge : 4 ≤ adjacentStripValue k w t h := by
        have hnon := Formula.stripOffset_nonneg k w t h hk
        simp [adjacentStripValue, show w ≠ 0 by omega]
        omega
      omega
    · unfold quotientParity
      omega

theorem mex_at_source_height_parity (k u v r s : Int) (hk : 0 < k)
    (hu : 2 ≤ u) (huv : u ≤ v) (horder : u < v ∨ r ≤ s)
    (hd : ¬ (v = u+1 ∧ s < r))
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) : Block.MexAtSourceHeight k u v r s := by
  have hsrc := blockValue_eq_quotientParity k u v r s hu huv hd
  constructor
  · intro w z t h hmove
    rw [hsrc]
    obtain ⟨_,_,ht,hh,hm⟩ := hmove
    rcases hm with ⟨hw,he,hsh⟩ | ⟨hz,he,hsh⟩
    · rw [hw,he] at ⊢
      rw [he] at ht
      unfold CastleNim.Block.IsBlockShift at hsh
      exact parity_successor_ne k u v (u-1) z r h hk hu (by omega) ht hh (Or.inl rfl)
    · rw [hz,he] at ⊢
      rw [he] at hh
      unfold CastleNim.Block.IsBlockShift at hsh
      by_cases hwz : w ≤ v-1
      · exact parity_successor_ne k u v w (v-1) t s hk hu hwz ht hh (by omega)
      · by_cases hv : v = u
        · have hswap : blockValue k w (v-1) t s = blockValue k (v-1) w s t := by
            simp [blockValue, hwz, show v-1 ≤ w by omega]
          rw [hswap]
          exact parity_successor_ne k u v (v-1) w s t hk hu (by omega) hh ht (Or.inl (by omega))
        · have heq : v = u+1 ∧ w = u+1 ∧ t < s := by omega
          have hnon := Formula.stripOffset_nonneg k (v-1) s t hk
          have hc := Formula.quotientParity_bounded u v
          simp [blockValue, orderedBlockValue, show v-1 ≠ 1 by omega,
            show w = v-1+1 by omega, heq.2.2, adjacentStripValue, show v-1 ≠ 0 by omega]
          omega
  · intro m hm0 hm
    rw [hsrc] at hm
    unfold quotientParity at hm
    by_cases hB : m = 2*(u%2) + (u+v-1)%2
    · have hgt : u < v := by omega
      refine ⟨u,v-1,0,s,?_,?_,?_,?_⟩
      · unfold IsBlockMove CastleNim.Block.IsBlockShift; omega
      · unfold LexLE; omega
      · unfold LexLE; omega
      · rw [blockValue_eq_quotientParity k u (v-1) 0 s hu (by omega) (by omega)]
        unfold quotientParity; omega
    · have huodd : u%2 = 1 := by omega
      by_cases hA : m = (u+v)%2
      · refine ⟨u-1,v-1,r,k-1,?_,?_,?_,?_⟩
        · unfold IsBlockMove CastleNim.Block.IsBlockShift; omega
        · unfold LexLE; omega
        · unfold LexLE; omega
        · rw [blockValue_eq_quotientParity k (u-1) (v-1) r (k-1) (by omega) (by omega) (by omega)]
          unfold quotientParity; omega
      · let j := if u=v then r else 0
        have hj : 0 ≤ j ∧ j < k ∧ j ≤ s ∧ ¬ (v = (u-1)+1 ∧ j < r) := by
          dsimp [j]; split <;> omega
        refine ⟨u-1,v,r,j,?_,?_,?_,?_⟩
        · unfold IsBlockMove CastleNim.Block.IsBlockShift; omega
        · unfold LexLE; omega
        · unfold LexLE; omega
        · rw [blockValue_eq_quotientParity k (u-1) v r j (by omega) (by omega) hj.2.2.2]
          unfold quotientParity; omega

end CastleNim.Block.NonStrip

namespace CastleNim.Block.NonStrip

theorem mex_at_source_height (k u v r s : Int) (hk : 0 < k)
    (hu : 0 ≤ u) (huv : u ≤ v) (ho : u < v ∨ r ≤ s)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k)
    (hc : ¬ (2 ≤ u ∧ v = u+1 ∧ s < r)) : Block.MexAtSourceHeight k u v r s := by
  by_cases hu0 : u=0
  · subst u; exact mex_at_source_height_quotient_zero k v r s hk (by omega) hr hs
  by_cases hu1 : u=1
  · subst u; exact mex_at_source_height_quotient_one k v r s hk (by omega) hr hs (by omega)
  exact mex_at_source_height_parity k u v r s hk (by omega) huv ho (by omega) hr hs

end CastleNim.Block.NonStrip

namespace CastleNim.Block.NonStrip

theorem mex_at_witness_cap (k u v r s : Nat) (hk : 0 < k)
    (huv : u ≤ v) (hrk : r < k) (hsk : s < k)
    (hcase : ¬ (2 ≤ u ∧ v = u+1 ∧ s < r)) :
    MexAtWitnessCap k (u*k+r,v*k+s) := by
  by_cases ho : u=v ∧ s<r
  · obtain ⟨rfl,hrs⟩ := ho
    exact mexAtWitnessCap_swap k _ _ (Block.mex_at_witness_cap k u u s r hk hsk hrk
      (mex_at_source_height k u u s r (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)))
  · exact Block.mex_at_witness_cap k u v r s hk hrk hsk
      (mex_at_source_height k u v r s (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))

end CastleNim.Block.NonStrip
