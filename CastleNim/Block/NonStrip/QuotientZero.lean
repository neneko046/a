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
