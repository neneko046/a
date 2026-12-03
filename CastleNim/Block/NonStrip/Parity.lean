import CastleNim.Block.Mex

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
