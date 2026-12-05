import CastleNim.Game
import CastleNim.Block.Coordinates

namespace CastleNim.Block

theorem block_coord_eq_iff (k u v r s : Int) (hk : 0 < k)
    (hr0 : 0 ≤ r) (hrk : r < k) (hs0 : 0 ≤ s) (hsk : s < k) :
    u * k + r = v * k + s ↔ u = v ∧ r = s := by
  have hu := div_mul_add_mod k u r hk hr0 hrk
  have hv := div_mul_add_mod k v s hk hs0 hsk
  constructor
  · intro h
    have hq := congrArg (fun x : Int => x / k) h
    have hr := congrArg (fun x : Int => x % k) h
    rw [hu.1, hv.1] at hq
    rw [hu.2, hv.2] at hr
    exact ⟨hq, hr⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def IsBlockShift (u r w t : Int) : Prop :=
  (w = u - 1 ∧ r ≤ t) ∨ w = u ∨ (w = u + 1 ∧ t < r)

theorem isBlockShift_iff (k u r w t : Int) (hk : 0 < k)
    (hr0 : 0 ≤ r) (hrk : r < k) (ht0 : 0 ≤ t) (htk : t < k) :
    (-k ≤ w * k + t - (u * k + r) ∧ w * k + t - (u * k + r) < k) ↔
      IsBlockShift u r w t := by
  have hlo := blockCoord_le_iff_lexLE k (u - 1) w r t hk ⟨hr0, hrk⟩ ⟨ht0, htk⟩
  have hhi := blockCoord_le_iff_lexLE k (u + 1) w r t hk ⟨hr0, hrk⟩ ⟨ht0, htk⟩
  rw [Int.sub_mul, Int.one_mul] at hlo
  rw [Int.add_mul, Int.one_mul] at hhi
  unfold IsBlockShift LexLE at *
  omega

theorem intMove_blocks_iff (k u v r s w z t h : Int) (hk : 0 < k)
    (hr0 : 0 ≤ r) (hrk : r < k) (hs0 : 0 ≤ s) (hsk : s < k)
    (ht0 : 0 ≤ t) (htk : t < k) (hh0 : 0 ≤ h) (hhk : h < k) :
    IntPosition.IsMove k (u * k + r) (v * k + s) (w * k + t) (z * k + h) ↔
      (0 ≤ w * k + t ∧ 0 ≤ z * k + h) ∧
      ((w = u - 1 ∧ t = r ∧ IsBlockShift v s z h) ∨
       (z = v - 1 ∧ h = s ∧ IsBlockShift u r w t)) := by
  constructor
  · intro hm
    refine ⟨IntPosition.IsMove.target_nonneg _ _ _ _ _ hm, ?_⟩
    rcases hm with ⟨d, hd0, hd1, ha, hb, _, _⟩ | ⟨d, hd0, hd1, ha, hb, _, _⟩
    · have he : w * k + t = (u - 1) * k + r := by rw [ha, Int.sub_mul, Int.one_mul]; omega
      have hqr := (block_coord_eq_iff k w (u - 1) t r hk ht0 htk hr0 hrk).1 he
      exact Or.inl ⟨hqr.1, hqr.2, (isBlockShift_iff k v s z h hk hs0 hsk hh0 hhk).1
        (by constructor <;> omega)⟩
    · have he : z * k + h = (v - 1) * k + s := by rw [hb, Int.sub_mul, Int.one_mul]; omega
      have hqr := (block_coord_eq_iff k z (v - 1) h s hk hh0 hhk hs0 hsk).1 he
      exact Or.inr ⟨hqr.1, hqr.2, (isBlockShift_iff k u r w t hk hr0 hrk ht0 htk).1
        (by constructor <;> omega)⟩
  · rintro ⟨⟨hna, hnb⟩, hm⟩
    rcases hm with ⟨hw, ht, hshift⟩ | ⟨hz, hh, hshift⟩
    · have hd := (isBlockShift_iff k v s z h hk hs0 hsk hh0 hhk).2 hshift
      refine Or.inl ⟨z * k + h - (v * k + s), hd.1, hd.2, ?_, by omega, hna, hnb⟩
      rw [hw, ht, Int.sub_mul, Int.one_mul]; omega
    · have hd := (isBlockShift_iff k u r w t hk hr0 hrk ht0 htk).2 hshift
      refine Or.inr ⟨w * k + t - (u * k + r), hd.1, hd.2, by omega, ?_, hna, hnb⟩
      rw [hz, hh, Int.sub_mul, Int.one_mul]; omega

def IsBlockMove (k u v r s w z t h : Int) : Prop :=
  0 ≤ w ∧ 0 ≤ z ∧ (0 ≤ t ∧ t < k) ∧ (0 ≤ h ∧ h < k) ∧
  ((w = u - 1 ∧ t = r ∧ IsBlockShift v s z h) ∨
   (z = v - 1 ∧ h = s ∧ IsBlockShift u r w t))

private theorem coord_nonneg_iff (k w t : Int) (hk : 0 < k)
    (ht : 0 ≤ t ∧ t < k) : 0 ≤ w * k + t ↔ 0 ≤ w := by
  have hh := blockCoord_le_iff_lexLE k 0 w 0 t hk (by omega) ht
  simp only [Int.zero_mul, Int.zero_add, LexLE] at hh
  omega

theorem intMove_iff_isBlockMove (k u v r s w z t h : Int) (hk : 0 < k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k)
    (ht : 0 ≤ t ∧ t < k) (hh : 0 ≤ h ∧ h < k) :
    IntPosition.IsMove k (u * k + r) (v * k + s) (w * k + t) (z * k + h) ↔
      IsBlockMove k u v r s w z t h := by
  rw [intMove_blocks_iff k u v r s w z t h hk hr.1 hr.2 hs.1 hs.2 ht.1 ht.2 hh.1 hh.2,
    coord_nonneg_iff k w t hk ht, coord_nonneg_iff k z h hk hh]
  simp [IsBlockMove, ht, hh, and_assoc]

end CastleNim.Block
