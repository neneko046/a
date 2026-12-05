import CastleNim.Arithmetic

namespace CastleNim.Block

theorem div_mul_add_mod (k u r : Int) (hk : 0 < k)
    (hr0 : 0 ≤ r) (hrk : r < k) :
    (u * k + r) / k = u ∧ (u * k + r) % k = r := by
  apply (Int.ediv_emod_unique hk).2
  refine ⟨?_, hr0, hrk⟩
  simp only [Int.mul_comm, Int.add_comm]

theorem block_coord_lt_of_quotient_lt (k u v r s : Int) (hk : 0 < k)
    (huv : u < v) (hrk : r < k) (hs0 : 0 ≤ s) :
    u * k + r < v * k + s := by
  have h := Int.mul_le_mul_of_nonneg_right (show u + 1 ≤ v by omega) (show 0 ≤ k by omega)
  rw [Int.add_mul, Int.one_mul] at h
  omega

def LexLE (u r v s : Int) : Prop := u < v ∨ (u = v ∧ r ≤ s)

theorem LexLE.trans {u r v s w t : Int}
    (h₁ : LexLE u r v s) (h₂ : LexLE v s w t) : LexLE u r w t := by
  unfold LexLE at *
  omega

theorem blockCoord_le_iff_lexLE (k u v r s : Int) (hk : 0 < k)
    (hr : 0 ≤ r ∧ r < k) (hs : 0 ≤ s ∧ s < k) :
    u * k + r ≤ v * k + s ↔ LexLE u r v s := by
  unfold LexLE
  rcases Int.lt_trichotomy u v with h | h | h
  · have hh := block_coord_lt_of_quotient_lt k u v r s hk h hr.2 hs.1
    omega
  · subst v; omega
  · have hh := block_coord_lt_of_quotient_lt k v u s r hk h hs.2 hr.1
    omega

end CastleNim.Block
