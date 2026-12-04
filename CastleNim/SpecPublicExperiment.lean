import CastleNim.SpecExperiment

namespace CastleNim.SpecExperiment

-- The candidate's specification uses the two circular endpoints directly.
def circularLabel (k q r s : Int) : Int :=
  if q=2 then initialLabel k r s else
    let L := k+2
    let x := (q-s-3)%L
    let y := (q-r-4)%L
    let a := min x y
    let b := max x y
    laterLabel k q a (b-a) (L-b)

theorem circularLabel_eq (k q r s : Int) (hq : 2≤q) (hs : 0≤s) (hrs : s<r) (hr : r<k) :
    circularLabel k q r s = stripOffset k q r s := by
  rw [← stripLabel_eq k q r s hq hs hrs hr]
  unfold circularLabel stripLabel
  by_cases h : q=2
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]
    rw [show q-r-4=q-s-3-(r-s+1) by omega]
    let L := k+2
    let raw := q-s-3
    let hgap := r-s+1
    let z := raw % L
    have hL : 0 < L := by dsimp [L]; omega
    have hz0 : 0 ≤ z := Int.emod_nonneg raw (by omega)
    have hzU : z < L := Int.emod_lt_of_pos raw hL
    have hmod : (raw-hgap)%L = (z-hgap)%L := (Int.emod_sub_emod raw L hgap).symm
    change laterLabel k q (min z ((raw-hgap)%L))
      (max z ((raw-hgap)%L) - min z ((raw-hgap)%L)) (L-max z ((raw-hgap)%L)) =
      laterLabel k q (if z<hgap then z else z-hgap)
        (if z<hgap then L-hgap else hgap)
        (L-(if z<hgap then z else z-hgap)-(if z<hgap then L-hgap else hgap))
    rw [hmod, emod_centered L (z-hgap) (by dsimp [hgap,L] at *; omega) (by dsimp [hgap,L] at *; omega)]
    by_cases hz : z<hgap
    · simp only [ite_eq_left hz, ite_eq_left (show z-hgap<0 by omega)]
      congr 1 <;> omega
    · simp only [ite_eq_right hz, ite_eq_right (show ¬ z-hgap<0 by omega)]
      congr 1 <;> omega

def blockLabel (k u v r s : Int) : Int :=
  if u=1 then quotientOneValue k v r s
  else if v=u+1 ∧ r>s then
    if u=0 then s+2 else 4+circularLabel k u r s
  else quotientParity u v

theorem blockLabel_eq (k u v r s : Int) (hu : 0≤u) (hs : 0≤s) (hr : r<k) :
    blockLabel k u v r s = orderedBlockValue k u v r s := by
  unfold blockLabel orderedBlockValue adjacentStripValue
  by_cases h1 : u=1
  · simp only [h1,ite_true]
  simp only [h1,ite_false]
  by_cases h : v=u+1 ∧ r>s
  · simp only [ite_eq_left h]
    by_cases h0 : u=0
    · simp only [ite_eq_left h0]
    · simp only [ite_eq_right h0, circularLabel_eq k u r s (by omega) hs h.2 hr]
  · simp only [ite_eq_right h]

def infiniteLabel (k a b : Int) : Int :=
  let x := min a b
  let y := max a b
  blockLabel k (x/k) (y/k) (x%k) (y%k)

theorem infiniteLabel_eq (k a b : Int) (hk : 0<k) (ha : 0≤a) (hb : 0≤b) :
    infiniteLabel k a b = infiniteGrundyFormulaInt k a b := by
  unfold infiniteLabel infiniteGrundyFormulaInt
  dsimp only
  apply blockLabel_eq
  · exact Int.ediv_nonneg (by omega) (by omega)
  · exact Int.emod_nonneg _ (by omega)
  · exact Int.emod_lt_of_pos _ hk

def infiniteFormula (k a b : Nat) : Nat := (infiniteLabel k a b).toNat

theorem infiniteFormula_eq (k a b : Nat) (hk : 0<k) :
    infiniteFormula k a b = infiniteGrundyFormula k a b := by
  unfold infiniteFormula infiniteGrundyFormula
  rw [infiniteLabel_eq _ _ _ (by omega) (by omega) (by omega)]

def boundaryLabel (k c a b : Int) : Int :=
  if a/k=2 ∧ b/k=3 then Finite.boundaryStripValue c (a%k) (b%k)
  else if a/k=3 ∧ b/k=2 then Finite.boundaryStripValue c (b%k) (a%k)
  else infiniteLabel k a b

theorem boundaryLabel_eq (k c a b : Int) (hk : 0<k) (ha : 0≤a) (hb : 0≤b) :
    boundaryLabel k c a b = Finite.boundaryValueInt k c a b := by
  unfold boundaryLabel Finite.boundaryValueInt
  rw [infiniteLabel_eq k a b hk ha hb]

def finiteFormula (k N a b : Nat) : Nat :=
  if 2≤k ∧ N=3*k+1 then (boundaryLabel k 0 a b).toNat
  else if 4≤k ∧ N=3*k+2 then (boundaryLabel k 1 a b).toNat
  else infiniteFormula k a b

theorem finiteFormula_eq (k N a b : Nat) (hk : 0<k) :
    finiteFormula k N a b = finiteGrundyFormula k N a b := by
  unfold finiteFormula finiteGrundyFormula Finite.boundaryValue
  rw [boundaryLabel_eq _ _ _ _ (by omega) (by omega) (by omega),
      boundaryLabel_eq _ _ _ _ (by omega) (by omega) (by omega), infiniteFormula_eq _ _ _ hk]
  rfl

end CastleNim.SpecExperiment
