import Init

namespace CastleNim

def ridgeOffset (pos n base : Int) : Int :=
  max base (pos+n+n%2+(if pos≤4 ∧ n≤2 then 2 else 0))

def stripBaseOffset (g n : Int) : Int :=
  if n ≤ 5 then n - 5 + max g 5 else n - 5

def earlyRidgeOffset (k q p : Int) : Int :=
  if q ≤ 5 then max (q + 2) (k - 4 + q % 2)
  else k - 4 + (if p = 5 then 2 else 0)

def positiveStripOffset (pos gap n : Int) (useBase : Prop) [Decidable useBase]
    (ridge : Int → Int) : Int :=
  let base := stripBaseOffset gap n
  if useBase then base
  else if pos = 1 then n
  else if n ≤ 4 ∧ min pos (gap - 4) = 2 then ridge base
  else base

def stripOffsetFromNormalized (k pos gap : Int) (special : Prop) [Decidable special]
    (positive : Int) : Int :=
  if k ≤ 3 then
    if pos = 0 then 1
    else if k = 3 ∧ pos = 1 ∧ gap = 2 then 2 else 0
  else if special then 3
  else if pos = 0 then 0
  else if k = 4 ∧ gap = 2 ∧ pos ≤ 2 then pos + 1
  else positive

def normalizeStrip (k raw h : Int) (F : Int → Int → Int → Int) : Int :=
  let L := k+2
  let z := raw % L
  let p := if z < h then z else z-h
  let g := if z < h then L-h else h
  F p g (L-p-g)

end CastleNim
