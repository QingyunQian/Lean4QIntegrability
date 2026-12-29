module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ReshetikhinCondition

/-! Two-site operators for the periodic spin-one Hecke representations.
The site order is (+, 0, −). A difference of consecutive sites can be added
to the density without affecting its sum on a ring. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)

noncomputable section

abbrev Bond := Op (Fin 3) (Fin 2)

/-- Symmetric distribution of the field and an oriented difference of Z terms. -/
def gauged (p : Parameters) (g : ℂ) : Bond :=
  bondDensity p + (1 / 2 : ℂ) • (Op.site (potential p) (0 : Fin 2) + Op.site (potential p) 1) +
    g • (Op.site (Spin.sz 2) (0 : Fin 2) - Op.site (Spin.sz 2) 1)

/-- Outer product of the vector supported on the three opposite pairs. -/
def singlet (w : Fin 3 → ℂ) : Bond :=
  Matrix.of fun x y =>
    if x 1 = Fin.rev (x 0) ∧ y 1 = Fin.rev (y 0) then w (x 0) * w (y 0) else 0

/-- Oriented exchange on distinct colours, zero on equal colours. -/
def perK (q : ℂ) : Bond :=
  Matrix.of fun x y =>
    if y 0 = y 1 then 0 else
      (if x 0 = y 0 ∧ x 1 = y 1 then (if y 0 < y 1 then q else q⁻¹) else 0) -
      (if x 0 = y 1 ∧ x 1 = y 0 then 1 else 0)

/-- The quadratic and cubic relations used for all three parameter domains. -/
structure Hecke (U : Bond) (z : ℂ) : Prop where
  square : U * U = z • U
  braid : leftBond U * rightBond U * leftBond U - rightBond U * leftBond U * rightBond U =
    leftBond U - rightBond U

end
end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
