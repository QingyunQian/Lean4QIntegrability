module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.FullRankField

/-! A nonnormal bond or a field off the chiral axis gives the Hokkyo obstruction. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.HokkyoNonintegrability

open Lean4QIntegrability.SpinHalfNearestNeighbor
open NoHigherLocalCharges.XXZAxialField (torque fieldVector)
open NoHigherLocalCharges.XYZZeroField (couplings)
open NoHigherLocalCharges.ChiralFullRankAxial (torque_entry crossMatrix)

/-- The skew part of a field-invariant exchange annihilates the field.
Its action on the field is the axial vector of the skew part of the torque. -/
private theorem axial_of_torque_zero {p : Parameters}
    (h : Matrix.of (torque (fieldVector p) (couplings p)) = 0) :
    (p.J - p.J.transpose).mulVec p.b = 0 := by
  have zero (i j : Fin 3) : (crossMatrix p.b * p.J - p.J * crossMatrix p.b) i j = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [← torque_entry]
    exact congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A i j) h
  funext i
  fin_cases i
  · have eq := sub_eq_zero.mpr ((zero 1 2).trans (zero 2 1).symm)
    simp [crossMatrix, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] at eq ⊢
    linear_combination eq
  · have eq := sub_eq_zero.mpr ((zero 2 0).trans (zero 0 2).symm)
    simp [crossMatrix, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] at eq ⊢
    linear_combination eq
  · have eq := sub_eq_zero.mpr ((zero 0 1).trans (zero 1 0).symm)
    simp [crossMatrix, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] at eq ⊢
    linear_combination eq

/-- On the entire nonaxial invertible chiral domain the three-site Hokkyo test holds. -/
public theorem periodicChiralFullRankNonaxial :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.chiralFullRankNonaxial := by
  obtain ⟨p, hp, _⟩ := NoHigherLocalCharges.ChiralNonnormal.hokkyoClaim.nonempty
  refine ⟨⟨p, hp⟩, fun q hq => NoHigherLocalCharges.RankTwoDifferentKernels.applicable_of_det hq.2.1, ?_⟩
  intro q hq
  rcases hq.2.2 with nonnormal | field
  · exact NoHigherLocalCharges.ChiralNonnormal.satisfies hq.2.1 nonnormal
  · exact NoHigherLocalCharges.FullRankField.satisfies_of_torque hq.2.1 (fun h => field (axial_of_torque_zero h))

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.HokkyoNonintegrability
