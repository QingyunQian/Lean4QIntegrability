module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField.Field
import Mathlib.LinearAlgebra.CrossProduct

/-! The axial field commutes with the exchange on a chiral full-rank bond. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial

open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters chiralFullRankAxial)
open XXZAxialField (fieldVector torque)
open XYZZeroField (couplings cross)

private def crossMatrix (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -v 2, v 1; v 2, 0, -v 0; -v 1, v 0, 0]

private def skewAxis (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1]

private theorem crossMatrix_skewAxis (A : Matrix (Fin 3) (Fin 3) ℝ) :
    crossMatrix (skewAxis A) = A - A.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix, skewAxis]

private theorem crossMatrix_smul (t : ℝ) (v : Fin 3 → ℝ) :
    crossMatrix (t • v) = t • crossMatrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix]

private theorem crossMatrix_mulVec (v w : Fin 3 → ℝ) :
    (crossMatrix v).mulVec w = crossProduct v w := by
  funext i
  fin_cases i <;>
    simp [crossMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

private theorem field_commutes {p : Parameters} (hp : chiralFullRankAxial p) :
    crossMatrix p.b * p.J = p.J * crossMatrix p.b := by
  have haxis : skewAxis p.J ≠ 0 := by
    intro hz
    have h := (crossMatrix_skewAxis p.J).symm
    rw [hz] at h
    have hzero : crossMatrix 0 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [crossMatrix]
    exact hp.1 (sub_eq_zero.mp (h.trans hzero)).symm
  have hcross : crossProduct (skewAxis p.J) p.b = 0 := by
    rw [← crossMatrix_mulVec, crossMatrix_skewAxis]
    exact hp.2.2.2
  have hdep := mt crossProduct_ne_zero_iff_linearIndependent.mpr (not_ne_iff.mpr hcross)
  rw [LinearIndependent.pair_iff' haxis, not_forall_not] at hdep
  obtain ⟨t, ht⟩ := hdep
  rw [← ht, crossMatrix_smul, crossMatrix_skewAxis, smul_mul_assoc, mul_smul_comm,
    sub_mul, mul_sub, hp.2.2.1]

private theorem torque_entry (p : Parameters) (d g : Fin 3) :
    torque (fieldVector p) (couplings p) d g =
      ↑((crossMatrix p.b * p.J - p.J * crossMatrix p.b) d g) := by
  fin_cases d <;> fin_cases g <;>
    simp [torque, fieldVector, couplings, cross, crossMatrix, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three] <;>
    ring

/-- An axial field has zero torque on a normal nonsymmetric exchange matrix. -/
theorem torque_eq_zero {p : Parameters} (hp : chiralFullRankAxial p) (d g : Fin 3) :
    torque (fieldVector p) (couplings p) d g = 0 := by
  rw [torque_entry, field_commutes hp, sub_self]
  simp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial
