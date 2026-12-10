module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Density
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! The Reshetikhin identity for a real normal exchange need not be reduced to
principal axes. For an oriented exchange the three-site double commutator has
three two-site contributions. The 1–3 contribution is the commutator of the
coupling matrix with a polynomial in its transpose. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial

open XYZZeroField
open ReshetikhinCondition (leftBond rightBond LocalIdentity)
open Lean4QIntegrability.SpinHalfNearestNeighbor (axis)
open Results.XXZ.NoHigherLocalCharges.ZeroField (word word_mul)

/-- Terms acting on the two outer spins with identity on the middle spin. -/
@[expose] public noncomputable def separated (A : Matrix (Fin 3) (Fin 3) ℂ) : Op (Fin 2) (Fin 3) :=
  ∑ i, ∑ j, A i j • word (axis i) .I (axis j)

/-- Each surviving Pauli word has one identity factor. On sites 1 and 3 the
scalar part of the transposed adjugate drops out of its commutator with A. -/
public theorem double_commutator (A : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅leftBond (exchange A) + rightBond (exchange A), ⁅leftBond (exchange A), rightBond (exchange A)⁆⁆ =
      rightBond (exchange ((4 : ℂ) • ((A.transpose * A).trace • A - A.transpose * A * A))) -
      leftBond (exchange ((4 : ℂ) • ((A.transpose * A).trace • A - A * A * A.transpose))) +
      separated ((8 : ℂ) • (A * (A.transpose * A.transpose - A.trace • A.transpose) -
        (A.transpose * A.transpose - A.trace • A.transpose) * A)) := by
  rw [bond_commutator, leftBond_exchange, rightBond_exchange, leftBond_exchange, rightBond_exchange]
  simp only [separated, Fin.sum_univ_three, axis_zero, axis_one, axis_two, triple, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.transpose_apply]
  simp only [Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, word_mul,
    Pauli.phase, Pauli.combine]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- A coupling that commutes with its transpose admits a single two-site
Reshetikhin witness on both bonds, also for nonsymmetric oriented exchange. -/
public theorem normal_localIdentity {A : Matrix (Fin 3) (Fin 3) ℂ} (normal : Commute A A.transpose) :
    LocalIdentity (exchange A) (exchange ((4 : ℂ) • ((A.transpose * A).trace • A - A.transpose * A * A))) := by
  have coeff := (normal.mul_right normal).sub_right (normal.smul_right A.trace)
  have both : A.transpose * A * A = A * A * A.transpose := by
    calc
      _ = A * A.transpose * A := by rw [normal.eq]
      _ = A * (A.transpose * A) := Matrix.mul_assoc _ _ _
      _ = A * A * A.transpose := by rw [← normal.eq, Matrix.mul_assoc]
  rw [LocalIdentity, double_commutator, coeff.eq, sub_self, smul_zero, ← both]
  simp [separated]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial
