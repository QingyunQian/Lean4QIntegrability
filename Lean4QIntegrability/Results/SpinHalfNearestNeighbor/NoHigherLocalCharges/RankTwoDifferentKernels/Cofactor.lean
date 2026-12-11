module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! The cofactor matrix detects distinct left and right null lines. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor

private theorem cofactor_ne_zero (A : Matrix (Fin 3) (Fin 3) ℝ) (hr : A.rank = 2) :
    A.adjugate.transpose ≠ 0 := by
  intro zero
  have adj : A.adjugate = 0 := by simpa using congrArg Matrix.transpose zero
  obtain ⟨⟨i, j, k, l, minor⟩, _⟩ := rank_two_iff_minor_and_det.mp hr
  have coordinates : ∀ a b : Fin 3, ∃ r : Fin 3, ∃ u v : Fin 2,
      r.succAbove u = a ∧ r.succAbove v = b := by decide
  obtain ⟨r, a, b, rfl, rfl⟩ := coordinates i j
  obtain ⟨s, c, d, rfl, rfl⟩ := coordinates k l
  let B := A.submatrix r.succAbove s.succAbove
  have detB : B.det = 0 := by
    have cofactor := Matrix.adjugate_fin_succ_eq_det_submatrix A s r
    rw [adj, Matrix.zero_apply] at cofactor
    exact (mul_eq_zero.mp cofactor.symm).resolve_left (by positivity)
  have noMinor (M : Matrix (Fin 2) (Fin 2) ℝ) (h : M.det = 0) (i j k l : Fin 2) :
      M i k * M j l = M i l * M j k := by
    rw [Matrix.det_fin_two, sub_eq_zero] at h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp_all [mul_comm, eq_comm]
  exact minor (noMinor B detB a b c d)

/-- At rank two the cofactor image is the left null line. If the exchange
commuted with its cofactor, that line would also be the right null line. -/
public theorem not_commute_cofactor {p : Parameters} (hp : rankTwoDifferentKernels p) :
    ¬ Commute p.J p.J.adjugate.transpose := by
  classical
  let A := p.J
  let C := A.adjugate.transpose
  obtain ⟨rankA, different⟩ := hp
  change A.rank = 2 at rankA
  have detA := (rank_two_iff_minor_and_det.mp rankA).2
  have left : A.transpose * C = 0 := by
    simp [C, Matrix.adjugate_transpose, Matrix.mul_adjugate, detA]
  intro commute
  have right : A * C = 0 := by
    apply (Matrix.conjTranspose_mul_self_mul_eq_zero A C).mp
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, mul_assoc, commute.eq,
      ← mul_assoc, left, zero_mul]
  have positive : 0 < C.rank := by
    rw [rank_pos_iff_entry]
    by_contra! zero
    exact cofactor_ne_zero A rankA (Matrix.ext zero)
  have range_eq_ker (B : Matrix (Fin 3) (Fin 3) ℝ) (rankB : B.rank = 2)
      (zero : B * C = 0) : LinearMap.range C.mulVecLin = LinearMap.ker B.mulVecLin := by
    have dimensions : B.rank + Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 3 := by
      simpa [Matrix.rank] using B.mulVecLin.finrank_range_add_finrank_ker
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v, rfl⟩
      change B.mulVec (C.mulVec v) = 0
      rw [Matrix.mulVec_mulVec, zero, Matrix.zero_mulVec]
    · change Module.finrank ℝ _ ≤ C.rank
      omega
  apply different
  intro v
  change v ∈ LinearMap.ker A.mulVecLin ↔ v ∈ LinearMap.ker A.transpose.mulVecLin
  rw [← range_eq_ker A rankA right,
    ← range_eq_ker A.transpose (by simpa using rankA) left]

/-- The symmetric part of the exchange already fails to commute with its
cofactor, since the transpose commutes with its own adjugate. -/
public theorem symmetric_part_not_commute_cofactor {p : Parameters} (hp : rankTwoDifferentKernels p) :
    ¬ Commute ((2 : ℝ)⁻¹ • (p.J + p.J.transpose)) p.J.adjugate.transpose := by
  intro comm
  have sum := comm.smul_left (2 : ℝ)
  rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at sum
  have trans : Commute p.J.transpose p.J.adjugate.transpose := by
    rw [Matrix.adjugate_transpose]
    exact (Matrix.mul_adjugate _).trans (Matrix.adjugate_mul _).symm
  exact not_commute_cofactor hp (by simpa using sum.sub_left trans)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
