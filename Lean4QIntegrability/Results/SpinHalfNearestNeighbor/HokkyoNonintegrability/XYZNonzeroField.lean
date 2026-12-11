module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.FullRankField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField

/-! A real skew-symmetric matrix commuting with a simple-spectrum symmetric exchange
must vanish. Thus every nonzero uniform field produces the full-rank torque obstruction. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.HokkyoNonintegrability

open Lean4QIntegrability.SpinHalfNearestNeighbor
open NoHigherLocalCharges.XXZAxialField (torque fieldVector)
open NoHigherLocalCharges.XYZZeroField (couplings)
open NoHigherLocalCharges.ChiralFullRankAxial (torque_entry crossMatrix)

private theorem xyz_torque {p : Parameters} (hp : xyzNonzeroField p) :
    Matrix.of (torque (fieldVector p) (couplings p)) ≠ 0 := by
  classical
  intro zero
  let A := crossMatrix p.b
  have commute : A * p.J = p.J * A := by
    apply sub_eq_zero.mp
    ext i j
    apply Complex.ofReal_eq_zero.mp
    rw [← torque_entry]
    exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) zero
  have skew : star A = -A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, crossMatrix]
  let herm := Matrix.isHermitian_iff_isSymm.mpr hp.1
  let frame := Unitary.conjStarAlgAut ℝ _ herm.eigenvectorUnitary
  have diag : frame.symm p.J = Matrix.diagonal herm.eigenvalues := by
    exact (congrArg frame.symm (diagonalize_real p herm)).trans (frame.symm_apply_apply _)
  have count : (Finset.univ.image herm.eigenvalues).card = (Finset.univ : Finset (Fin 3)).card := by
    rw [← roots_eq_image p herm]
    exact hp.2.2.1
  have unique := Finset.card_image_iff.mp count
  let B := frame.symm A
  have eq : B * Matrix.diagonal herm.eigenvalues = Matrix.diagonal herm.eigenvalues * B := by
    simpa only [map_mul, diag, B] using congrArg frame.symm commute
  have skewB : star B = -B := by
    rw [← map_star, skew, map_neg]
  have vanishes : B = 0 := by
    ext i j
    by_cases same : i = j
    · subst j
      have entry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i) skewB
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial, Matrix.neg_apply] at entry
      change B i i = 0
      linarith
    · have diff : herm.eigenvalues j ≠ herm.eigenvalues i :=
        fun e => same (unique (Finset.mem_univ _) (Finset.mem_univ _) e).symm
      have entry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) eq
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at entry
      have product : B i j * (herm.eigenvalues j - herm.eigenvalues i) = 0 := by
        linear_combination entry
      exact (mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr diff)
  have noField : A = 0 := frame.symm.injective (vanishes.trans (map_zero frame.symm).symm)
  apply hp.2.2.2
  funext i
  fin_cases i
  · exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 1) noField
  · exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) noField
  · exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) noField

/-- Every periodic simple-spectrum XYZ chain in a nonzero uniform field satisfies Hokkyo's
three-site exclusion on all sufficiently large rings. -/
public theorem periodicXYZNonzeroField :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.xyzNonzeroField where
  nonempty := by
    obtain ⟨p, hp⟩ := NoHigherLocalCharges.periodicXYZZeroField.nonempty
    refine ⟨{p with b := ![1, 0, 0]}, hp.1, hp.2.1, hp.2.2.1, ?_⟩
    intro eq
    have := congrFun eq 0
    norm_num at this
  applicable _ hp := NoHigherLocalCharges.RankTwoDifferentKernels.applicable_of_det
    (rank_three_iff_det_ne_zero.mp hp.2.1)
  satisfies _ hp := NoHigherLocalCharges.FullRankField.satisfies_of_torque
    (rank_three_iff_det_ne_zero.mp hp.2.1) (xyz_torque hp)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.HokkyoNonintegrability
