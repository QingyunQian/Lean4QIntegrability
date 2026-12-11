module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.UniformField

/-! Crossing relates the adjoint of the periodic spin-half transfer to the same family. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open Matrix

private def flip : Aux := !![0, 1; -1, 0]

private theorem flip_inverse : -flip * flip = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [flip, Matrix.mul_apply, Fin.sum_univ_two]

private theorem flip_vertex (u : ℂ) (s t : Spin) :
    flip * (vertex u t s).map (starRingEnd ℂ) = -vertex (-star u - 1) s t * flip := by
  ext i j
  fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;>
    simp [flip, vertex, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem flip_row (N : ℕ) (u : ℂ) (s t : Fin N → Spin) :
    flip * (rowMonodromy u N t s).map (starRingEnd ℂ) =
      ((-1 : ℂ) ^ N) • (rowMonodromy (-star u - 1) N s t * flip) := by
  induction N with
  | zero => simp [rowMonodromy, Matrix.map_one]
  | succ N ih =>
    rw [rowMonodromy, rowMonodromy, Matrix.map_mul, ← Matrix.mul_assoc, flip_vertex,
      Matrix.mul_assoc, ih, Matrix.mul_smul, neg_mul, ← Matrix.mul_assoc, pow_succ]
    simp

/-- Spin-half crossing, including odd lengths and complex spectral parameters. -/
theorem transfer_conjTranspose (N : ℕ) (u : ℂ) :
    (transfer N u).conjTranspose = ((-1 : ℂ) ^ N) • transfer N (-star u - 1) := by
  ext s t
  have e := congrArg (fun A : Aux => (-flip * A).trace) (flip_row N u s t)
  change (-flip * (flip * _)).trace = (-flip * (_ • (_ * flip))).trace at e
  rw [← Matrix.mul_assoc, flip_inverse, one_mul, Matrix.mul_smul, Matrix.trace_smul,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    show flip * -flip = 1 from mul_eq_one_comm.mp flip_inverse, one_mul] at e
  simpa only [transfer, Matrix.trace, Matrix.diag, Matrix.map_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, star_sum, starRingEnd_apply] using e

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
