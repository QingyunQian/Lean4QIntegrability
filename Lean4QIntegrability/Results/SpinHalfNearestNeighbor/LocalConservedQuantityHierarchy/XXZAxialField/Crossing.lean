module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.Transfer

/-! Crossing and anisotropy inversion for the finite six-vertex transfer. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open Matrix
open XXX (Spin Aux)

private def flip : Aux := !![0, 1; -1, 0]

private theorem flip_inverse : -flip * flip = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [flip, Matrix.mul_apply, Fin.sum_univ_two]

private theorem flip_vertex (q z : ℂ) (hq : q ≠ 0) (hz : z ≠ 0) (s t : Spin) :
    flip * vertex q z t s = (-q * z ^ 2) • (vertex q (q * z)⁻¹ s t * flip) := by
  ext i j
  fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;>
    simp [flip, vertex, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hq, hz] <;> ring

private theorem flip_row (q z : ℂ) (hq : q ≠ 0) (hz : z ≠ 0) (N : ℕ) (s t : Fin N → Spin) :
    flip * rowMonodromy q z N t s =
      ((-q * z ^ 2) ^ N) • (rowMonodromy q (q * z)⁻¹ N s t * flip) := by
  induction N with
  | zero => simp [rowMonodromy]
  | succ N ih =>
    rw [rowMonodromy, rowMonodromy, ← Matrix.mul_assoc, flip_vertex q z hq hz, Matrix.smul_mul,
      Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc, smul_smul, pow_succ' (-q * z ^ 2) N]

private theorem map_row (q z : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    (rowMonodromy q z N s t).map (starRingEnd ℂ) = rowMonodromy (star q) (star z) N s t := by
  induction N with
  | zero => simp [rowMonodromy, Matrix.map_one]
  | succ N ih =>
    rw [rowMonodromy, rowMonodromy, Matrix.map_mul, ih]
    congr 1
    ext a b
    simp only [Matrix.map_apply, vertex, map_add, apply_ite, map_zero]
    split_ifs <;> simp

/-- On a nonzero spectral chart, the adjoint is the transfer at the crossed
spectral parameter and conjugated anisotropy. The scalar retains the parity of N. -/
theorem transfer_conjTranspose (q z : ℂ) (hq : q ≠ 0) (hz : z ≠ 0) (N : ℕ) :
    (transfer q N z).conjTranspose = ((-star q * star z ^ 2) ^ N) •
      transfer (star q) N (star q * star z)⁻¹ := by
  ext s t
  have sq : star q ≠ 0 := by simpa using hq
  have sz : star z ≠ 0 := by simpa using hz
  have e := congrArg (fun A : Aux => (-flip * A).trace) (flip_row (star q) (star z) sq sz N s t)
  change (-flip * (flip * _)).trace = (-flip * (_ • (_ * flip))).trace at e
  rw [← Matrix.mul_assoc, flip_inverse, one_mul, Matrix.mul_smul, Matrix.trace_smul,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    show flip * -flip = 1 from mul_eq_one_comm.mp flip_inverse, one_mul] at e
  rw [← map_row] at e
  simpa only [transfer, Matrix.trace, Matrix.diag, Matrix.map_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, star_sum, starRingEnd_apply] using e

private theorem reciprocal_vertex (q z : ℂ) (hq : q ≠ 0) (hz : z ≠ 0) (s t : Spin) :
    vertex q⁻¹ z s t = (-(z ^ 2) / q ^ 2) • vertex q z⁻¹ s t := by
  ext a b
  simp only [vertex, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> field_simp [hq, hz] <;> ring

/-- Inverting the anisotropy inverts the spectral parameter up to the displayed scalar. -/
theorem transfer_reciprocal (q z : ℂ) (hq : q ≠ 0) (hz : z ≠ 0) (N : ℕ) :
    transfer q⁻¹ N z = ((-(z ^ 2) / q ^ 2) ^ N) • transfer q N z⁻¹ := by
  have rows (s t : Fin N → Spin) : rowMonodromy q⁻¹ z N s t =
      ((-(z ^ 2) / q ^ 2) ^ N) • rowMonodromy q z⁻¹ N s t := by
    induction N with
    | zero => simp [rowMonodromy]
    | succ N ih =>
      rw [rowMonodromy, rowMonodromy, reciprocal_vertex q z hq hz, ih,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ' (-(z ^ 2) / q ^ 2) N]
  ext s t
  change Matrix.trace (rowMonodromy q⁻¹ z N s t) = _
  rw [rows, Matrix.trace_smul]
  rfl

private theorem continuous_transfer (N : ℕ) :
    Continuous (fun x : ℂ × ℂ => transfer x.1 N x.2) := by
  have rows (s t : Fin N → Spin) : Continuous (fun x : ℂ × ℂ => rowMonodromy x.1 x.2 N s t) := by
    induction N with
    | zero => exact continuous_const
    | succ N ih =>
      apply Continuous.matrix_mul _ (ih _ _)
      apply continuous_matrix
      intro a b
      simp only [vertex]
      split_ifs <;> fun_prop
  exact continuous_matrix fun s t => (rows s t).matrix_trace

private theorem commute_adjoint_nonzero (q : ℂ) (hq : q ≠ 0)
    (physical : star q = q ∨ star q = q⁻¹) (N : ℕ) (u v : ℂ) :
    Commute (transfer q N u) (transfer q N v).conjTranspose := by
  have direct (z : ℂ) (hz : z ≠ 0) : Commute (transfer q N u) (transfer q N z).conjTranspose := by
    rw [transfer_conjTranspose q z hq hz]
    apply Commute.smul_right
    rcases physical with realq | reciprocal
    · rw [realq]
      exact transfer_commute _ _ _ _
    · rw [reciprocal, transfer_reciprocal q _ hq (by simp [hq, hz])]
      exact (transfer_commute _ _ _ _).smul_right _
  have cont : Continuous (fun z => (transfer q N z).conjTranspose) :=
    ((continuous_transfer N).comp (continuous_const.prodMk continuous_id)).matrix_conjTranspose
  have eq : Set.EqOn (fun z => transfer q N u * (transfer q N z).conjTranspose)
      (fun z => (transfer q N z).conjTranspose * transfer q N u) (Set.univ \ (↑({0} : Finset ℂ) : Set ℂ)) :=
    fun z hz => (direct z (by simpa using hz.2)).eq
  exact eq.closure (continuous_const.mul cont) (cont.mul continuous_const)
    ((dense_univ.sdiff_finset ({0} : Finset ℂ)) v)

/-- All real anisotropies, including q=0 and the isotropic degeneracies, give
transfers commuting with each other's adjoints at every complex spectral parameter. -/
theorem transfer_commute_adjoint_real (q : ℝ) (N : ℕ) (u v : ℂ) :
    Commute (transfer q N u) (transfer q N v).conjTranspose := by
  have cont (z : ℂ) : Continuous (fun x : ℝ => transfer x N z) :=
    (continuous_transfer N).comp (Complex.continuous_ofReal.prodMk continuous_const)
  have eq : Set.EqOn (fun x : ℝ => transfer x N u * (transfer x N v).conjTranspose)
      (fun x : ℝ => (transfer x N v).conjTranspose * transfer x N u)
      (Set.univ \ (↑({0} : Finset ℝ) : Set ℝ)) := by
    intro x hx
    apply commute_adjoint_nonzero _ _ (Or.inl (by simp))
    exact_mod_cast (show x ≠ 0 by simpa using hx.2)
  exact eq.closure ((cont u).mul (cont v).matrix_conjTranspose)
    ((cont v).matrix_conjTranspose.mul (cont u)) ((dense_univ.sdiff_finset ({0} : Finset ℝ)) q)

/-- Unit-circle anisotropy also gives all-parameter adjoint commutation. -/
theorem transfer_commute_adjoint_unit (q : ℂ) (unit : star q * q = 1) (N : ℕ) (u v : ℂ) :
    Commute (transfer q N u) (transfer q N v).conjTranspose := by
  have hq : q ≠ 0 := by rintro rfl; simp at unit
  exact commute_adjoint_nonzero q hq (Or.inr (by field_simp; exact unit)) N u v

/-- For every solution of the physical real-Δ parameter equation, all periodic
transfers commute with all their adjoints, even at singular spectral parameters. -/
theorem transfer_commute_adjoint_of_real_ratio (Δ : ℝ) (q : ℂ) (relation : q ^ 2 + 1 = 2 * q * Δ)
    (N : ℕ) (u v : ℂ) : Commute (transfer q N u) (transfer q N v).conjTranspose := by
  have hq : q ≠ 0 := by rintro rfl; simp at relation
  have conjRel : (star q) ^ 2 + 1 = 2 * (star q) * (Δ : ℂ) := by
    simpa [map_ofNat] using congrArg (starRingEnd ℂ) relation
  have factors : (star q - q) * (star q * q - 1) = 0 := by
    linear_combination q * conjRel - star q * relation
  rcases mul_eq_zero.mp factors with realq | unit
  · exact commute_adjoint_nonzero q hq (Or.inl (sub_eq_zero.mp realq)) N u v
  · exact transfer_commute_adjoint_unit q (sub_eq_zero.mp unit) N u v

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
