module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.LogFront
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.Crossing
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.Hamiltonian

/-! Transfer commutation passes to the coefficients of the full normalized
matrix logarithm, including adjoint and physical Hamiltonian commutation. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin)
open Lean4QIntegrability.SpinHalfNearestNeighbor

private theorem inverse_commutes {N : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (pos : 0 < N)
    {K : Op Spin (Fin N)} (comm : Commute (transfer q N 1) K) : Commute (transfer q N 1)⁻¹ K := by
  let T := transfer q N 1
  have inv : T * T⁻¹ = 1 := by
    have e := normalizedPolynomial_eval q 0 N
    rw [add_zero] at e
    ext s t
    have c := congrFun (congrFun (transferCoeff_zero q hq N pos) s) t
    rw [transferCoeff, Matrix.map_apply, Polynomial.coeff_zero_eq_eval_zero] at c
    exact (congrFun (congrFun e s) t).symm.trans c
  have rev := mul_eq_one_comm.mp inv
  change T⁻¹ * K = K * T⁻¹
  calc
    _ = T⁻¹ * (K * T) * T⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, inv, mul_one]
    _ = _ := by rw [← comm.eq, ← Matrix.mul_assoc, rev, one_mul]

/-- Every symmetry of the unnormalized transfer at all spectral values is a
symmetry of each Taylor coefficient after normalization at the regular point. -/
theorem transferCoeff_commute_of_values {N : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (pos : 0 < N)
    (K : Op Spin (Fin N)) (h : ∀ z, Commute (transfer q N z) K) (k : ℕ) :
    Commute (transferCoeff q N k) K := by
  ext s t
  let P := normalizedPolynomial q N
  have eq : (P * K.map Polynomial.C) s t = (K.map Polynomial.C * P) s t := by
    apply Polynomial.funext
    intro u
    have comm := (h (1 + u)).mul_left (inverse_commutes q hq pos (h 1))
    have entry := congrArg (fun A : Op Spin (Fin N) => A s t) comm.eq
    rw [← normalizedPolynomial_eval] at entry
    simpa [P, Matrix.mul_apply, Polynomial.eval_finsetSum] using entry
  simpa [transferCoeff, P, Matrix.mul_apply, Polynomial.finsetSum_coeff] using congrArg (fun p => p.coeff k) eq

/-- All finite-logarithm coefficients inherit each common transfer symmetry. -/
theorem logCoeff_commute_of_values {N : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (pos : 0 < N)
    (K : Op Spin (Fin N)) (h : ∀ z, Commute (transfer q N z) K) (n : ℕ) :
    Commute (logCoeff q N n) K := by
  have unit (k : ℕ) : Commute (PowerSeries.coeff k (1 : PowerSeries (Op Spin (Fin N)))) K := by
    rw [PowerSeries.coeff_one]
    split <;> first | exact Commute.zero_left _ | exact Commute.one_left _
  have terms (r k : ℕ) : Commute (PowerSeries.coeff k ((transferSeries q N - 1) ^ r)) K := by
    induction r generalizing k with
    | zero => simpa only [pow_zero] using unit k
    | succ r ih =>
      rw [pow_succ', PowerSeries.coeff_mul]
      apply Commute.sum_left
      intro ij _
      apply Commute.mul_left _ (ih _)
      rw [map_sub, transferSeries, PowerSeries.coeff_mk]
      exact (transferCoeff_commute_of_values q hq pos K h _).sub_left (unit _)
  apply Commute.sum_left
  intro r _
  exact (terms _ _).smul_left _

theorem logCoeff_commute {N : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (pos : 0 < N) (m n : ℕ) :
    Commute (logCoeff q N m) (logCoeff q N n) :=
  logCoeff_commute_of_values q hq pos _ (fun u =>
    (logCoeff_commute_of_values q hq pos _ (fun v => transfer_commute q N v u) n).symm) m

/-- For real physical anisotropy the logarithmic family also commutes with
every adjoint, including when its spectral anisotropy lies on the unit circle. -/
theorem logCoeff_commute_adjoint {N : ℕ} (Δ : ℝ) (q : ℂ) (relation : q ^ 2 + 1 = 2 * q * Δ)
    (hq : q ^ 2 - 1 ≠ 0) (pos : 0 < N) (m n : ℕ) :
    Commute (logCoeff q N m) (logCoeff q N n).conjTranspose := by
  apply logCoeff_commute_of_values q hq pos
  intro z
  have comm := logCoeff_commute_of_values q hq pos _ (fun v =>
    transfer_commute_adjoint_of_real_ratio Δ q relation N v z) n
  unfold Commute SemiconjBy at *
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose comm

theorem logCoeff_commute_hamiltonian {N : ℕ} (hN : 2 ≤ N) (p : Parameters) (J K : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, K]) (hx : p.b 0 = 0) (hy : p.b 1 = 0)
    (q : ℂ) (nz : q ≠ 0) (reg : q ^ 2 ≠ 1) (weights : 2 * q * (K : ℂ) = (q ^ 2 + 1) * (J : ℂ))
    (n : ℕ) : Commute (logCoeff q N n) (hamiltonian .periodic p N) :=
  logCoeff_commute_of_values q (sub_ne_zero.mpr reg) (by omega) _
    (fun z => (hamiltonian_commute_transfer hN p J K shape hx hy q z nz reg weights).symm) n

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
