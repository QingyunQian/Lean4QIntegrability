module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.EndpointFront
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.EndpointCrossing
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.HermitianCharge
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas

/-! Hermitian charges of the negative-endpoint chain from the finite logarithm
of its normalized transfer. Choosing one phase per order retains the strict
range lower bound while preserving commutation across the entire family. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- In a complex algebra, every finite logarithm coefficient commutes with
each common symmetry of the series coefficients. -/
theorem XXX.finiteLogCoeff_commute_of_coefficients {A : Type*} [Ring A] [Algebra ℂ A]
    (F : PowerSeries A) (B : A) (h : ∀ k, Commute (PowerSeries.coeff k F) B) (n : ℕ) :
    Commute (XXX.finiteLogCoeff F n) B := by
  have unit (k : ℕ) : Commute (PowerSeries.coeff k (1 : PowerSeries A)) B := by
    rw [PowerSeries.coeff_one]
    split <;> first | exact Commute.zero_left _ | exact Commute.one_left _
  have terms (r k : ℕ) : Commute (PowerSeries.coeff k ((F - 1) ^ r)) B := by
    induction r generalizing k with
    | zero => simpa only [pow_zero] using unit k
    | succ r ih =>
      rw [pow_succ', PowerSeries.coeff_mul]
      apply Commute.sum_left
      intro ij _
      apply Commute.mul_left _ (ih _)
      rw [map_sub]
      exact (h _).sub_left (unit _)
  apply Commute.sum_left
  intro r _
  exact (terms _ _).smul_left _

namespace XXZAxialField.NegativeEndpoint

open XXX (Spin)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters hamiltonian hamiltonian_isHermitian)

/-- Every symmetry common to all endpoint spectral values commutes with
each Taylor coefficient of the regular-point normalized transfer. -/
theorem transferCoeff_commute_of_values {N : ℕ} (B : Op Spin (Fin N))
    (h : ∀ u, Commute (transfer N u) B) (k : ℕ) : Commute (transferCoeff N k) B := by
  have inv {A : Op Spin (Fin N)} (comm : Commute A B) : Commute A⁻¹ B := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    by_cases unit : IsUnit A
    · obtain ⟨U, rfl⟩ := unit
      rw [Ring.inverse_unit]
      exact comm.units_inv_left
    · rw [Ring.inverse_non_unit _ unit]
      exact Commute.zero_left _
  ext s t
  let P := normalizedPolynomial N
  have eq : (P * B.map Polynomial.C) s t = (B.map Polynomial.C * P) s t := by
    apply Polynomial.funext
    intro u
    have entry := congrArg (fun A : Op Spin (Fin N) => A s t) ((h u).mul_left (inv (h 0))).eq
    rw [← normalizedPolynomial_eval] at entry
    simpa [P, Matrix.mul_apply, Polynomial.eval_finsetSum] using entry
  simpa [transferCoeff, P, Matrix.mul_apply, Polynomial.finsetSum_coeff] using congrArg (fun p => p.coeff k) eq

/-- Every symmetry common to the endpoint transfer family survives taking
the finite logarithm. -/
theorem logCoeff_commute_of_values {N : ℕ} (B : Op Spin (Fin N))
    (h : ∀ u, Commute (transfer N u) B) (k : ℕ) : Commute (logCoeff N k) B := by
  apply XXX.finiteLogCoeff_commute_of_coefficients
  simpa only [transferSeries, PowerSeries.coeff_mk] using transferCoeff_commute_of_values B h

theorem logCoeff_commute (N m n : ℕ) : Commute (logCoeff N m) (logCoeff N n) :=
  logCoeff_commute_of_values _ (fun u =>
    (logCoeff_commute_of_values _ (fun v => transfer_commute N v u) n).symm) m

/-- Each endpoint logarithm coefficient commutes with the adjoint of every
other coefficient. -/
theorem logCoeff_commute_adjoint (N m n : ℕ) :
    Commute (logCoeff N m) (logCoeff N n).conjTranspose := by
  apply logCoeff_commute_of_values
  intro z
  have c := logCoeff_commute_of_values _ (fun v => transfer_commute_adjoint N v z) n
  exact c.star_left.symm

/-- Select the real Hermitian component if it detects the lower range bound,
and the imaginary component otherwise. The phase depends only on size and order. -/
noncomputable def chargePhase (N k : ℕ) : ℂ := by
  classical
  exact if hermitianComponent (logCoeff N k) 1 ∈ Chain.rangeLE Spin .periodic N k then Complex.I else 1

/-- The selected Hermitian charge at one order of the endpoint logarithm. -/
noncomputable def conservedCharge (N k : ℕ) : Op Spin (Fin N) :=
  hermitianComponent (logCoeff N k) (chargePhase N k)

theorem conservedCharge_isHermitian (N k : ℕ) : (conservedCharge N k).IsHermitian :=
  hermitianComponent_isHermitian _ _

/-- All selected endpoint charges commute on the same ring, also when the
range test chooses different phases at different orders. -/
theorem conservedCharge_commute (N m n : ℕ) : Commute (conservedCharge N m) (conservedCharge N n) := by
  simp only [conservedCharge, hermitianComponent, Matrix.conjTranspose_smul]
  apply Commute.add_left <;> apply Commute.add_right
  · exact ((logCoeff_commute N m n).smul_left _).smul_right _
  · exact ((logCoeff_commute_adjoint N m n).smul_left _).smul_right _
  · exact ((logCoeff_commute_adjoint N n m).symm.smul_left _).smul_right _
  · exact ((logCoeff_commute N m n).star_star.smul_left _).smul_right _

/-- All selected charges commute with the physical XXZ Hamiltonian with
axial coupling `−J` and an arbitrary uniform longitudinal field. -/
theorem conservedCharge_commute_hamiltonian {N : ℕ} (hN : 2 ≤ N) (p : Parameters) (J : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, -J]) (hx : p.b 0 = 0) (hy : p.b 1 = 0) (k : ℕ) :
    Commute (conservedCharge N k) (hamiltonian .periodic p N) := by
  have h := logCoeff_commute_of_values _ (fun u => (hamiltonian_commute_transfer hN p J shape hx hy u).symm) k
  have adj : Commute (logCoeff N k).conjTranspose (hamiltonian .periodic p N).conjTranspose := h.star_star
  rw [(hamiltonian_isHermitian .periodic p N).eq] at adj
  rw [conservedCharge, hermitianComponent, Matrix.conjTranspose_smul]
  exact (h.smul_left _).add_left (adj.smul_left _)

/-- The selected observable at positive order `k` has range at least `k+1`
on every periodic ring longer than `2k`. -/
theorem conservedCharge_notMem {N k : ℕ} (pos : 0 < k) (room : 2 * k < N) :
    conservedCharge N k ∉ Chain.rangeLE Spin .periodic N k := by
  classical
  have components := hermitianComponent_notMem _ _ (logCoeff_not_mem_range pos room)
  unfold conservedCharge chargePhase
  split_ifs with inside
  · exact components.resolve_left (not_not.mpr inside)
  · exact inside

/-- One sequence of endpoint observables satisfies Hermiticity, Hamiltonian
conservation, pairwise commutation and the strict lower bounds simultaneously. -/
theorem conserved_family {N : ℕ} (hN : 2 ≤ N) (p : Parameters) (J : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, -J]) (hx : p.b 0 = 0) (hy : p.b 1 = 0) :
    (∀ k, (conservedCharge N k).IsHermitian ∧ Commute (conservedCharge N k) (hamiltonian .periodic p N)) ∧
      (∀ m n, Commute (conservedCharge N m) (conservedCharge N n)) ∧
      ∀ k, 0 < k → 2 * k < N → conservedCharge N k ∉ Chain.rangeLE Spin .periodic N k :=
  ⟨fun k => ⟨conservedCharge_isHermitian N k, conservedCharge_commute_hamiltonian hN p J shape hx hy k⟩,
    conservedCharge_commute N, fun _ => conservedCharge_notMem⟩

end XXZAxialField.NegativeEndpoint

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
