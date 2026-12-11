module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Polynomial
public import Mathlib.RingTheory.PowerSeries.Basic
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas

/-! The finite-order coefficients of log(T(u) T(0)⁻¹) on a periodic spin-half chain. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open Lean4QIntegrability.SpinHalfNearestNeighbor

/-- The normalized transfer, as a formal power series of spin-chain operators. -/
noncomputable def transferSeries (N : ℕ) : PowerSeries (Op Spin (Fin N)) :=
  PowerSeries.mk (transferCoeff N)

/-- The n-th formal logarithm coefficient. The Taylor coefficient of each power is the
actual noncommutative Cauchy product in the operator power series. -/
noncomputable def logCoeff (N n : ℕ) : Op Spin (Fin N) :=
  ∑ r ∈ Finset.range n, (((-1 : ℂ) ^ r) / (r + 1)) •
    PowerSeries.coeff n ((transferSeries N - 1) ^ (r + 1))

/-- Powers beyond the stated finite cutoff have zero coefficient at order n. -/
theorem log_term_vanish {N : ℕ} (hN : 0 < N) (m n : ℕ) (h : n < m) :
    PowerSeries.coeff n ((transferSeries N - 1) ^ m) = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    have ij : i + j = n := Finset.mem_antidiagonal.mp hij
    by_cases z : i = 0
    · subst i
      simp [transferSeries, transferCoeff_zero N hN]
    · rw [ih j (by omega), mul_zero]

/-- Every operator commuting with the transfer coefficients commutes with the formal
logarithm coefficients. -/
theorem logCoeff_commute_of_coefficients {N : ℕ} (K : Op Spin (Fin N))
    (h : ∀ k, Commute (transferCoeff N k) K) (n : ℕ) : Commute (logCoeff N n) K := by
  have unit (k : ℕ) : Commute (PowerSeries.coeff k (1 : PowerSeries (Op Spin (Fin N)))) K := by
    rw [PowerSeries.coeff_one]
    split <;> first | exact Commute.zero_left _ | exact Commute.one_left _
  have terms (r k : ℕ) : Commute (PowerSeries.coeff k ((transferSeries N - 1) ^ r)) K := by
    induction r generalizing k with
    | zero => simpa only [pow_zero] using unit k
    | succ r ih =>
      rw [pow_succ', PowerSeries.coeff_mul]
      apply Commute.sum_left
      intro ij _
      apply Commute.mul_left _ (ih _)
      rw [map_sub, transferSeries, PowerSeries.coeff_mk]
      exact (h _).sub_left (unit _)
  apply Commute.sum_left
  intro r _
  exact (terms _ _).smul_left _

theorem logCoeff_commute {N : ℕ} (hN : 0 < N) (m n : ℕ) :
    Commute (logCoeff N m) (logCoeff N n) :=
  logCoeff_commute_of_coefficients _ (fun k =>
    (logCoeff_commute_of_coefficients _ (fun j => transferCoeff_commute hN j k) n).symm) m

/-- Each order is conserved on the registered XXX model, including its uniform field. -/
theorem logCoeff_commute_hamiltonian {N : ℕ} (hN : 2 ≤ N) (p : Parameters) (hp : xxx p) (n : ℕ) :
    Commute (logCoeff N n) (hamiltonian .periodic p N) :=
  logCoeff_commute_of_coefficients _ (transferCoeff_commute_hamiltonian hN p hp) n

/-- Finite-order coefficients commute also after taking the adjoint of either operator. -/
theorem logCoeff_commute_adjoint {N : ℕ} (hN : 0 < N) (m n : ℕ) :
    Commute (logCoeff N m) (logCoeff N n).conjTranspose := by
  apply logCoeff_commute_of_coefficients
  intro i
  have eq := (logCoeff_commute_of_coefficients _ (fun j => transferCoeff_commute_adjoint hN j i) n).eq
  unfold Commute SemiconjBy
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose eq

theorem logCoeff_one {N : ℕ} (hN : 2 ≤ N) : logCoeff N 1 = nearestSwapSum N := by
  simp [logCoeff, transferSeries, transferCoeff_one N hN]

/-- Hermitian linear combinations of a logarithm coefficient and its adjoint.
Choosing phase 1/2 or −i/2 gives the ordinary Hermitian and skew-Hermitian components. -/
noncomputable def hermitianLogCoeff (N n : ℕ) (phase : ℂ) : Op Spin (Fin N) :=
  phase • logCoeff N n + (phase • logCoeff N n).conjTranspose

theorem hermitianLogCoeff_isHermitian (N n : ℕ) (phase : ℂ) :
    (hermitianLogCoeff N n phase).IsHermitian :=
  Matrix.isHermitian_add_transpose_self _

private theorem commute_adjoints {N : ℕ} {A B : Op Spin (Fin N)} (h : Commute A B) :
    Commute A.conjTranspose B.conjTranspose := by
  unfold Commute SemiconjBy at *
  simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h.symm

theorem hermitianLogCoeff_commute {N : ℕ} (hN : 0 < N) (m n : ℕ) (a b : ℂ) :
    Commute (hermitianLogCoeff N m a) (hermitianLogCoeff N n b) := by
  simp only [hermitianLogCoeff, Matrix.conjTranspose_smul]
  apply Commute.add_left <;> apply Commute.add_right
  · exact ((logCoeff_commute hN m n).smul_left a).smul_right b
  · exact ((logCoeff_commute_adjoint hN m n).smul_left a).smul_right _
  · exact ((logCoeff_commute_adjoint hN n m).symm.smul_left _).smul_right b
  · exact ((commute_adjoints (logCoeff_commute hN m n)).smul_left _).smul_right _

theorem hermitianLogCoeff_commute_hamiltonian {N : ℕ} (hN : 2 ≤ N) (p : Parameters)
    (hp : xxx p) (n : ℕ) (a : ℂ) :
    Commute (hermitianLogCoeff N n a) (hamiltonian .periodic p N) := by
  have h := logCoeff_commute_hamiltonian hN p hp n
  have adj := commute_adjoints h
  rw [(hamiltonian_isHermitian .periodic p N).eq] at adj
  rw [hermitianLogCoeff, Matrix.conjTranspose_smul]
  exact (h.smul_left a).add_left (adj.smul_left _)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
