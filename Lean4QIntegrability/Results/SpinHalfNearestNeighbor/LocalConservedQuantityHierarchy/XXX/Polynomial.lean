module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Crossing
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Polynomial entries of the normalized transfer and their commuting coefficients. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open Polynomial Matrix
open Lean4QIntegrability.SpinHalfNearestNeighbor

abbrev PolyAux := Matrix Spin Spin (Polynomial ℂ)

noncomputable def polyVertex (s t : Spin) : PolyAux := fun a b =>
  (if a = b ∧ s = t then X else 0) + (if a = t ∧ s = b then 1 else 0)

noncomputable def polyRow : (N : ℕ) → (Fin N → Spin) → (Fin N → Spin) → PolyAux
  | 0, _, _ => 1
  | N + 1, s, t => polyVertex (s 0) (t 0) * polyRow N (Fin.tail s) (Fin.tail t)

private theorem polyRow_eval (N : ℕ) (u : ℂ) (s t : Fin N → Spin) :
    (polyRow N s t).map (Polynomial.evalRingHom u) = rowMonodromy u N s t := by
  induction N with
  | zero => simp [polyRow, rowMonodromy, Matrix.map_one]
  | succ N ih =>
    rw [polyRow, Matrix.map_mul, rowMonodromy, ih]
    congr 1
    ext a b
    simp only [Matrix.map_apply, polyVertex, vertex, map_add]
    split_ifs <;> simp

/-- Polynomial matrix for the actual monodromy trace, normalized on the right at zero. -/
noncomputable def normalizedPolynomial (N : ℕ) :
    Matrix (Fin N → Spin) (Fin N → Spin) (Polynomial ℂ) :=
  (Matrix.of fun s t : Fin N → Spin => (polyRow N s t).trace) * ((transfer N 0)⁻¹).map Polynomial.C

theorem normalizedPolynomial_eval (N : ℕ) (u : ℂ) :
    (normalizedPolynomial N).map (Polynomial.evalRingHom u) = transfer N u * (transfer N 0)⁻¹ := by
  unfold normalizedPolynomial
  rw [Matrix.map_mul]
  congr 1
  · ext s t
    change (Polynomial.evalRingHom u) (polyRow N s t).trace = _
    rw [AddMonoidHom.map_trace, polyRow_eval]
    rfl
  · ext s t
    simp

/-- The order-k Taylor coefficient of the normalized transfer. -/
noncomputable def transferCoeff (N k : ℕ) : Op Spin (Fin N) :=
  (normalizedPolynomial N).map (fun p => p.coeff k)

private theorem regular_inverse {N : ℕ} (hN : 0 < N) : transfer N 0 * (transfer N 0)⁻¹ = 1 := by
  rw [transfer_zero_inv N hN, transfer_zero N hN, ← sitePermutation_mul]
  change sitePermutation (B := Spin) ((finRotate N)⁻¹ * finRotate N) = 1
  rw [inv_mul_cancel]
  exact Matrix.permMatrix_one (n := Fin N → Spin) (R := ℂ)

private theorem inverse_commutes {N : ℕ} {K : Op Spin (Fin N)} (hN : 0 < N)
    (comm : Commute (transfer N 0) K) : Commute (transfer N 0)⁻¹ K := by
  have inv := regular_inverse hN
  have rev := mul_eq_one_comm.mp inv
  calc
    (transfer N 0)⁻¹ * K = (transfer N 0)⁻¹ * (K * transfer N 0) * (transfer N 0)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, inv, mul_one]
    _ = K * (transfer N 0)⁻¹ := by
      rw [← comm.eq, ← Matrix.mul_assoc, rev, one_mul]

theorem transferCoeff_zero (N : ℕ) (hN : 0 < N) : transferCoeff N 0 = 1 := by
  have e := normalizedPolynomial_eval N 0
  rw [regular_inverse hN] at e
  ext s t
  simpa [transferCoeff, Polynomial.coeff_zero_eq_eval_zero] using congrFun (congrFun e s) t

/-- The order-one coefficient agrees with the regular logarithmic derivative. -/
theorem transferCoeff_one (N : ℕ) (hN : 2 ≤ N) : transferCoeff N 1 = nearestSwapSum N := by
  ext s t
  have product : (nearestSwapSum N * transfer N 0) * (transfer N 0)⁻¹ = nearestSwapSum N := by
    rw [Matrix.mul_assoc, regular_inverse (by omega), mul_one]
  have atEntry (i : Fin N → Spin) :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (transfer_hasDerivAt_zero N hN) s) i
  have d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (atEntry i).mul_const (((transfer N 0)⁻¹) i t)
  change HasDerivAt (fun u => (transfer N u * (transfer N 0)⁻¹) s t)
    (((nearestSwapSum N * transfer N 0) * (transfer N 0)⁻¹) s t) 0 at d
  rw [product] at d
  have f : (fun u => (normalizedPolynomial N s t).eval u) =
      fun u => (transfer N u * (transfer N 0)⁻¹) s t := by
    funext u
    exact congrFun (congrFun (normalizedPolynomial_eval N u) s) t
  have hd := (normalizedPolynomial N s t).hasDerivAt 0
  rw [f] at hd
  have equal := hd.unique d
  simpa only [transferCoeff, Matrix.map_apply, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, zero_add,
    Nat.cast_zero, mul_one] using equal

/-- Comparing polynomial entries turns commutation at every spectral value into
commutation with every coefficient, without interpolation or spectral assumptions. -/
theorem transferCoeff_commute_of_values {N : ℕ} (K : Op Spin (Fin N))
    (h : ∀ u, Commute (transfer N u * (transfer N 0)⁻¹) K) (k : ℕ) :
    Commute (transferCoeff N k) K := by
  ext s t
  let P := normalizedPolynomial N
  have eq : (P * K.map Polynomial.C) s t = (K.map Polynomial.C * P) s t := by
    apply Polynomial.funext
    intro u
    have e := congrArg (fun A : Op Spin (Fin N) => A s t) (h u).eq
    rw [← normalizedPolynomial_eval] at e
    simpa [P, Matrix.mul_apply, Polynomial.eval_finsetSum] using e
  simpa [transferCoeff, P, Matrix.mul_apply, Polynomial.finsetSum_coeff] using congrArg (fun p => p.coeff k) eq

private theorem coeff_commutes_transfer {N : ℕ} (hN : 0 < N) (k : ℕ) (v : ℂ) :
    Commute (transferCoeff N k) (transfer N v) :=
  transferCoeff_commute_of_values _ (fun u =>
    (transfer_commute N u v).mul_left (inverse_commutes hN (transfer_commute N 0 v))) k

theorem transferCoeff_commute {N : ℕ} (hN : 0 < N) (j k : ℕ) :
    Commute (transferCoeff N j) (transferCoeff N k) :=
  transferCoeff_commute_of_values _ (fun u => (coeff_commutes_transfer hN k u).symm.mul_left
    (inverse_commutes hN (coeff_commutes_transfer hN k 0).symm)) j

theorem transferCoeff_commute_hamiltonian {N : ℕ} (hN : 2 ≤ N) (p : Parameters) (hp : xxx p) (k : ℕ) :
    Commute (transferCoeff N k) (hamiltonian .periodic p N) :=
  transferCoeff_commute_of_values _ (fun u => (xxx_hamiltonian_commute hN p hp u).symm.mul_left
    (inverse_commutes (by omega) (xxx_hamiltonian_commute hN p hp 0).symm)) k

private theorem adjoint_commute {N : ℕ} {A B : Op Spin (Fin N)} (h : Commute A B.conjTranspose) :
    Commute B A.conjTranspose := by
  unfold Commute SemiconjBy at *
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose h

/-- All coefficients commute with the adjoints of all other coefficients. -/
theorem transferCoeff_commute_adjoint {N : ℕ} (hN : 0 < N) (j k : ℕ) :
    Commute (transferCoeff N j) (transferCoeff N k).conjTranspose := by
  have adj (u : ℂ) : Commute (transfer N u) (transferCoeff N k).conjTranspose := by
    apply adjoint_commute
    rw [transfer_conjTranspose]
    exact (coeff_commutes_transfer hN k _).smul_right _
  exact transferCoeff_commute_of_values _ (fun u =>
    (adj u).mul_left (inverse_commutes hN (adj 0))) j

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
