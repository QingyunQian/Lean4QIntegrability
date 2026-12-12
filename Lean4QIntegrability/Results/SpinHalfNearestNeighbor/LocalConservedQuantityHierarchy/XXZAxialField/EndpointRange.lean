module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.EndpointPolynomial
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.LogRange
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Polynomial

/-! Regularize the six-vertex weights by replacing the spectral displacement by
`(1-q²)u/2` and dividing each vertex by `q²-1`. The resulting weights are
polynomials even at `q=-1`, where they are exactly the additive endpoint
weights. Locality of each logarithmic coefficient extends to this point
because the finite-ring range space is a closed complex linear subspace. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint

open XXX (Spin finiteLogCoeff)
open Polynomial
noncomputable section

private abbrev Chart := Polynomial (Polynomial ℂ)

private def step (q : ℂ) := (1 - q ^ 2) / 2

/-- The outer polynomial variable is the spectral displacement; the inner one is q. -/
private def chartVertex (s t : Spin) : Matrix Spin Spin Chart := fun a b =>
  let q := C (X : Polynomial ℂ)
  let c := (1 - q ^ 2) * C (C (2 : ℂ)⁻¹)
  (if a = b ∧ s = t then
    if a = s then 1 - q ^ 2 * X - q ^ 2 * c * C (C (2 : ℂ)⁻¹) * X ^ 2
    else -q * X - q * c * C (C (2 : ℂ)⁻¹) * X ^ 2 else 0) +
    (if a = t ∧ b = s ∧ a ≠ s then 1 + c * X else 0)

private def chartRow : (N : ℕ) → (Fin N → Spin) → (Fin N → Spin) → Matrix Spin Spin Chart
  | 0, _, _ => 1
  | n + 1, s, t => chartVertex (s 0) (t 0) * chartRow n (Fin.tail s) (Fin.tail t)

private def specialize (q u : ℂ) : Chart →+* ℂ :=
  (evalRingHom u).comp (Polynomial.mapRingHom (evalRingHom q))

private theorem vertex_generic (q u : ℂ) (s t : Spin) :
    XXZAxialField.vertex q (1 + step q * u) s t =
      (q ^ 2 - 1) • (chartVertex s t).map (specialize q u) := by
  ext a b
  simp only [XXZAxialField.vertex, chartVertex, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    specialize, RingHom.comp_apply, Polynomial.coe_mapRingHom]
  split_ifs <;> simp [step] <;> ring_nf
  simp

private theorem vertex_endpoint (u : ℂ) (s t : Spin) :
    vertex u s t = (chartVertex s t).map (specialize (-1) u) := by
  ext a b
  simp only [vertex, weights, chartVertex, Matrix.map_apply, specialize, RingHom.comp_apply,
    Polynomial.coe_mapRingHom]
  split_ifs <;> norm_num

private theorem row_generic (q u : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    XXZAxialField.rowMonodromy q (1 + step q * u) N s t =
      (q ^ 2 - 1) ^ N • (chartRow N s t).map (specialize q u) := by
  induction N with
  | zero => simp [XXZAxialField.rowMonodromy, chartRow, Matrix.map_one]
  | succ N ih =>
    rw [XXZAxialField.rowMonodromy, chartRow, vertex_generic, ih, Matrix.map_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ' (q ^ 2 - 1) N]

private theorem row_endpoint (u : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    (List.ofFn fun i => vertex u (s i) (t i)).prod =
      (chartRow N s t).map (specialize (-1) u) := by
  induction N with
  | zero => simp [chartRow, Matrix.map_one]
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, chartRow, Matrix.map_mul, vertex_endpoint, ← ih]
    rfl

private def chartEntry {N : ℕ} (s t : Fin N → Spin) : Chart :=
  (chartRow N s (t ∘ (finRotate N).symm)).trace

private theorem entry_generic {N : ℕ} (pos : 0 < N) (q : ℂ) (hq : q ^ 2 - 1 ≠ 0)
    (s t : Fin N → Spin) :
    (chartEntry s t).map (evalRingHom q) =
      (XXZAxialField.normalizedPolynomial q N s t).comp (C (step q) * X) := by
  apply Polynomial.funext
  intro u
  rw [Polynomial.eval_comp]
  simp only [eval_mul, eval_C, eval_X]
  rw [XXZAxialField.normalized_entry_eval q (step q * u) hq pos]
  change specialize q u (chartRow N s _).trace = _ * (XXZAxialField.rowMonodromy _ _ _ _ _).trace
  rw [AddMonoidHom.map_trace, row_generic, Matrix.trace_smul, smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero _ hq)]

private theorem entry_endpoint {N : ℕ} (pos : 0 < N) (s t : Fin N → Spin) :
    (chartEntry s t).map (evalRingHom (-1)) = normalizedPolynomial N s t := by
  apply Polynomial.funext
  intro u
  rw [normalized_entry_eval u pos]
  change specialize (-1) u (chartRow N s _).trace = Matrix.trace ((List.ofFn fun i => vertex u (s i) ((t ∘ (finRotate N).symm) i)).prod)
  rw [AddMonoidHom.map_trace, row_endpoint]

private theorem coeff_scaled (p : Polynomial ℂ) (c : ℂ) (n : ℕ) :
    (p.comp (C c * X)).coeff n = c ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp [hp, hr, mul_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    simp only [C_mul_X_pow_eq_monomial, coeff_monomial, Finsupp.single_apply]
    split_ifs with h
    · subst_vars; ring
    · simp

private def chartSeries (N : ℕ) : PowerSeries (Matrix (Fin N → Spin) (Fin N → Spin) (Polynomial ℂ)) :=
  PowerSeries.mk fun k => Matrix.of fun s t => (chartEntry s t).coeff k

private def evalMatrix (N : ℕ) (q : ℂ) :
    Matrix (Fin N → Spin) (Fin N → Spin) (Polynomial ℂ) →ₐ[ℂ] Op Spin (Fin N) :=
  (Polynomial.aeval q).mapMatrix

private theorem generic_coeff {N : ℕ} (pos : 0 < N) (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.map (evalMatrix N q).toRingHom (chartSeries N)) =
      (step q) ^ k • PowerSeries.coeff k (XXZAxialField.transferSeries q N) := by
  rw [PowerSeries.coeff_map, chartSeries, PowerSeries.coeff_mk, XXZAxialField.transferSeries, PowerSeries.coeff_mk]
  ext s t
  change (aeval q) ((chartEntry s t).coeff k) = step q ^ k * (XXZAxialField.normalizedPolynomial q N s t).coeff k
  rw [coe_aeval_eq_eval]
  exact (coeff_map (evalRingHom q) k).symm.trans ((congrArg (fun p : Polynomial ℂ => p.coeff k)
    (entry_generic pos q hq s t)).trans (coeff_scaled _ _ _))

private theorem endpoint_series {N : ℕ} (pos : 0 < N) :
    PowerSeries.map (evalMatrix N (-1)).toRingHom (chartSeries N) = transferSeries N := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_map, chartSeries, PowerSeries.coeff_mk, transferSeries, PowerSeries.coeff_mk]
  ext s t
  change (aeval (-1 : ℂ)) ((chartEntry s t).coeff k) = (normalizedPolynomial N s t).coeff k
  rw [coe_aeval_eq_eval]
  exact (coeff_map (evalRingHom (-1)) k).symm.trans (congrArg (fun p : Polynomial ℂ => p.coeff k)
    (entry_endpoint pos s t))

/-- A scalar change of spectral parameter multiplies the coefficient of order k
in the finite logarithm by the kth power of that scalar. -/
private theorem log_scaled {A : Type*} [Ring A] [Algebra ℂ A]
    (F G : PowerSeries A) (c : ℂ)
    (scale : ∀ k, PowerSeries.coeff k F = c ^ k • PowerSeries.coeff k G) (k : ℕ) :
    finiteLogCoeff F k = c ^ k • finiteLogCoeff G k := by
  have one (n : ℕ) : PowerSeries.coeff n (1 : PowerSeries A) =
      c ^ n • PowerSeries.coeff n (1 : PowerSeries A) := by
    cases n <;> simp [PowerSeries.coeff_one]
  have powers (r n : ℕ) : PowerSeries.coeff n ((F - 1) ^ r) =
      c ^ n • PowerSeries.coeff n ((G - 1) ^ r) := by
    induction r generalizing n with
    | zero => simpa only [pow_zero] using one n
    | succ r ih =>
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro ij h
      have tail : PowerSeries.coeff ij.2 (F - 1) = c ^ ij.2 • PowerSeries.coeff ij.2 (G - 1) := by
        rw [map_sub, map_sub, scale, smul_sub, ← one]
      rw [ih, tail, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Finset.mem_antidiagonal.mp h]
  unfold finiteLogCoeff
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [powers, smul_comm]

/-- The additive endpoint logarithm has the same upper range bound as the
regular multiplicative logarithm, on odd and even rings. -/
public theorem logCoeff_mem_range {N k : ℕ} (room : k + 1 ≤ N) :
    logCoeff N k ∈ Chain.rangeLE Spin .periodic N (k + 1) := by
  let L := Chain.rangeLE Spin .periodic N (k + 1)
  let f (q : ℂ) := evalMatrix N q (finiteLogCoeff (chartSeries N) k)
  have cont : Continuous f := by
    apply continuous_matrix
    intro s t
    exact Polynomial.continuous _
  have dense := (dense_univ : Dense (Set.univ : Set ℂ)).sdiff_finset {-1, 1}
  have closed : IsClosed (f ⁻¹' (L : Set (Op Spin (Fin N)))) :=
    (Submodule.isClosed_of_finiteDimensional L).preimage cont
  have away : Set.univ \ (↑({-1, 1} : Finset ℂ) : Set ℂ) ⊆ f ⁻¹' (L : Set (Op Spin (Fin N))) := by
    intro q hq
    have reg : q ^ 2 - 1 ≠ 0 := by
      intro h
      have prod : (q + 1) * (q - 1) = 0 := by linear_combination h
      apply hq.2
      rcases mul_eq_zero.mp prod with h | h
      · simp [show q = -1 by linear_combination h]
      · simp [show q = 1 by linear_combination h]
    change evalMatrix N q (finiteLogCoeff (chartSeries N) k) ∈ L
    rw [← XXX.finiteLogCoeff_map, log_scaled _ _ _ (generic_coeff (by omega) q reg)]
    exact L.smul_mem _ (XXZAxialField.logCoeff_mem_range q reg room)
  have endpoint := (closure_minimal away closed) (dense (-1))
  change evalMatrix N (-1) (finiteLogCoeff (chartSeries N) k) ∈ L at endpoint
  rwa [← XXX.finiteLogCoeff_map, endpoint_series (by omega)] at endpoint

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint
