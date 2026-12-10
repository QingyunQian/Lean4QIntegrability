module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.RestrictedSeries
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.MarkLinear
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterReconstruction

/-! Each nonconstant six-vertex weight costs at least one Taylor order. An
order-k logarithm therefore only uses mixed differences of at most k sites. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (markDegree degree_const degree_mul degree_term subsetTerm)
open Polynomial

private def Bounded {ι : Type*} [DecidableEq ι] (f : Finset ι → Polynomial ℂ) : Prop :=
  ∀ k, (fun S => (f S).coeff k) ∈ markDegree k

private theorem bounded_const {ι : Type*} [DecidableEq ι] (p : Polynomial ℂ) :
    Bounded (fun _ : Finset ι => p) := fun k => degree_const k (p.coeff k)

private theorem bounded_sum {ι τ : Type*} [DecidableEq ι] (s : Finset τ) (f : τ → Finset ι → Polynomial ℂ)
    (h : ∀ i ∈ s, Bounded (f i)) : Bounded (fun S => ∑ i ∈ s, f i S) := by
  intro k
  have eq : (fun S => (∑ i ∈ s, f i S).coeff k) = ∑ i ∈ s, (fun S => (f i S).coeff k) := by
    funext S; simp only [Polynomial.finsetSum_coeff, Finset.sum_apply]
  rw [eq]
  exact Submodule.sum_mem _ (fun i hi => h i hi k)

private theorem bounded_mul {ι : Type*} [DecidableEq ι] {f g : Finset ι → Polynomial ℂ}
    (hf : Bounded f) (hg : Bounded g) : Bounded (fun S => f S * g S) := by
  intro k
  let term (ij : ℕ × ℕ) (S : Finset ι) := (f S).coeff ij.1 * (g S).coeff ij.2
  have eq : (fun S => (f S * g S).coeff k) = ∑ ij ∈ Finset.antidiagonal k, term ij := by
    funext S; simp only [term, Polynomial.coeff_mul, Finset.sum_apply]
  rw [eq]
  apply Submodule.sum_mem
  intro ij h
  rw [← Finset.mem_antidiagonal.mp h]
  exact degree_mul (hf ij.1) (hg ij.2)

private theorem markedVertex_bounded {N : ℕ} (q : ℂ) (i : Fin N) (s t a b : XXX.Spin) :
    Bounded (fun S => markedVertex q S i s t a b) := by
  intro k
  let p := polyVertex q s t a b
  let c := vertex q 1 s t a b
  have regular : p.coeff 0 = c := by
    have eq := congrFun (congrFun (polyVertex_eval q 0 s t) a) b
    simpa [p, c, Polynomial.coeff_zero_eq_eval_zero] using eq
  by_cases z : k = 0
  · subst k
    have eq : (fun S : Finset (Fin N) => (markedVertex q S i s t a b).coeff 0) = fun _ => c := by
      funext S
      by_cases active : i ∈ S
      · simpa only [markedVertex, ite_true, active] using regular
      · simp [markedVertex, active, c]
    rw [eq]
    exact degree_const _ _
  · have eq : (fun S : Finset (Fin N) => (markedVertex q S i s t a b).coeff k) =
        subsetTerm {i} (p.coeff k) := by
      funext S
      by_cases active : i ∈ S <;> simp [subsetTerm, markedVertex, p, active, Polynomial.coeff_C, z]
    rw [eq]
    exact degree_term _ _ (by simp; omega)

private theorem row_bounded {N : ℕ} (q : ℂ) (s t : Fin N → XXX.Spin) (a b : XXX.Spin) :
    Bounded (fun S => markedRow q S s t a b) := by
  have product (sites : List (Fin N)) (x y : XXX.Spin) : Bounded (fun S =>
      (sites.map (fun i => markedVertex q S i (s i) (t i))).prod x y) := by
    induction sites generalizing x y with
    | nil => exact bounded_const _
    | cons i sites ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      exact bounded_sum _ _ (fun r _ => bounded_mul (markedVertex_bounded q i _ _ _ r) (ih r y))
  simpa only [markedRow, List.map_ofFn, Function.comp_id] using product (List.ofFn id) a b

/-- At every Taylor order the full normalized matrix, including the sum over
all auxiliary and physical configurations, has mark degree bounded by the order. -/
theorem restricted_coeff_degree {N : ℕ} (q : ℂ) (k : ℕ) :
    (fun S : Finset (Fin N) => PowerSeries.coeff k (restrictedSeries q S)) ∈ markDegree k := by
  apply XXX.degree_matrix
  intro s t
  simp only [restrictedSeries, PowerSeries.coeff_mk, Matrix.map_apply]
  have h : Bounded (fun S : Finset (Fin N) => restrictedPolynomial q S s t) := by
    simp only [restrictedPolynomial, Matrix.mul_apply, Matrix.of_apply, Matrix.trace, Matrix.diag_apply]
    apply bounded_sum
    intro x _
    exact bounded_mul (bounded_sum _ _ (fun a _ => row_bounded q s x a a)) (bounded_const _)
  exact h k

/-- The order-k six-vertex logarithm is the sum of the mixed differences for
sets of cardinality at most k, before any geometric cancellation. -/
theorem logCoeff_bounded_mixed (q : ℂ) (N k : ℕ) :
    logCoeff q N k = ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun S => S.card ≤ k),
      XXX.mixedDifference S (fun T => XXX.finiteLogCoeff (restrictedSeries q T) k) := by
  have h := XXX.sum_bounded_mixed (XXX.finiteLogCoeff_degree (restrictedSeries q)
    (restricted_coeff_degree (N := N) q) k) Finset.univ
  rw [restrictedSeries_univ] at h
  exact h.symm

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
