module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterDegree
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterLog
import Mathlib.Data.Matrix.Basis

/-! Mark degree depends only on the sites needed by a coefficient. Complex
linear postcomposition and assembly of a finite matrix preserve that bound. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open PowerSeries
variable {ι R A : Type*} [DecidableEq ι] [Ring R] [Algebra ℂ R] [Ring A] [Algebra ℂ A]

/-- A constant restriction requires no marked sites. -/
theorem degree_const (k : ℕ) (a : R) : (fun _ : Finset ι => a) ∈ markDegree k := by
  rw [show (fun _ : Finset ι => a) = subsetTerm ∅ a by funext S; simp [subsetTerm]]
  exact degree_term _ _ (by simp)

/-- Applying a complex linear map pointwise introduces no new site dependence. -/
theorem degree_linear {k : ℕ} (L : R →ₗ[ℂ] A) {f : Finset ι → R} (hf : f ∈ markDegree k) :
    (fun S => L (f S)) ∈ markDegree k := by
  change (L.compLeft (Finset ι)) f ∈ markDegree k
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨U, a, small, rfl⟩ := h
    convert degree_term U (L a) small using 1
    funext S
    by_cases active : U ⊆ S <;> simp [subsetTerm, active]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul a f _ hf => rw [map_smul]; exact Submodule.smul_mem _ a hf

/-- Finite matrices can be assembled entry by entry at the same mark degree. -/
theorem degree_matrix {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (M : Finset ι → Matrix α α R) (entries : ∀ i j, (fun S => M S i j) ∈ markDegree k) :
    M ∈ markDegree k := by
  let term (i j : α) (S : Finset ι) := Matrix.single i j (M S i j)
  have matrix : M = ∑ i, ∑ j, term i j := by
    funext S
    simpa only [Finset.sum_apply, term] using Matrix.matrix_eq_sum_single (M S)
  rw [matrix]
  exact Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun j _ =>
    degree_linear (Matrix.singleLinearMap ℂ i j) (entries i j)))

/-- For any restricted series whose kth coefficient depends on at most k
marks, the same statement holds after taking its finite logarithm. -/
theorem finiteLogCoeff_degree (F : Finset ι → PowerSeries R)
    (degree : ∀ k, (fun S => coeff k (F S)) ∈ markDegree k) (k : ℕ) :
    (fun S => finiteLogCoeff (F S) k) ∈ markDegree k :=
  markLogSum_degree F k (fun r => markPower_degree F degree r k)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
