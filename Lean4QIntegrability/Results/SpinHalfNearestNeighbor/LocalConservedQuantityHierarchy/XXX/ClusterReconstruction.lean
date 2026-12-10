module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterDegree
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterDifference

/-! Recover the logarithm from the mixed differences of bounded sets of marks. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

variable {ι R : Type*} [DecidableEq ι] [Ring R] [Algebra ℂ R]

/-- Taking a mixed difference is linear in the family of coefficient operators. -/
noncomputable def mixedLinear (S : Finset ι) : (Finset ι → R) →ₗ[ℂ] R where
  toFun := mixedDifference S
  map_add' f g := by simp [mixedDifference, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [mixedDifference, Finset.smul_sum, smul_comm]

omit [Algebra ℂ R] in
private theorem mixed_subsetTerm (S U : Finset ι) (a : R) :
    mixedDifference S (subsetTerm U a) = if S = U then a else 0 := by
  classical
  by_cases eq : S = U
  · subst U
    rw [ite_eq_left rfl, mixedDifference, Finset.sum_eq_single S]
    · simp [subsetTerm]
    · intro T ht ne
      have miss : ¬ S ⊆ T := fun h => ne (Finset.Subset.antisymm (Finset.mem_powerset.mp ht) h)
      simp [subsetTerm, miss]
    · simp
  rw [ite_eq_right eq]
  by_cases contained : U ⊆ S
  · obtain ⟨i, hi, outside⟩ := Finset.not_subset.mp (fun h => eq (Finset.Subset.antisymm h contained))
    apply mixedDifference_ignores hi
    intro T _
    have same : U ⊆ insert i T ↔ U ⊆ T := by
      constructor
      · intro h j hj
        exact (Finset.mem_insert.mp (h hj)).resolve_left (fun e => outside (e ▸ hj))
      · exact fun h => h.trans (Finset.subset_insert _ _)
    simp [subsetTerm, same]
  · unfold mixedDifference
    apply Finset.sum_eq_zero
    intro T ht
    have miss : ¬ U ⊆ T := fun h => contained (h.trans (Finset.mem_powerset.mp ht))
    simp [subsetTerm, miss]

/-- An order-k marked family is the sum of its mixed differences on subsets of cardinality
at most k. This bound applies before any spatial cancellation. -/
theorem sum_bounded_mixed {k : ℕ} {f : Finset ι → R} (degree : f ∈ markDegree k)
    (S : Finset ι) : (∑ U ∈ S.powerset.filter (fun U => U.card ≤ k), mixedDifference U f) = f S := by
  classical
  change (∑ U ∈ S.powerset.filter (fun U => U.card ≤ k), mixedLinear U f) = f S
  induction degree using Submodule.span_induction with
  | mem f h =>
    obtain ⟨U, a, low, rfl⟩ := h
    change (∑ V ∈ S.powerset.filter (fun v => v.card ≤ k), mixedDifference V (subsetTerm U a)) = _
    simp [mixed_subsetTerm, subsetTerm, low]
  | zero => simp
  | add f g _ _ hf hg => simp only [map_add, Finset.sum_add_distrib, hf, hg, Pi.add_apply]
  | smul c f _ h => simp only [map_smul, ← Finset.smul_sum, h, Pi.smul_apply]

/-- The order-k physical transfer logarithm is reconstructed from restricted transfers
with at most k prescribed marks. -/
theorem logCoeff_bounded_mixed (N k : ℕ) :
    logCoeff N k = ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun S => S.card ≤ k),
      mixedDifference S (fun T => finiteLogCoeff (restrictedTransfer T) k) := by
  have eq := sum_bounded_mixed (restricted_log_degree (N := N) k) Finset.univ
  change _ = finiteLogCoeff (restrictedTransfer Finset.univ) k at eq
  rw [restrictedTransfer_univ] at eq
  exact eq.symm

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
