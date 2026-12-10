module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.RestrictedTransfer

/-! Bound the number of distinct marked vertices that can contribute to one logarithm
coefficient. The indicator of U ⊆ S records a term that requires every mark in U. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open PowerSeries
variable {ι R : Type*} [DecidableEq ι] [Ring R] [Algebra ℂ R]

/-- A contribution present when every site in U is available. -/
noncomputable def subsetTerm (U : Finset ι) (a : R) : Finset ι → R :=
  fun S => if U ⊆ S then a else 0

/-- Linear combinations of contributions requiring at most k distinct sites. -/
noncomputable def markDegree (k : ℕ) : Submodule ℂ (Finset ι → R) :=
  Submodule.span ℂ {f | ∃ (U : Finset ι) (a : R), U.card ≤ k ∧ f = subsetTerm U a}

private theorem degree_term {k : ℕ} (U : Finset ι) (a : R) (size : U.card ≤ k) :
    subsetTerm U a ∈ markDegree k := Submodule.subset_span ⟨U, a, size, rfl⟩

private theorem degree_mul {j k : ℕ} {f g : Finset ι → R}
    (hf : f ∈ markDegree j) (hg : g ∈ markDegree k) : f * g ∈ markDegree (j+k) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨U, a, smallU, rfl⟩ := h
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨V, b, smallV, rfl⟩ := h
      have prod : subsetTerm U a * subsetTerm V b = subsetTerm (U ∪ V) (a*b) := by
        funext S
        by_cases u : U ⊆ S <;> by_cases v : V ⊆ S <;> simp [subsetTerm, Finset.union_subset_iff, u, v]
      rw [prod]
      exact degree_term _ _ ((Finset.card_union_le ..).trans (Nat.add_le_add smallU smallV))
    | zero => simp
    | add f g _ _ u v => rw [mul_add]; exact Submodule.add_mem _ u v
    | smul c f _ u => rw [mul_smul_comm]; exact Submodule.smul_mem _ c u
  | zero => simp
  | add f g _ _ u v => rw [add_mul]; exact Submodule.add_mem _ u v
  | smul c f _ u => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c u

private theorem one_coeff_degree {ι : Type*} [DecidableEq ι] (k : ℕ) :
    (fun _ : Finset ι => coeff k (1 : PowerSeries R)) ∈ markDegree k := by
  rw [show (fun _ : Finset ι => coeff k (1 : PowerSeries R)) = subsetTerm ∅ (coeff k 1) by
    funext S; simp [subsetTerm]]
  exact degree_term _ _ (Nat.zero_le k)

private theorem restricted_coeff_degree {N : ℕ} (k : ℕ) :
    (fun S : Finset (Fin N) => coeff k (restrictedTransfer S)) ∈ markDegree k := by
  let term (m : Fin N → Bool) : Finset (Fin N) → Op Spin (Fin N) :=
    if insertionCount m = k then subsetTerm (insertionSites m) (normalizedInsertion m) else 0
  have unfoldSum : (fun S : Finset (Fin N) => coeff k (restrictedTransfer S)) = ∑ m, term m := by
    funext S
    rw [restrictedTransfer, map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro m _
    by_cases active : insertionSites m ⊆ S <;> by_cases weight : insertionCount m = k <;>
      simp [term, subsetTerm, active, weight, Ne.symm, eq_comm]
  rw [unfoldSum]
  apply Submodule.sum_mem
  intro m _
  unfold term
  split
  · rename_i h
    exact degree_term _ _ (by rw [insertionSites_card, h])
  · exact Submodule.zero_mem _

private theorem power_coeff_degree {N : ℕ} (r k : ℕ) :
    (fun S : Finset (Fin N) => coeff k ((restrictedTransfer S - 1)^r)) ∈ markDegree k := by
  induction r generalizing k with
  | zero => simpa only [pow_zero] using one_coeff_degree k
  | succ r ih =>
    let part (ij : ℕ × ℕ) (S : Finset (Fin N)) :=
      coeff ij.1 ((restrictedTransfer S - 1)^r) * coeff ij.2 (restrictedTransfer S - 1)
    have expand : (fun S : Finset (Fin N) => coeff k ((restrictedTransfer S - 1)^(r+1))) =
        ∑ ij ∈ Finset.antidiagonal k, part ij := by
      funext S
      simp only [part, pow_succ, coeff_mul, Finset.sum_apply]
    rw [expand]
    apply Submodule.sum_mem
    intro ij h
    have right : (fun S : Finset (Fin N) => coeff ij.2 (restrictedTransfer S - 1)) ∈ markDegree ij.2 := by
      simp only [map_sub]
      change ((fun S : Finset (Fin N) => coeff ij.2 (restrictedTransfer S)) -
        (fun _ => coeff ij.2 (1 : PowerSeries (Op Spin (Fin N))))) ∈ markDegree ij.2
      exact Submodule.sub_mem _ (restricted_coeff_degree ij.2) (one_coeff_degree ij.2)
    rw [← Finset.mem_antidiagonal.mp h]
    exact degree_mul (ih ij.1) right

/-- The order-k logarithmic coefficient only needs contributions indexed by sets of
at most k vertices, even though its noncommutative powers can repeat a vertex. -/
theorem restricted_log_degree {N : ℕ} (k : ℕ) :
    (fun S : Finset (Fin N) => ∑ r ∈ Finset.range k, ((-1 : ℂ)^r / (r+1)) •
      coeff k ((restrictedTransfer S - 1)^(r+1))) ∈ markDegree k := by
  let term (r : ℕ) (S : Finset (Fin N)) :=
    ((-1 : ℂ)^r / (r+1)) • coeff k ((restrictedTransfer S - 1)^(r+1))
  have eq : (fun S : Finset (Fin N) => ∑ r ∈ Finset.range k, term r S) =
      ∑ r ∈ Finset.range k, term r := by funext S; simp only [Finset.sum_apply]
  rw [show (fun S : Finset (Fin N) => ∑ r ∈ Finset.range k, ((-1 : ℂ)^r / (r+1)) •
    coeff k ((restrictedTransfer S - 1)^(r+1))) = _ from eq]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (power_coeff_degree (r+1) k)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
