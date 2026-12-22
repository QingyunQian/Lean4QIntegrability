module

public import Lean4QIntegrability.Core.Blockade.RegionSign
public import Lean4QIntegrability.Core.Matrix.LogTrace
public import Lean4QIntegrability.Core.Physical.Thermodynamic

/-! # Additivity of the second moment for separated blockade regions -/

namespace Lean4QIntegrability.Blockade

open MatrixPath Physical
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {L : ℕ}

private theorem flips_hermitian (T : Finset (Fin L)) :
    (∑ p ∈ T, flip .periodic p).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun p _ => (flip_hermitian p).eq

private theorem region_reverses {S T : Finset (Fin L)} (inside : T ⊆ S) :
    (∑ p ∈ T, flip .periodic p) * regionSign .periodic S =
      regionSign .periodic S * (-(∑ p ∈ T, flip .periodic p)) := by
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hp => flip_regionSign_of_mem _ (inside hp)

/-- Each region contains two arbitrary sets of flips. The sets within one
region may overlap and may contain adjacent sites. Between distinct regions
there must be at least one unused site, including across the periodic seam.
All traces are normalized in the same physical space of the whole ring. -/
public theorem hsSquared_transportedLog_sum {α : Type*} (s : Finset α)
    (E O : α → Finset (Fin L))
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p ∈ E i ∪ O i, ∀ q ∈ E j ∪ O j,
      p ≠ q ∧ Chain.offset p 1 ≠ q)
    (t : ℝ) (ht : 0 ≤ t) :
    hsSquared (transportedLog (∑ i ∈ s, ∑ p ∈ E i, flip .periodic p)
      (∑ i ∈ s, ∑ p ∈ O i, flip .periodic p) t ht) =
      ∑ i ∈ s, hsSquared (transportedLog (∑ p ∈ E i, flip .periodic p)
        (∑ p ∈ O i, flip .periodic p) t ht) := by
  let A i := ∑ p ∈ E i, flip .periodic p
  let B i := ∑ p ∈ O i, flip .periodic p
  have disjoint (i) (hi : i ∈ s) (j) (hj : j ∈ s) (ne : i ≠ j)
      {P Q : Finset (Fin L)} (hP : P ⊆ E i ∪ O i) (hQ : Q ⊆ E j ∪ O j) :
      Commute (∑ p ∈ P, flip .periodic p) (∑ q ∈ Q, flip .periodic q) := by
    refine Commute.sum_left _ _ _ fun p hp => Commute.sum_right _ _ _ fun q hq => ?_
    have pq := sep i hi j hj ne p (hP hp) q (hQ hq)
    exact flip_commute pq.1 pq.2 (sep j hj i hi ne.symm q (hQ hq) p (hP hp)).2
  have signs (i) (hi : i ∈ s) (j) (hj : j ∈ s) (ne : i ≠ j) :
      ∃ U ∈ Matrix.unitaryGroup (Basis .periodic L) ℂ,
        A i * U = U * (-A i) ∧ B i * U = U * (-B i) ∧ Commute (A j) U ∧ Commute (B j) U := by
    have away {Q : Finset (Fin L)} (hQ : Q ⊆ E j ∪ O j) :
        Commute (∑ q ∈ Q, flip .periodic q) (regionSign .periodic (E i ∪ O i)) := by
      refine Commute.sum_left _ _ _ fun q hq => flip_regionSign_of_notMem _ ?_
      exact fun h => (sep i hi j hj ne q h q (hQ hq)).1 rfl
    exact ⟨regionSign _ (E i ∪ O i), regionSign_unitary _ _,
      region_reverses Finset.subset_union_left, region_reverses Finset.subset_union_right,
      away Finset.subset_union_left, away Finset.subset_union_right⟩
  have sum := trace_sq_log_splitPositive_sum s A B
    (fun i _ => flips_hermitian (E i)) (fun i _ => flips_hermitian (O i))
    (fun i hi j hj ne => disjoint i hi j hj ne Finset.subset_union_left Finset.subset_union_left)
    (fun i hi j hj ne => disjoint i hi j hj ne Finset.subset_union_left Finset.subset_union_right)
    (fun i hi j hj ne => disjoint i hi j hj ne Finset.subset_union_right Finset.subset_union_right)
    signs t
  change hsSquared (transportedLog (∑ i ∈ s, A i) (∑ i ∈ s, B i) t ht) =
    ∑ i ∈ s, hsSquared (transportedLog (A i) (B i) t ht)
  simp only [hsSquared, normalizedTrace, (transportedLog_hermitian _ _ t ht).eq,
    ← pow_two, trace_transportedLog_sq, sum, Finset.smul_sum, Finset.sum_div, Complex.re_sum]

end Lean4QIntegrability.Blockade
