module

public import Lean4QIntegrability.Core.Blockade.Symmetry
public import Lean4QIntegrability.Core.Matrix.Cubic

/-! # Exponential layers of independent blockade flips -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open NormedSpace
open scoped Function

variable {L : ℕ} {b : Boundary}

/-- The one-site factor acts as the identity on blocked configurations. -/
def flipFactor (b : Boundary) (x : ℝ) (i : Fin L) : Phys b L :=
  1 + Real.sinh x • flip b i + (Real.cosh x - 1) • (flip b i * flip b i)

theorem exp_smul_flip (b : Boundary) (x : ℝ) (i : Fin L) :
    exp (x • flip b i) = flipFactor b x i := by
  apply MatrixPath.exp_smul_of_cubic
  simpa only [pow_succ, pow_zero, one_mul] using flip_cubic (b := b) i

/-- Any order of pairwise nonadjacent sites gives the same layer. -/
theorem exp_smul_flips (b : Boundary) (x : ℝ) (sites : List (Fin L)) (unique : sites.Nodup)
    (separated : ∀ i ∈ sites, ∀ j ∈ sites, i ≠ j → Chain.offset i 1 ≠ j) :
    exp (x • ∑ i ∈ sites.toFinset, flip b i) = (sites.map (flipFactor b x)).prod := by
  have commute : (sites.toFinset : Set (Fin L)).Pairwise (Commute on fun i => x • flip b i) := by
    intro i hi j hj ne
    have mi := List.mem_toFinset.mp hi
    have mj := List.mem_toFinset.mp hj
    exact ((flip_commute (b := b) ne (separated i mi j mj ne)
      (separated j mj i mi ne.symm)).smul_left x).smul_right x
  rw [Finset.smul_sum, Matrix.exp_sum_of_commute _ _ commute]
  erw [Finset.noncommProd_toFinset _ _ _ unique]
  simp_rw [exp_smul_flip]

private theorem offset_ne_of_parity {i j : Fin L} (h : Even L)
    (same : Even i.val ↔ Even j.val) : Chain.offset i 1 ≠ j := by
  rintro rfl
  rw [Nat.even_iff, Nat.even_iff, Chain.offset_val] at same
  rw [Nat.even_iff] at h
  by_cases small : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt small] at same
    omega
  · rw [show i.val + 1 = L by omega, Nat.mod_self] at same
    omega

/-- Even sites in increasing order, including the empty layer when `L = 0`. -/
theorem exp_smul_evenFlips (h : Even L) (x : ℝ) :
    exp (x • evenFlips L) =
      (((List.finRange L).filter fun i => decide (Even i.val)).map (flipFactor .periodic x)).prod := by
  let sites := (List.finRange L).filter fun i => decide (Even i.val)
  have sum : evenFlips L = ∑ i ∈ sites.toFinset, flip .periodic i := by
    simp only [sites, evenFlips, List.toFinset_filter, List.toFinset_finRange, Finset.sum_filter,
      decide_eq_true_eq]
  rw [sum]
  refine exp_smul_flips .periodic x sites ((List.nodup_finRange _).filter _) ?_
  intro i hi j hj _
  simp only [sites, List.mem_filter, decide_eq_true_eq] at hi hj
  exact offset_ne_of_parity h (iff_of_true hi.2 hj.2)

/-- Odd sites in increasing order. -/
theorem exp_smul_oddFlips (h : Even L) (x : ℝ) :
    exp (x • oddFlips L) =
      (((List.finRange L).filter fun i => decide (¬ Even i.val)).map (flipFactor .periodic x)).prod := by
  let sites := (List.finRange L).filter fun i => decide (¬ Even i.val)
  have sum : oddFlips L = ∑ i ∈ sites.toFinset, flip .periodic i := by
    simp only [sites, oddFlips, List.toFinset_filter, List.toFinset_finRange, Finset.sum_filter,
      decide_eq_true_eq, ite_not]
  rw [sum]
  refine exp_smul_flips .periodic x sites ((List.nodup_finRange _).filter _) ?_
  intro i hi j hj _
  simp only [sites, List.mem_filter, decide_eq_true_eq] at hi hj
  exact offset_ne_of_parity h (iff_of_false hi.2 hj.2)

end
end Lean4QIntegrability.Blockade
