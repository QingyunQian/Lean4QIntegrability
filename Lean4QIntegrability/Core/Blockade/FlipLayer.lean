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

private theorem backtrack {i : Fin L} {u w : Basis b L} (h : ChangesAt i u w)
    (v : Basis b L) : ChangesAt i w v ↔ u = v := by
  constructor
  · intro g
    apply Subtype.ext
    funext j
    by_cases e : i = j
    · subst j
      have hn := h.2
      have gn := g.2
      omega
    · exact (h.1 j e).trans (g.1 j e)
  · rintro rfl
    exact ⟨fun j hn => (h.1 j hn).symm, h.2.symm⟩

/-- A second flip restores the input exactly when the intermediate word is legal. -/
theorem flip_square_entry (i : Fin L) (u v : Basis b L) :
    (flip b i * flip b i) u v =
      if u = v ∧ ∃ w : Basis b L, ChangesAt i u w then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : ∃ w : Basis b L, ChangesAt i u w
  · obtain ⟨w, hw⟩ := h
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
    · simp only [flip_entry, ite_eq_left hw, one_mul, backtrack hw,
        and_iff_left (show ∃ w : Basis b L, ChangesAt i u w from ⟨w, hw⟩)]
    intro z _ hz
    have reverse := (backtrack hw u).mpr rfl
    have invalid : ¬ ChangesAt i u z := fun g => hz ((backtrack reverse z).mp g).symm
    rw [flip_entry, ite_eq_right invalid, zero_mul]
  · rw [ite_eq_right (fun hy => h hy.2)]
    apply Finset.sum_eq_zero
    intro z _
    rw [flip_entry, ite_eq_right (fun g => h ⟨z, g⟩), zero_mul]

/-- The diagonal is `cosh x` on flippable words and one on blocked words.
Off the diagonal, the only possible transition has amplitude `sinh x`. -/
theorem flipFactor_entry (x : ℝ) (i : Fin L) (u v : Basis b L) :
    flipFactor b x i u v =
      if u = v then
        if ∃ w : Basis b L, ChangesAt i u w then (Real.cosh x : ℂ) else 1
      else if ChangesAt i u v then (Real.sinh x : ℂ) else 0 := by
  rw [flipFactor, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, flip_entry, flip_square_entry, Complex.real_smul, Complex.real_smul]
  by_cases same : u = v
  · subst v
    have fixed : ¬ ChangesAt i u u := fun h => h.2 rfl
    by_cases h : ∃ w : Basis b L, ChangesAt i u w <;> simp [fixed, h]
  · simp [same]

/-- Any order of sites separated along the cycle gives the same layer. -/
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

/- A flip at site five is blocked through the closing bond by an excitation
at site zero. Check both diagonal cases and the allowed and forbidden transitions. -/
example (x : ℝ) :
    let vac : Basis .periodic 6 := ⟨![0,0,0,0,0,0], by decide⟩
    let last : Basis .periodic 6 := ⟨![0,0,0,0,0,1], by decide⟩
    let first : Basis .periodic 6 := ⟨![1,0,0,0,0,0], by decide⟩
    let M := exp (x • flip .periodic (5 : Fin 6))
    M vac vac = Real.cosh x ∧ M vac last = Real.sinh x ∧
      M first first = 1 ∧ M vac first = 0 := by
  intro vac last first M
  have flipLast : ChangesAt 5 vac last := by decide +revert
  have legal : ∃ z, ChangesAt 5 vac z := ⟨last, flipLast⟩
  have blocked : ¬ ∃ z, ChangesAt 5 first z := by
    have zero := (blocked_square 5 first (by decide +revert)).1
    rw [flip_square_entry] at zero
    intro h
    rw [ite_eq_left ⟨rfl, h⟩] at zero
    exact one_ne_zero zero
  have noFirst : ¬ ChangesAt 5 vac first := by decide +revert
  have hlast : vac ≠ last := by decide +revert
  have hfirst : vac ≠ first := by decide +revert
  simp only [M, exp_smul_flip, flipFactor_entry, legal, blocked, flipLast, noFirst, hlast, hfirst,
    ↓reduceIte, and_self]

/- Specializing the general product keeps the two sublattices separate. -/
example (x : ℝ) :
    exp (x • evenFlips 6) = (([0, 2, 4] : List (Fin 6)).map (flipFactor .periodic x)).prod ∧
    exp (x • oddFlips 6) = (([1, 3, 5] : List (Fin 6)).map (flipFactor .periodic x)).prod :=
  ⟨exp_smul_evenFlips (by decide) x, exp_smul_oddFlips (by decide) x⟩

end
end Lean4QIntegrability.Blockade
