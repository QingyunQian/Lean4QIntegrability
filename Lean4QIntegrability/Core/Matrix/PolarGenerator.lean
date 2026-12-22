module

public import Lean4QIntegrability.Core.Matrix.PolarDecay
public import Lean4QIntegrability.Core.Matrix.FiberDecay

/-! # Exponential block decay of a polar transport generator -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T W V E : Matrix ι ι ℂ}
variable {n b : ℕ} {P : Fin n → Matrix ι ι ℂ} {K t : ℝ}

/-- The finite-size generator bound depends on the local estimates, on
the decay rate, and on how many sites can have the same cutoff. -/
def polarGeneratorBound (q M : ℕ) (C t : ℝ) : ℝ :=
  (2 + (1 - Real.exp (-t))⁻¹) * M * max (polarTermBound q C t) (9 * C)

theorem polarGeneratorBound_nonneg (q M : ℕ) {C : ℝ} (hc : 0 ≤ C) (ht : 0 < t) :
    0 ≤ polarGeneratorBound q M C t := by
  have g := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  unfold polarGeneratorBound
  exact mul_nonneg (by positivity) (le_max_of_le_right (by positivity))

private theorem dist_sum_le (i j : ℕ) {R : ℝ} (hr : 0 ≤ R) :
    j + (Nat.dist i j : ℝ) + R ≤ (2 + R) * (1 + i + j) := by
  have z : (Nat.dist i j : ℝ) ≤ i + (j : ℝ) := by
    exact_mod_cast (show Nat.dist i j ≤ i + j by unfold Nat.dist; omega)
  nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]

/-- The weighted bounds on a fixed banded matrix and its infinitesimal
directions imply exponential block decay with at most linear growth in
the block labels. The underlying path need only be differentiable at
the specified time. -/
theorem polar_generator_decay (hP : BlockResolution P)
    {D : ℝ → Matrix ι ι ℂ} (hd : Continuous D) (unit : ∀ u, IsUnit (D u))
    {u : ℝ} (diff : DifferentiableAt ℝ D u)
    (s : BandSimilarity P b (D u) K) (ht : 0 < t) (small : bandError b K t ≤ 1 / 2)
    {α : Type*} {J : Finset α} {X : α → Matrix ι ι ℂ} (sum : ∑ l ∈ J, X l = deriv D u)
    {d : α → ℕ} {q M : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (cover : ∀ r, (J.filter fun l => d l = r).card ≤ M)
    (hl : ∀ l ∈ J, BlockDirection P q (d l) C ((D u)⁻¹ * X l))
    (hr : ∀ l ∈ J, BlockDirection P q (d l) C (X l * (D u)⁻¹)) (i j : Fin n) :
    ‖P i * generator (fun y => polar (D y)) u * P j‖ ≤
      polarGeneratorBound q M C t * (1 + i.val + j.val) *
        Real.exp (-t * Nat.dist i.val j.val) := by
  let A := max (polarTermBound q C t) (9 * C)
  have ha : 0 ≤ A := le_max_of_le_right (by positivity)
  let f (l : α) := ‖P i * polarTerm (D u) (X l) * P j‖
  have block (l : α) (mem : l ∈ J) : f l ≤ Real.exp (-t * Nat.dist i.val j.val) * A :=
    (polarTerm_block_decay hP s small (hl l mem) (hr l mem) i j).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
  have cut (l : α) (mem : l ∈ J) : f l ≤ Real.exp (-t * ((d l : ℝ) - j.val)) * A :=
    (polarTerm_cutoff_decay hP s ht.le small (hl l mem) (hr l mem) i j).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
  rw [← sum_polarTerm hd unit diff sum, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ((sum_le_of_two_decays cover ht ha j.val
    (Nat.dist i.val j.val) block cut).trans ?_)
  have g := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  refine (mul_le_mul_of_nonneg_right (dist_sum_le i.val j.val (inv_nonneg.mpr g.le))
    (by positivity)).trans ?_
  unfold polarGeneratorBound A
  exact le_of_eq (by ring)

end
end Lean4QIntegrability.MatrixPath
