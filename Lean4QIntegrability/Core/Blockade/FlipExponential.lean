module

public import Lean4QIntegrability.Core.Blockade.FlipLayer
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Lean4QIntegrability.Core.Blockade.LayerCut

/-! # Uniform operator bounds for finite sets of blockade flips -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {L : ℕ}

/-- A physical flip is a Hermitian partial isometry. -/
theorem flip_norm_le_one (b : Boundary) (p : Fin L) : ‖flip b p‖ ≤ 1 := by
  let A := flip b p
  have herm : Aᴴ = A := (flip_hermitian p).eq
  have cube : A * A * A = A := flip_cubic p
  have sq := Matrix.l2_opNorm_conjTranspose_mul_self A
  have pr := Matrix.l2_opNorm_conjTranspose_mul_self (A * A)
  rw [herm] at sq
  rw [Matrix.conjTranspose_mul, herm, ← Matrix.mul_assoc, cube] at pr
  have bound : ‖A * A‖ ≤ 1 := by nlinarith
  change ‖A‖ ≤ 1
  nlinarith

private theorem norm_exp_le (X : Phys .periodic L) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  let : Nonempty (Basis .periodic L) := ⟨⟨fun _ => 0, fun _ _ => Or.inl rfl⟩⟩
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine HasSum.norm_le_of_bounded (NormedSpace.expSeries_summable' (𝕂 := ℝ) X).hasSum
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖X‖).hasSum ?_
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le X n) (by positivity)

/-- A finite set of gates with one real time parameter. -/
def flipExponential (s : Finset (Fin L)) (t : ℝ) : Phys .periodic L :=
  exp (t • ∑ j ∈ s, flip .periodic j)

theorem flipExponential_norm (s : Finset (Fin L)) (t : ℝ) :
    ‖flipExponential s t‖ ≤ Real.exp (s.card * |t|) := by
  have bound : ‖∑ j ∈ s, flip .periodic j‖ ≤ (s.card : ℝ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => flip_norm_le_one .periodic j).trans ?_)
    simp
  refine (norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right bound (abs_nonneg _)

theorem flipExponential_inv (s : Finset (Fin L)) (t : ℝ) :
    (flipExponential s t)⁻¹ = flipExponential s (-t) := by
  rw [flipExponential, flipExponential, neg_smul, Matrix.exp_neg]

theorem flipExponential_isUnit (s : Finset (Fin L)) (t : ℝ) :
    IsUnit (flipExponential s t) := Matrix.isUnit_exp _

theorem flipExponential_hermitian (s : Finset (Fin L)) (t : ℝ) :
    (flipExponential s t).IsHermitian := by
  exact ((Tiling.sum_hermitian s).smul (IsSelfAdjoint.all t)).exp

theorem flipFactor_inv (b : Boundary) (t : ℝ) (j : Fin L) :
    (flipFactor b t j)⁻¹ = flipFactor b (-t) j := by
  rw [← exp_smul_flip, ← exp_smul_flip, neg_smul, Matrix.exp_neg]

/-- Two disjoint, individually arbitrary parts of a separated layer
exponentiate independently. -/
theorem flipExponential_split (s : Finset (Fin L))
    (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q)
    (inside : Fin L → Prop) [DecidablePred inside] (t : ℝ) :
    flipExponential s t =
      flipExponential (s.filter inside) t * flipExponential (s.filter fun p => ¬inside p) t := by
  unfold flipExponential
  rw [← Finset.sum_filter_add_sum_filter_not s inside, smul_add]
  apply Matrix.exp_add_of_commute
  apply Commute.smul_left
  apply Commute.smul_right
  refine Commute.sum_left _ _ _ fun p hp => Commute.sum_right _ _ _ fun q hq => ?_
  obtain ⟨sp, onP⟩ := Finset.mem_filter.mp hp
  obtain ⟨sq, offQ⟩ := Finset.mem_filter.mp hq
  have ne : p ≠ q := by rintro rfl; exact offQ onP
  exact flip_commute ne (sep p sp q sq ne) (sep q sq p sp ne.symm)

end
end Lean4QIntegrability.Blockade
