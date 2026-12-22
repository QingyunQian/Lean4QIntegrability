module

public import Lean4QIntegrability.Core.Matrix.PolarBand
public import Lean4QIntegrability.Core.Matrix.BlockDirection

/-! # Two decay estimates for a single direction of polar transport -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T W V E : Matrix ι ι ℂ}
variable {n b : ℕ} {P : Fin n → Matrix ι ι ℂ} {K t : ℝ}
variable {q d : ℕ} {C : ℝ}

/-- A dimension-independent constant for one direction of bandwidth `q`.
The term vanishes before taking the polar differential on all inputs
and outputs below its cutoff. -/
def polarTermBound (q : ℕ) (C t : ℝ) : ℝ :=
  9 * ((2 * (q : ℝ) + 1) * (Real.exp (|t| * q) * C))

theorem polarTermBound_nonneg (q : ℕ) (hC : 0 ≤ C) (t : ℝ) :
    0 ≤ polarTermBound q C t := by
  unfold polarTermBound
  positivity

theorem norm_polarTerm_conjugate_le (hP : BlockResolution P)
    (s : BandSimilarity P b T K) (small : bandError b K t ≤ 1 / 2)
    (hl : BlockDirection P q d C (T⁻¹ * E)) (hr : BlockDirection P q d C (E * T⁻¹)) :
    ‖bandWeight P t * polarTerm T E * bandWeight P (-t)‖ ≤ polarTermBound q C t := by
  have aux {X : Matrix ι ι ℂ} (a : BlockDirection P q d C X) :
      ‖bandWeight P t * X * (bandWeight P t)⁻¹‖ ≤
        (2 * (q : ℝ) + 1) * (Real.exp (|t| * q) * C) := by
    rw [hP.bandWeight_inv]
    exact (a.banded.norm_conjugate_le hP t).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a.norm_le
        (Real.exp_pos _).le) (by positivity))
  have w := s.polarWeight hP small
  rw [← hP.bandWeight_inv]
  exact norm_polarTerm_le s.unit w w (aux hl) (aux hr)
    (aux (hl.adjoint hP)) (aux (hr.adjoint hP))

/-- Exponential falloff across the block labels. -/
theorem polarTerm_block_decay (hP : BlockResolution P)
    (s : BandSimilarity P b T K) (small : bandError b K t ≤ 1 / 2)
    (hl : BlockDirection P q d C (T⁻¹ * E)) (hr : BlockDirection P q d C (E * T⁻¹))
    (i j : Fin n) :
    ‖P i * polarTerm T E * P j‖ ≤
      Real.exp (-t * Nat.dist i.val j.val) * polarTermBound q C t := by
  apply hP.block_decay _ _ (norm_polarTerm_conjugate_le hP s small hl hr)
  have neg : bandError b K (-t) ≤ 1 / 2 := by
    rwa [bandError, abs_neg]
  simpa only [neg_neg, polarTermBound, abs_neg] using
    norm_polarTerm_conjugate_le hP s neg hl hr

/-- Decay from the input block to the cutoff, even without weighting
the output. This saves a factor of the number of sites when summing. -/
theorem polarTerm_cutoff_decay (hP : BlockResolution P)
    (s : BandSimilarity P b T K) (ht : 0 ≤ t) (small : bandError b K t ≤ 1 / 2)
    (hl : BlockDirection P q d C (T⁻¹ * E)) (hr : BlockDirection P q d C (E * T⁻¹))
    (i j : Fin n) :
    ‖P i * polarTerm T E * P j‖ ≤
      Real.exp (-t * ((d : ℝ) - j.val)) * (9 * C) := by
  have aux {X : Matrix ι ι ℂ} (a : BlockDirection P q d C X) :
      ‖(1 : Matrix ι ι ℂ) * X * (bandWeight P t)⁻¹‖ ≤ Real.exp (-t * d) * C := by
    rw [one_mul, hP.bandWeight_inv]
    exact a.norm_right_le hP ht
  have b := norm_polarTerm_le s.unit (PolarWeight.one s.unit) (s.polarWeight hP small)
    (aux hl) (aux hr) (aux (hl.adjoint hP)) (aux (hr.adjoint hP))
  rw [one_mul, hP.bandWeight_inv, mul_left_comm (9 : ℝ)] at b
  exact hP.right_decay _ t d b i j

end
end Lean4QIntegrability.MatrixPath
