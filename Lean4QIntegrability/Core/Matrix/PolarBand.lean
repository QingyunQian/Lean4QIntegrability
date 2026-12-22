module

public import Lean4QIntegrability.Core.Matrix.PolarTerm
public import Lean4QIntegrability.Core.Matrix.BandRelative

/-! # Small exponential weights for banded polar transport -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T W V E : Matrix ι ι ℂ}
variable {n b : ℕ} {P : Fin n → Matrix ι ι ℂ} {K t : ℝ}

/-- Invertibility and bandwidth, with uniform bounds for changing the
coordinates of each block projection in both directions. -/
structure BandSimilarity (P : Fin n → Matrix ι ι ℂ) (b : ℕ) (T : Matrix ι ι ℂ)
    (K : ℝ) : Prop where
  unit : IsUnit T
  forward : Banded P b T
  back : Banded P b T⁻¹
  nonneg : 0 ≤ K
  left : ∀ i, ‖T⁻¹ * P i * T‖ ≤ K
  right : ∀ i, ‖T * P i * T⁻¹‖ ≤ K

private theorem double_relative (h : IsUnit T) (W V : Matrix ι ι ℂ) :
    (double T)⁻¹ * bothBlocks W * double T * bothBlocks V - 1 =
      fromBlocks ((star T)⁻¹ * W * star T * V - 1) 0 0 (T⁻¹ * W * T * V - 1) := by
  rw [double_inv h, ← bothBlocks_one]
  simp only [double, bothBlocks, star_eq_conjTranspose, fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem bothBlocks_hermitian (h : W.IsHermitian) : (bothBlocks W).IsHermitian := by
  rw [IsHermitian, bothBlocks, fromBlocks_conjTranspose, h.eq, conjTranspose_zero]

theorem BandSimilarity.adjoint (s : BandSimilarity P b T K) (hP : BlockResolution P) :
    BandSimilarity P b (star T) K := by
  have inv : star T⁻¹ = (star T)⁻¹ := conjTranspose_nonsing_inv T
  refine ⟨s.unit.star, s.forward.conjTranspose hP, ?_, s.nonneg, ?_, ?_⟩
  · rw [← inv]
    exact s.back.conjTranspose hP
  · intro i
    have a := s.right i
    rw [← norm_star, star_mul, inv, star_mul, (hP.hermitian i).isSelfAdjoint.star_eq,
      ← Matrix.mul_assoc] at a
    exact a
  intro i
  have a := s.left i
  rw [← norm_star, star_mul, star_mul, inv, (hP.hermitian i).isSelfAdjoint.star_eq,
    ← Matrix.mul_assoc] at a
  exact a

private theorem BandSimilarity.left_le (s : BandSimilarity P b T K)
    (hP : BlockResolution P) (t : ℝ) :
    ‖(double T)⁻¹ * bothBlocks (bandWeight P t) * double T * bothBlocks (bandWeight P (-t)) - 1‖ ≤
      bandError b K t := by
  rw [double_relative s.unit, norm_blockDiag]
  have a := s.adjoint hP
  exact max_le (hP.norm_bandWeight_sub_one_le a.unit a.forward a.back a.nonneg a.left t)
    (hP.norm_bandWeight_sub_one_le s.unit s.forward s.back s.nonneg s.left t)

/-- Small exponential weights are admissible for polar transport. No
bound on the norm of the full matrix or its inverse is needed. -/
theorem BandSimilarity.polarWeight (s : BandSimilarity P b T K)
    (hP : BlockResolution P) (small : bandError b K t ≤ 1 / 2) :
    PolarWeight T (bandWeight P t) := by
  have a := hP.bandWeight_isUnit t
  refine ⟨a, ?_, ?_⟩
  · rw [bothBlocks_inv a, hP.bandWeight_inv]
    exact (s.left_le hP t).trans small
  rw [bothBlocks_inv a, hP.bandWeight_inv, ← norm_star, star_sub, star_one, star_mul,
    star_mul, star_mul, (double_hermitian T).inv.isSelfAdjoint.star_eq,
    (double_hermitian T).isSelfAdjoint.star_eq,
    (bothBlocks_hermitian (hP.bandWeight_hermitian t)).isSelfAdjoint.star_eq,
    (bothBlocks_hermitian (hP.bandWeight_hermitian (-t))).isSelfAdjoint.star_eq,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have neg := s.left_le hP (-t)
  rw [neg_neg, bandError, abs_neg] at neg
  exact neg.trans small

end
end Lean4QIntegrability.MatrixPath
