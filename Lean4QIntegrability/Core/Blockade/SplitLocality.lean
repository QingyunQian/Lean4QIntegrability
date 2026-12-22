module

public import Lean4QIntegrability.Core.Blockade.SplitGenerator
public import Lean4QIntegrability.Core.Matrix.BandTransport
public import Lean4QIntegrability.Core.Matrix.BandVector

/-! # Uniformly localized densities after backward split transport -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath
open scoped Matrix.Norms.L2Operator

variable {L : ℕ} {u B : ℝ}

open Set

private theorem splitTransport_star_action (X : Phys .periodic L) (hu : 0 ≤ u) :
    let A := evenFlips L
    let Y := oddFlips L
    let V := splitTransport A Y u hu
    star (splitTransport (hsLie A) (hsLie Y) u hu) *ᵥ X.vec = (star V * X * V).vec := by
  dsimp only
  rw [← hsAd_splitTransport, star_eq_conjTranspose (hsAd _), ← hsAd_conjTranspose,
    hsAd_mulVec, ← star_eq_conjTranspose,
    Matrix.inv_eq_right_inv (mem_unitaryGroup_iff'.mp (splitTransport_mem _ _ _ _))]

/-- Backward split transport sends any vector with a positive
exponential weight to a vector with a possibly smaller positive
weight. Both the output exponent and the loss are uniform in length
and in the choice of the step within a fixed compact interval. -/
theorem exists_splitTransport_weight (B : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ {L : ℕ}, Even L → ∀ {u : ℝ} (hu : u ∈ Icc 0 B),
      ∀ X : Phys .periodic L, let V := splitTransport (evenFlips L) (oddFlips L) u hu.1
      ‖WithLp.toLp 2 (bandWeight (centeredBridgeBlocks L) a *ᵥ (star V * X * V).vec)‖ ≤
        C * ‖WithLp.toLp 2 (bandWeight (centeredBridgeBlocks L) p *ᵥ X.vec)‖ := by
  obtain ⟨C, a, hc, ha, bound⟩ := exists_split_generator_decay B
  let t := min p (a / 2)
  have ht : 0 < t := lt_min hp (by positivity)
  refine ⟨t * Real.exp (-bandFlowRate C a * B), Real.exp (bandFlowRate C a * B),
    mul_pos ht (Real.exp_pos _), Real.exp_pos _, ?_⟩
  intro L even u hu X
  have hP := centeredBridgeBlocks_resolution L
  have e := hP.norm_bandWeight_star_splitTransport_le
    (X := hsLie (evenFlips L)) (Y := hsLie (oddFlips L)) hc ha ht.le (min_le_right _ _)
    (fun z hz => bound even (by rw [abs_of_nonneg hz.1]; exact hz.2)) hu
    (WithLp.toLp 2 X.vec)
  have mono := hP.bandWeight_apply_mono (WithLp.toLp 2 X.vec)
    (show t ≤ p from min_le_left _ _)
  dsimp only
  simp only [Matrix.toEuclideanCLM_toLp, splitTransport_star_action] at e
  exact e.trans (mul_le_mul_of_nonneg_left mono (Real.exp_pos _).le)

/-- A bound on each physical block of a transported density follows
from a normalized exponential bound on the initial density. -/
theorem exists_splitTransport_components (B : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ ∀ {L : ℕ}, Even L → ∀ {u : ℝ} (hu : u ∈ Icc 0 B),
      ∀ {X Y : Phys .periodic L} {K : ℝ} (i : Fin (L / 2 + 1)),
      let V := splitTransport (evenFlips L) (oddFlips L) u hu.1
      ‖WithLp.toLp 2 (bandWeight (centeredBridgeBlocks L) p *ᵥ X.vec)‖ ≤
          Real.sqrt (Fintype.card (Basis .periodic L)) * K →
      centeredBridgeBlocks L i *ᵥ (star V * X * V).vec = Y.vec →
      Physical.hsSquared Y ≤ C * K ^ 2 * ρ ^ i.val := by
  obtain ⟨a, C, ha, hc, est⟩ := exists_splitTransport_weight B hp
  refine ⟨Real.exp (-2 * a), C ^ 2, Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith),
    by positivity, ?_⟩
  intro L even u hu X Y K i V hx h
  have e := (est even hu X).trans (mul_le_mul_of_nonneg_left hx hc.le)
  rw [mul_left_comm C] at e
  simpa only [mul_pow] using
    (centeredBridgeBlocks_resolution L).hsSquared_le_of_bandWeight i h e

end
end Lean4QIntegrability.Blockade
