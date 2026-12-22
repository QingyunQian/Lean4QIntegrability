module

public import Lean4QIntegrability.Core.Blockade.SplitEnergyTerm
public import Lean4QIntegrability.Core.Blockade.SplitLogWeight
public import Lean4QIntegrability.Core.Blockade.SplitLocality

/-! # Exponential decay of the local contributions after polar transport -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath
open scoped Matrix.Norms.L2Operator

variable {L : ℕ} {u B : ℝ}

/-- At either of the two sites of the fundamental cell the transported
logarithmic contribution has a uniform positive weight. -/
theorem exists_splitEnergyTerm_weight (B : ℝ) :
    ∃ K a : ℝ, 0 < K ∧ 0 < a ∧ ∀ {L : ℕ}, Even L → ∀ j : Fin L, j.val ≤ 1 →
      ∀ {u : ℝ} (hu : 0 ≤ u), u ≤ B →
        ‖WithLp.toLp 2 (bandWeight (centeredBridgeBlocks L) a *ᵥ (splitEnergyTerm j u hu).vec)‖ ≤
        Real.sqrt (Fintype.card (Basis .periodic L)) * K := by
  obtain ⟨s, hs, radius⟩ := exists_bandError_radius 2 (Real.exp (48 * B))
  obtain ⟨a, C, ha, hc, tr⟩ := exists_splitTransport_weight B hs
  refine ⟨C * (5 * Real.exp (4 * s + 28 * B)), a, by positivity, ha, ?_⟩
  intro L even j near u hu large
  have start := splitLogTerm_weighted_cell even j near hs.le hu large
    (radius s (abs_of_pos hs).le)
  refine (tr even ⟨hu, large⟩ (splitLogTerm j u)).trans ?_
  rw [mul_left_comm _ C]
  exact mul_le_mul_of_nonneg_left start hc.le

/-- The estimate includes the terminal block, even though it need not
have a density representative on a smaller interval. -/
theorem exists_splitEnergyTerm_decay (B : ℝ) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {L : ℕ}, Even L → ∀ j : Fin L, j.val ≤ 1 →
      ∀ {u : ℝ} (hu : 0 ≤ u), u ≤ B → ∀ i : Fin (L / 2 + 1),
        Physical.hsSquared (centeredBridgeComponent i (splitEnergyTerm j u hu)) ≤
          K * ρ ^ i.val := by
  obtain ⟨K, a, hk, ha, est⟩ := exists_splitEnergyTerm_weight B
  refine ⟨K ^ 2, Real.exp (-2 * a), by positivity, Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith), ?_⟩
  intro L even j near u hu large i
  exact (centeredBridgeBlocks_resolution L).hsSquared_le_of_bandWeight i
    (centeredBridgeComponent_vec _ _).symm (est even j near hu large)

private theorem hsSquared_half_sum (i : Fin (L / 2 + 1)) (X Y : Phys .periodic L)
    {c : ℝ} (hx : Physical.hsSquared (centeredBridgeComponent i X) ≤ c)
    (hy : Physical.hsSquared (centeredBridgeComponent i Y) ≤ c) :
    Physical.hsSquared (centeredBridgeComponent i ((1 / 2 : ℝ) • (X + Y))) ≤ c := by
  have eq : centeredBridgeComponent i ((1 / 2 : ℝ) • (X + Y)) =
      (1 / 2 : ℝ) • (centeredBridgeComponent i X + centeredBridgeComponent i Y) := by
    apply Matrix.vec_inj.mp
    simp only [centeredBridgeComponent_vec, vec_smul, vec_add,
      Matrix.mulVec_smul, Matrix.mulVec_add]
  rw [eq, ← Complex.coe_smul, Physical.hsSquared_smul, Complex.normSq_ofReal]
  linarith [Physical.hsSquared_add_le (centeredBridgeComponent i X) (centeredBridgeComponent i Y)]

/-- Averaging the two contributions preserves the same decay bound. -/
theorem exists_splitEnergyPair_decay (B : ℝ) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {L : ℕ}, Even L → ∀ j k : Fin L, j.val ≤ 1 → k.val ≤ 1 →
      ∀ {u : ℝ} (hu : 0 ≤ u), u ≤ B → ∀ i : Fin (L / 2 + 1),
        Physical.hsSquared (centeredBridgeComponent i
          ((1 / 2 : ℝ) • (splitEnergyTerm j u hu + splitEnergyTerm k u hu))) ≤
          K * ρ ^ i.val := by
  obtain ⟨K, ρ, hk, hr, lt, est⟩ := exists_splitEnergyTerm_decay B
  refine ⟨K, ρ, hk, hr, lt, ?_⟩
  intro L even j k hj hq u hu large i
  exact hsSquared_half_sum i _ _ (est even j hj hu large i) (est even k hq hu large i)

end
end Lean4QIntegrability.Blockade
