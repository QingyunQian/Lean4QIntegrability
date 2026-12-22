module

public import Lean4QIntegrability.Core.Blockade.SplitDensity

/-! # Split densities in a fixed window -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Matrix MatrixPath Filter
open scoped Matrix.Norms.L2Operator

namespace Blockade

variable {D : ∀ L, Phys .periodic L}

/-- At a fixed radius, approximation by common sections already controls
the exponential weight. The coefficients in the window may depend on the size. -/
theorem SplitLocalDensity.of_window
    (a : Approximable evenLengths bridgeSections (fun L => hsVector (D L)))
    (r : ℕ) (mem : ∀ᶠ L in evenLengths, D L ∈ centeredBridgeAlgebra L r) :
    SplitLocalDensity D := by
  obtain ⟨C, hc, estimate⟩ := a.bounded innerLimits_bridgeSections.bounded
  refine ⟨a, 1, Real.exp r * C, zero_lt_one, by positivity, ?_⟩
  filter_upwards [mem, estimate] with L hL bound
  have h := (centeredBridgeBlocks_resolution L).norm_bandWeight_apply_le
    (show (0 : ℝ) ≤ 1 by norm_num) (centeredBridgeBlocks_vanish hL)
  have norm : ‖WithLp.toLp 2 (D L).vec‖ =
      Real.sqrt (Fintype.card (Basis .periodic L)) * ‖hsVector (D L)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [norm_vec_sq_eq_card_mul_hsSquared, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      norm_hsVector_sq]
  refine h.trans ?_
  rw [one_mul, norm, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le)
    (Real.sqrt_nonneg _)

/-- Fixed bridge data are an immediate source of admissible densities. -/
theorem SplitLocalDensity.of_mem_bridgeSections
    (mem : (fun L => hsVector (D L)) ∈ bridgeSections) : SplitLocalDensity D := by
  obtain ⟨r, E, eq⟩ := mem_bridgeSections.mp mem
  refine .of_window (.of_mem mem) (r + 1) ?_
  filter_upwards [eq] with L hL
  obtain ⟨room, ident⟩ := hL
  have h : D L = (centeredBridgeEquiv room E).val := (hsVectorEquiv L).injective ident
  exact h.symm ▸ (centeredBridgeEquiv room E).property

end Blockade

end
end Lean4QIntegrability
