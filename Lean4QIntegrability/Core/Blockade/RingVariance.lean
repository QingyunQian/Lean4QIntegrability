module

public import Lean4QIntegrability.Core.Blockade.RingBridge
public import Lean4QIntegrability.Core.Blockade.BridgeVarianceTest
public import Lean4QIntegrability.Core.Blockade.RingSumKernel

/-! # An exact finite test for positive variance of a periodic density -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Physical Filter Topology

variable {k L N : ℕ} (D : Op (Fin 2) (Fin k))

private theorem scalar_propagates (hl : 2 * k + 1 ≤ L) (hn : 2 * k + 1 ≤ N)
    {z : ℂ} (eq : ringSum (show k ≤ L by omega) D = z • 1) :
    ringSum (show k ≤ N by omega) D = (z / L * N) • 1 := by
  have nz : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have e := ringSum_zero_iff hl hn (D - (z / L) • 1)
  simp only [ringSum_sub, ringSum_smul, ringSum_one, smul_smul, div_mul_cancel₀ z nz,
    sub_eq_zero] at e
  exact e.mp eq

/-- The scalar part scales with the length, but scalarity itself is
independent of the circumference once the range fits strictly inside half. -/
theorem ringSum_scalar_iff (hl : 2 * k + 1 ≤ L) (hn : 2 * k + 1 ≤ N) :
    (∃ z : ℂ, ringSum (show k ≤ L by omega) D = z • 1) ↔
      ∃ z : ℂ, ringSum (show k ≤ N by omega) D = z • 1 :=
  ⟨fun ⟨_, eq⟩ => ⟨_, scalar_propagates D hl hn eq⟩,
   fun ⟨_, eq⟩ => ⟨_, scalar_propagates D hn hl eq⟩⟩

/-- Values at lengths below the width do not enter the limit. -/
def ringVariance (L : ℕ) : ℝ :=
  if h : k ≤ L then hsSquared (centered (ringSum h D)) / L else 0

/-- One finite computation decides positivity in the thermodynamic limit
for a fixed density. Both odd and even circumferences have the same limit. -/
theorem exists_ringVariance :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (ringVariance D) atTop (𝓝 c) ∧
      ∀ L (_ : 2 * k + 1 ≤ L), 0 < c ↔ ¬∃ z : ℂ, ringSum (show k ≤ L by omega) D = z • 1 := by
  obtain ⟨c, pos, test, lim⟩ := exists_bridgeSum_variance (bridgeRestrict D)
  refine ⟨c, pos, ?_, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat (k + 2)]
    have fits : ∀ n : ℕ, k + 2 ≤ n + (k + 2) := fun _ => Nat.le_add_left _ _
    refine (lim (tendsto_add_atTop_nat (k + 2)) fits).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [ringVariance, dite_eq_left (by omega), ringSum_eq_sum_bridgeRegion (fits n)]
  intro L hl
  let N := 2 * k + 6
  have fit : k + 2 ≤ N := by dsimp [N]; omega
  have e := test N le_rfl
  rw [← ringSum_eq_sum_bridgeRegion fit D] at e
  exact e.trans (not_congr (ringSum_scalar_iff D (by dsimp [N]; omega) hl))

end
end Lean4QIntegrability.Blockade
