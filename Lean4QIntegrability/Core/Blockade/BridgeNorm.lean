module

public import Lean4QIntegrability.Core.Blockade.BridgeMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.FinCases

/-! # Operator norms of fixed-endpoint blockade regions -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open scoped Matrix.Norms.L2Operator

variable {L m : ℕ} (h : m + 2 ≤ L) (i : Fin L) (D : BridgeOperator m)

/-- Physical compression cannot increase the maximum sector norm. -/
theorem bridgeRegion_norm_le {K : ℝ} (bound : ∀ a z, ‖D a z‖ ≤ K) :
    ‖bridgeRegion h i D‖ ≤ K := by
  refine (NonUnitalStarAlgHom.norm_apply_le (bridgeRegionHom h i) D).trans ?_
  rw [pi_norm_le_iff_of_nonempty]
  intro a
  rw [pi_norm_le_iff_of_nonempty]
  exact bound a

private theorem count_pos {n : ℕ} (hn : 0 < n) (a z : Fin 2) : 0 < bridgeCount n a z := by
  obtain ⟨e00, e10, e01, e11⟩ := bridgeCounts n
  fin_cases a <;> fin_cases z <;> simp only [Fin.zero_eta, Fin.mk_one, e00, e10, e01, e11]
    <;> apply Nat.fib_pos.mpr <;> omega

/-- A single unused exterior site suffices to realize every legal sector,
since it can separate a pair of occupied endpoints. -/
theorem bridgeRegion_injective (room : m + 3 ≤ L) : Function.Injective (bridgeRegion h i) := by
  intro D E same
  funext a z
  ext u v
  have count : 0 < blockCount i a u.val z := by
    rw [blockCount_eq h, ite_eq_left u.property]
    exact count_pos (by omega) _ _
  obtain ⟨⟨x, label⟩⟩ := Fintype.card_pos_iff.mp count
  simp only [blockLabel, Prod.mk.injEq] at label
  obtain ⟨rfl, _, rfl⟩ := label
  have lhs := bridgeInclusion_entry h i x (bridgeRegion_bridgeInclusion h i D x) u v
  have rhs := bridgeInclusion_entry h i x (bridgeRegion_bridgeInclusion h i E x) u v
  rw [same] at lhs
  exact lhs.symm.trans rhs

/-- With an unused exterior site the norm is exactly the maximum over
the four fixed-endpoint sectors. -/
theorem bridgeRegion_norm (room : m + 3 ≤ L) : ‖bridgeRegion h i D‖ = ‖D‖ :=
  NonUnitalStarAlgHom.norm_map (bridgeRegionHom h i) (bridgeRegion_injective h i room) D

end
end Lean4QIntegrability.Blockade
