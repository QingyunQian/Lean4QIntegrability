module

public import Lean4QIntegrability.Core.Blockade.BridgeRelation
public import Lean4QIntegrability.Core.Blockade.BridgeLayerTransfer
public import Lean4QIntegrability.Core.Matrix.HSAdjoint

/-! # Alternating layers preserve common local sections -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

open Matrix MatrixPath NormedSpace
open scoped Matrix.Norms.L2Operator

variable {L : ℕ}

theorem hsAd_hsVector (D X : Phys .periodic L) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (hsAd D) (hsVector X) = hsVector (D * X * D⁻¹) :=
  toEuclideanLin_hsVector _ (hsAd_mulVec D X)

theorem hsAd_exp_hsVector (A X : Phys .periodic L) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (hsAd (exp (t • A))) (hsVector X) =
      hsVector (exp (t • A) * X * exp ((-t) • A)) := by
  rw [hsAd_hsVector, neg_smul, Matrix.exp_neg]

theorem preservesSections_evenFlips (t : ℝ) :
    PreservesSections evenLengths bridgeRelation
      (fun L v => Matrix.toEuclideanCLM (𝕜 := ℂ) (hsAd (exp (t • evenFlips L))) v) := by
  intro r
  refine ⟨r + 1, ?_⟩
  filter_upwards [eventually_room (r + 1), eventually_evenLengths] with L h hl
  filter_upwards [eventually_room (r + 1), eventually_evenLengths] with M k hm v w rel
  obtain ⟨Q, rfl, rfl⟩ := (mem_bridgeRelation (by omega : r + 1 < L / 2)
    (by omega : r + 1 < M / 2)).mp rel
  refine (mem_bridgeRelation h k).mpr
    ⟨⟨_, centeredBridgeAlgebra_conjugate_evenFlips Q.property hl t⟩,
      hsAd_exp_hsVector _ _ _, ?_⟩
  rw [hsAd_exp_hsVector, centeredBridgeTransfer_evenFlips h k Q hl hm t]

theorem preservesSections_oddFlips (t : ℝ) :
    PreservesSections evenLengths bridgeRelation
      (fun L v => Matrix.toEuclideanCLM (𝕜 := ℂ) (hsAd (exp (t • oddFlips L))) v) := by
  intro r
  refine ⟨r + 1, ?_⟩
  filter_upwards [eventually_room (r + 1), eventually_evenLengths] with L h hl
  filter_upwards [eventually_room (r + 1), eventually_evenLengths] with M k hm v w rel
  obtain ⟨Q, rfl, rfl⟩ := (mem_bridgeRelation (by omega : r + 1 < L / 2)
    (by omega : r + 1 < M / 2)).mp rel
  refine (mem_bridgeRelation h k).mpr
    ⟨⟨_, centeredBridgeAlgebra_conjugate_oddFlips Q.property hl t⟩,
      hsAd_exp_hsVector _ _ _, ?_⟩
  rw [hsAd_exp_hsVector, centeredBridgeTransfer_oddFlips h k Q hl hm t]

end Lean4QIntegrability.Blockade
