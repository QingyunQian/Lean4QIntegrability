module

public import Lean4QIntegrability.Core.Blockade.BridgeProjection
public import Lean4QIntegrability.Core.Blockade.BridgeTranslation
public import Lean4QIntegrability.Core.Quasilocal.Completion

/-! # Physical components of the centered projection decomposition -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

namespace Blockade

open Matrix MatrixPath

variable {L : ℕ}

/-- The physical matrix whose vectorization is the radius-`j` component. -/
def centeredBridgeComponent (j : Fin (L / 2 + 1)) (X : Phys .periodic L) : Phys .periodic L :=
  Matrix.of fun a b => (centeredBridgeBlocks L j *ᵥ X.vec) (b, a)

theorem centeredBridgeComponent_vec (j : Fin (L / 2 + 1)) (X : Phys .periodic L) :
    (centeredBridgeComponent j X).vec = centeredBridgeBlocks L j *ᵥ X.vec := rfl

theorem centeredBridgeComponent_mem (j : Fin (L / 2 + 1)) (X : Phys .periodic L) :
    centeredBridgeComponent j X ∈ centeredBridgeAlgebra L j.val := by
  obtain ⟨Q, hQ, eq⟩ := centeredBridgeBlocks_range j X.vec
  rw [show centeredBridgeComponent j X = Q from Matrix.vec_inj.mp eq]
  exact hQ

theorem sum_centeredBridgeComponent (X : Phys .periodic L) :
    ∑ j, centeredBridgeComponent j X = X := by
  apply Matrix.vec_inj.mp
  rw [Matrix.vec_sum]
  simp only [centeredBridgeComponent_vec, ← Matrix.sum_mulVec,
    (centeredBridgeBlocks_resolution L).sum, Matrix.one_mulVec]

end Blockade

namespace BlockadeFamily

open Blockade

variable (H : BlockadeFamily .periodic)

/-- Decompose a physical matrix at each length without choosing any
coordinates besides the given legal basis. -/
def projectionLayers (X : H.toPhysical.OperatorFamily) : H.toPhysical.LayerFamily :=
  fun L hL j => centeredBridgeComponent j (X L hL)

/-- An averaged density with converging representatives of its projected
interior components is quasilocal if all components, including the last,
satisfy one length-independent exponential bound. -/
theorem ql_of_projectionLayers
    (A X : H.toPhysical.OperatorFamily) (B : ℕ) (d : H.toPhysical.DensityFamily)
    (averaged : ∀ L hL, B ≤ L → H.toPhysical.centeredPerSite A L hL =
      H.toPhysical.translationAverage L hL (X L hL))
    (converges : H.toPhysical.DensityConverges d)
    (interior : ∀ L hL, B ≤ L → ∀ r : Fin (L / 2),
      H.projectionLayers X L hL r.castSucc =
        H.toPhysical.embedDensity L hL r.val r.isLt (d r.val L hL))
    {K ρ : ℝ} (hK : 0 < K) (hρ : 0 < ρ) (decay : ρ < 1)
    (bound : ∀ L hL, B ≤ L → ∀ r,
      Physical.hsSquared (H.projectionLayers X L hL r) ≤ K * ρ ^ r.val) :
    H.toPhysical.QL A := by
  have layers : H.toPhysical.AveragedLayers A B d (H.projectionLayers X) := by
    refine ⟨converges, interior, ?_⟩
    intro L hL large
    rw [averaged L hL large]
    exact congrArg (H.toPhysical.translationAverage L hL)
      (sum_centeredBridgeComponent (X L hL)).symm
  exact layers.ql_of_hsSquared (fun L hL _ => H.toPhysical_shiftInvariant L hL) hK hρ decay bound

end BlockadeFamily

end
end Lean4QIntegrability
