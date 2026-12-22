module

public import Lean4QIntegrability.Core.Blockade.BridgeTests

/-! # Quasilocality from fixed local tests and uniform projection decay -/

@[expose] public section

namespace Lean4QIntegrability.BlockadeFamily
noncomputable section

open Blockade Matrix Physical Filter Topology

variable (H : BlockadeFamily .periodic)

/-- Each fixed positive-radius test has a limit along the allowed sizes.
The identity in the first such algebra also tests the scalar component. -/
def ProjectionTests (X : H.toPhysical.OperatorFamily) : Prop :=
  ∀ r, ∀ D : BridgeOperator (2 * r + 1), ∃ z, Tendsto
    (fun L : H.sizes => centeredTest D (X L.val L.property)) H.toPhysical.lengthFilter (𝓝 z)

/-- Full-space representatives of all interior difference projections.
Representatives beyond the terminal radius are unused. -/
def projectionDensity (X : H.toPhysical.OperatorFamily) : H.toPhysical.DensityFamily
  | 0, L, hL => normalizedTrace (X L hL) • 1
  | r + 1, L, hL => bridgeDensity (differenceData r (X L hL))

theorem projectionDensity_converges (X : H.toPhysical.OperatorFamily)
    (tests : H.ProjectionTests X) : H.toPhysical.DensityConverges (H.projectionDensity X) := by
  have grow : Tendsto (fun L : H.sizes => L.val) H.toPhysical.lengthFilter atTop := tendsto_comap
  let Y := fun L : H.sizes => X L.val L.property
  intro r
  cases r with
  | zero =>
    obtain ⟨z, hz⟩ := tendsto_normalizedTrace_of_centeredTest (r := 0) grow Y (tests 0)
    refine ⟨z • 1, fun i j => ?_⟩
    exact hz.mul_const ((1 : Op (Fin 2) (Fin 1)) i j)
  | succ n =>
    obtain ⟨D, hd⟩ := tendsto_centeredDifferences (r := n) grow Y (tests n)
    exact ⟨bridgeDensity D, tendsto_bridgeDensity (d := fun L => differenceData n (Y L)) hd⟩

/-- Every interior projection is the physical embedding of its canonical
representative. No choice of coordinates is needed at the last radius. -/
theorem projectionLayers_eq_embedDensity (X : H.toPhysical.OperatorFamily) (L : ℕ)
    (hL : L ∈ H.sizes) (r : Fin (L / 2)) :
    H.projectionLayers X L hL r.castSucc =
      H.toPhysical.embedDensity L hL r.val r.isLt (H.projectionDensity X r.val L hL) := by
  let Y : Phys .periodic L := X L hL
  obtain ⟨_ | n, hn⟩ := r
  · refine (centeredBridgeComponent_zero (L := L) (by omega) Y).trans ?_
    change normalizedTrace Y • (1 : Phys .periodic L) =
      H.toPhysical.embedDensity L hL 0 hn (normalizedTrace Y • 1)
    simp only [PhysicalChainFamily.embedDensity, Op.embed_smul, Op.embed_one, map_smul]
    exact congrArg (normalizedTrace Y • ·) ((H.toPhysical_compress L hL 1).trans
      Blockade.compress_one).symm
  symm
  refine (H.embedDensity_bridgeDensity L hL n hn (differenceData n Y)).trans ?_
  rw [differenceData, dite_eq_left hn]
  exact centeredDifferences_val hn Y

/-- Pointwise convergence of local tests gives the density convergence
required by quasilocality. The exponential bound still applies to every
layer, including the unrestricted terminal projection. -/
theorem ql_of_projectionTests
    (A X : H.toPhysical.OperatorFamily) (B : ℕ)
    (averaged : ∀ L hL, B ≤ L → H.toPhysical.centeredPerSite A L hL =
      H.toPhysical.translationAverage L hL (X L hL))
    (tests : H.ProjectionTests X)
    {K ρ : ℝ} (hK : 0 < K) (hρ : 0 < ρ) (decay : ρ < 1)
    (bound : ∀ L hL, B ≤ L → ∀ r,
      Physical.hsSquared (H.projectionLayers X L hL r) ≤ K * ρ ^ r.val) :
    H.toPhysical.QL A :=
  H.ql_of_projectionLayers A X B (H.projectionDensity X) averaged
    (H.projectionDensity_converges X tests)
    (fun L hL _ => H.projectionLayers_eq_embedDensity X L hL) hK hρ decay bound

end
end Lean4QIntegrability.BlockadeFamily
