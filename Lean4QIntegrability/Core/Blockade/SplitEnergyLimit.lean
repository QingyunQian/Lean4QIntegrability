module

public import Lean4QIntegrability.Core.Blockade.SectionGenerator
public import Lean4QIntegrability.Core.Blockade.SplitQuasilocal
public import Lean4QIntegrability.Core.Matrix.PolarLimit

/-! # Quasilocality of the transported logarithm on even blockade rings -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Blockade MatrixPath Filter

namespace Blockade

/-- A single polar direction at a fixed displacement has a limit
on every section that is approximable by common local data. -/
theorem approxAction_signedPolarTerm (d : ℤ) (t : ℝ) :
    ApproxAction evenLengths bridgeSections (fun L =>
      polarTerm (hsAd (splitProduct (evenFlips L) (oddFlips L) t))
        (signedHsSplitTerm d t L)) := by
  refine sectionBands_bridge.polarTerm
    (A := fun L => hsAd (splitProduct (evenFlips L) (oddFlips L) t))
    (X := signedHsSplitTerm d t) (b := 2) (K := Real.exp (48 * |t|))
    localProjections_bridge innerLimits_bridgeSections
    (preservesSections_splitProduct t) (preservesSections_splitProduct_adjoint t)
    (preservesSections_splitProduct_inv t) (preservesSections_splitProduct_inv_adjoint t)
    ?_ (preservesSections_signedHsSplitTerm_left d t)
    (preservesSections_signedHsSplitTerm_right_adjoint d t)
    (eventually_signedHsSplitTerm_norm d t)
  exact eventually_evenLengths.mono fun _ h => split_bandSimilarity h le_rfl

/-- Every fixed-radius compression of the transport generator
preserves common-section approximation, at every time. -/
theorem splitGeneratorPreserves (B : ℝ) : SplitGeneratorPreserves B := by
  intro N t _ x hx
  exact approximable_bandTruncation_generator t N
    (fun d _ hy => approxAction_signedPolarTerm d t _ hy) hx

end Blockade

/-- On an arbitrary subfamily of even rings, the transported logarithm
of the two flip layers is quasilocal at every fixed nonnegative step.
The conclusion includes the convergence of the local densities. -/
theorem BlockadeFamily.ql_transportedLog (H : BlockadeFamily .periodic)
    (even : ∀ L ∈ H.sizes, Even L) {t : ℝ} (ht : 0 ≤ t) {A : H.toPhysical.OperatorFamily}
    (eqA : ∀ L hL, A L hL = transportedLog (evenFlips L) (oddFlips L) t ht) :
    H.toPhysical.QL A :=
  H.ql_transportedLog_of_preserves even ht eqA (splitGeneratorPreserves t)

end
end Lean4QIntegrability
