module

public import Lean4QIntegrability.Core.Catalog.Basic

@[expose] public section

namespace Lean4QIntegrability

/-- On a nonempty region the criterion applies at no parameter. Its condition is then
neither claimed nor refuted there. -/
structure NotApplicableClaim {S : Type} (M : Model S) (C : Criterion S)
    (P : M.Param → Prop) : Prop where
  nonempty : ∃ θ, P θ
  outside : ∀ θ, P θ → ¬ C.applicable (M.family θ)

variable {S : Type} {M : Model S} {C : Criterion S} {P R : M.Param → Prop}

theorem NotApplicableClaim.restrict (result : NotApplicableClaim M C P)
    (inhabitedRegion : ∃ θ, R θ) (subset : ∀ θ, R θ → P θ) : NotApplicableClaim M C R :=
  ⟨inhabitedRegion, fun θ h => result.outside θ (subset θ h)⟩

/-- The three expectations exclude one another: outside the scope nothing holds. -/
theorem NotApplicableClaim.not_holds (result : NotApplicableClaim M C P) : ¬ Claim M C P :=
  fun claim =>
    let ⟨θ, h⟩ := result.nonempty
    result.outside θ h (claim.applicable θ h)

/-- Outside the scope nothing fails either. -/
theorem NotApplicableClaim.not_fails (result : NotApplicableClaim M C P) :
    ¬ FailsClaim M C P :=
  fun claim =>
    let ⟨θ, h⟩ := result.nonempty
    result.outside θ h (claim.applicable θ h)

end Lean4QIntegrability
