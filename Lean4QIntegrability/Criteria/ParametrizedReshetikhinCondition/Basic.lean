module

public import Lean4QIntegrability.Criteria.ReshetikhinCondition.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

namespace Lean4QIntegrability.ParametrizedReshetikhinCondition

open ReshetikhinCondition (leftBond rightBond IsBondDensity)
open scoped ContDiff Matrix.Norms.Elementwise

/-- The ordered three-site identity for the bond density, its real parameter derivative
and a single two-site difference witness. -/
def LocalIdentity {d : ℕ} (h dh K : Op (Fin d) (Fin 2)) : Prop :=
  ⁅leftBond h + rightBond h, ⁅leftBond h, rightBond h⁆⁆ +
    Complex.I • (⁅leftBond h, leftBond dh⁆ + ⁅leftBond h, rightBond dh⁆ +
      ⁅rightBond h, leftBond dh⁆) = rightBond K - leftBond K

/-- One curve is smooth and Hermitian on an open neighborhood of zero. Its value at
zero represents the family and each parameter on the interval has its own witness. -/
def Satisfies (H : ChainFamily .periodic) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ h : ℝ → Op (Fin H.dim) (Fin 2),
    ContDiffOn ℝ ∞ h (Set.Ioo (-ε) ε) ∧
    (∀ t ∈ Set.Ioo (-ε) ε, (h t).IsHermitian) ∧
    IsBondDensity H (h 0) ∧
    ∀ t ∈ Set.Ioo (-ε) ε, ∃ K, LocalIdentity (h t) (deriv h t) K

def criterion : Criterion (ChainFamily .periodic) where
  applicable := ReshetikhinCondition.Applicable
  property := Satisfies

end Lean4QIntegrability.ParametrizedReshetikhinCondition
