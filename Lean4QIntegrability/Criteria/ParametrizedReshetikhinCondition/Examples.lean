module

public import Lean4QIntegrability.Criteria.ParametrizedReshetikhinCondition.Basic

@[expose] public section

namespace Lean4QIntegrability.ParametrizedReshetikhinCondition

open ReshetikhinCondition (leftBond rightBond IsBondDensity)
open scoped Matrix.Norms.Elementwise

/-- A constant curve through a density satisfying the standard identity works at every
parameter with the same two-site witness. -/
theorem of_standardIdentity {H : ChainFamily .periodic} {a K : Op (Fin H.dim) (Fin 2)}
    (gen : IsBondDensity H a) (identity : ReshetikhinCondition.LocalIdentity a K) :
    criterion.property H := by
  refine ⟨1, zero_lt_one, fun _ => a, contDiffOn_const, fun _ _ => gen.1, gen, ?_⟩
  intro t _
  refine ⟨K, ?_⟩
  change LocalIdentity a (deriv (fun _ : ℝ => a) t) K
  have zeroDeriv : deriv (fun _ : ℝ => a) t = 0 := deriv_const t a
  apply (congrArg (fun v => LocalIdentity a v K) zeroDeriv).mpr
  simpa [LocalIdentity, ReshetikhinCondition.LocalIdentity, leftBond, rightBond, Ring.lie_def]
    using identity

/-- Commuting adjacent bonds give the constant witness with zero difference term. -/
theorem of_commuting {H : ChainFamily .periodic} {a : Op (Fin H.dim) (Fin 2)}
    (gen : IsBondDensity H a) (comm : Commute (leftBond a) (rightBond a)) :
    criterion.property H := by
  apply of_standardIdentity (K := 0) gen
  rw [ReshetikhinCondition.LocalIdentity, comm.lie_eq]
  simp [Ring.lie_def, leftBond, rightBond]

end Lean4QIntegrability.ParametrizedReshetikhinCondition
