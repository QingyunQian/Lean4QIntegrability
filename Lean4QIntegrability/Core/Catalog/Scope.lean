module

public import Lean4QIntegrability.Core.Catalog.Relation

@[expose] public section

namespace Lean4QIntegrability.Criterion

variable {S : Type}

/-- The relation may be used where both its domain and its extra hypotheses hold. -/
def withHyp (D hyp : S → Prop) : S → Prop := fun H => D H ∧ hyp H

/-- Local implication includes applicability of the consequent. -/
abbrev ImpliesOn (D : S → Prop) (A B : Criterion S) : Prop := A.Implies B D

/-- Local exclusion rules out simultaneous satisfaction where both criteria apply. -/
abbrev ExcludesOn (D : S → Prop) (A B : Criterion S) : Prop := A.Excludes B D

/-- Inside `D`, applicability of `A` alone guarantees applicability of `B`. -/
def ScopeLEOn (D : S → Prop) (A B : Criterion S) : Prop :=
  ∀ H, D H → A.applicable H → B.applicable H

/-- Both directions concern applicability, independently of the properties. -/
def SameScopeOn (D : S → Prop) (A B : Criterion S) : Prop :=
  ScopeLEOn D A B ∧ ScopeLEOn D B A

end Lean4QIntegrability.Criterion
