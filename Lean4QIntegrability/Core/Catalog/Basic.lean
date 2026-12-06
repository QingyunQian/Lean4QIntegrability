module

@[expose] public section

namespace Lean4QIntegrability

/-- A model returns an entire size-indexed system for each parameter. -/
structure Model (System : Type) where
  Param : Type
  family : Param → System

/-- A criterion names the class of systems it speaks about and the condition to
verify on one of them. Whether satisfying it is called integrable or
non-integrable is a label kept in the catalog for readers; nothing here
corresponds to it. -/
structure Criterion (System : Type) where
  applicable : System → Prop
  property : System → Prop

/-- A proof submission includes all three obligations, including non-vacuity. -/
structure Claim {S : Type} (M : Model S) (C : Criterion S) (P : M.Param → Prop) : Prop where
  nonempty : ∃ θ, P θ
  applicable : ∀ θ, P θ → C.applicable (M.family θ)
  satisfies : ∀ θ, P θ → C.property (M.family θ)

/-- On a nonempty region the criterion applies everywhere and its property fails everywhere. -/
abbrev FailsClaim {S : Type} (M : Model S) (C : Criterion S) (P : M.Param → Prop) : Prop :=
  Claim M { C with property := fun H => ¬ C.property H } P

theorem Claim.restrict {S} {M : Model S} {C : Criterion S} {P R}
    (result : Claim M C P) (inhabitedRegion : ∃ θ, R θ)
    (subset : ∀ θ, R θ → P θ) : Claim M C R :=
  ⟨inhabitedRegion, fun θ h => result.applicable θ (subset θ h),
    fun θ h => result.satisfies θ (subset θ h)⟩

end Lean4QIntegrability
