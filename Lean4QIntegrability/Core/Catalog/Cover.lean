module

public import Lean4QIntegrability.Core.Catalog.Scope
public import Lean4QIntegrability.Core.Catalog.Semantics

@[expose] public section

namespace Lean4QIntegrability.Criterion

variable {S : Type} {D E : S → Prop} {criteria : List (Criterion S)}
  {A B C : Criterion S} {M : Model S} {P : M.Param → Prop}

/-- Restricting a cover requires a new witness of nonemptiness. -/
theorem Covers.restrict (cover : Covers criteria D) (nonempty : ∃ H, E H)
    (sub : Set.ofPred E ⊆ Set.ofPred D) : Covers criteria E :=
  ⟨nonempty, fun H he => cover.covered H (sub he)⟩

/-- Each branch must either be the target or be ruled out on the entire parameter
region. The target can occur anywhere in the list. -/
theorem Covers.claim (cover : Covers criteria D) (nonempty : ∃ θ, P θ)
    (sub : Set.ofPred (M.range P) ⊆ Set.ofPred D)
    (branches : ∀ C ∈ criteria, C = A ∨ ∀ θ, P θ → M.family θ ∉ C.holdsSet) :
    Claim M A P := by
  refine Claim.iff_range_subset.mpr ⟨nonempty, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  obtain ⟨C, hc, pos⟩ := cover.covered _ (sub ⟨θ, hθ, rfl⟩)
  rcases branches C hc with rfl | ruledOut
  · exact pos
  · exact (ruledOut θ hθ pos).elim

/-- Exactly one branch holds pointwise. The other branch may be inapplicable. -/
theorem Covers.exactlyOne (cover : Covers [A, B] D) (ex : ExcludesOn D A B)
    (H : S) (hd : D H) :
    (H ∈ A.holdsSet ∧ H ∉ B.holdsSet) ∨ (H ∈ B.holdsSet ∧ H ∉ A.holdsSet) := by
  obtain ⟨C, hc, app, prop⟩ := cover.covered H hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .inl ⟨⟨app, prop⟩, fun b => ex H hd app b.1 prop b.2⟩
  · exact .inr ⟨⟨app, prop⟩, fun a => ex.symm H hd app a.1 prop a.2⟩

/-- On a nonempty domain one criterion holds and the other fails at each system. -/
def ComplementaryOn (D : S → Prop) (A B : Criterion S) : Prop :=
  (∃ H, D H) ∧ ∀ H, D H →
    (H ∈ A.holdsSet ∧ H ∈ B.failsSet) ∨ (H ∈ B.holdsSet ∧ H ∈ A.failsSet)

theorem ComplementaryOn.of_cover (cover : Covers [A, B] D) (ex : ExcludesOn D A B)
    (scopeA : ∀ H, D H → A.applicable H) (scopeB : ∀ H, D H → B.applicable H) :
    ComplementaryOn D A B := by
  refine ⟨cover.nonempty, fun H hd => ?_⟩
  rcases cover.exactlyOne ex H hd with ⟨a, nb⟩ | ⟨b, na⟩
  · exact .inl ⟨a, scopeB H hd, nb⟩
  · exact .inr ⟨b, scopeA H hd, na⟩

-- Binary elimination on a subdomain, with a failure as the negative premise.
example (cover : Covers [A, B] D) (sub : Set.ofPred (M.range P) ⊆ Set.ofPred D)
    (failed : FailsClaim M B P) : Claim M A P := by
  apply cover.claim failed.nonempty sub
  intro X hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact .inl rfl
  · exact .inr fun θ hθ pos => failed.satisfies θ hθ pos.2

-- The middle branch remains after eliminating one failure and one inapplicable criterion.
example (cover : Covers [B, A, C] D) (sub : Set.ofPred (M.range P) ⊆ Set.ofPred D)
    (failed : FailsClaim M B P) (outside : NotApplicableClaim M C P) : Claim M A P := by
  apply cover.claim failed.nonempty sub
  intro X hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact .inr fun θ hθ pos => failed.satisfies θ hθ pos.2
  · exact .inl rfl
  · exact .inr fun θ hθ pos => outside.outside θ hθ pos.1

end Lean4QIntegrability.Criterion
