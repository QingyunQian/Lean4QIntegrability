module

public import Lean4QIntegrability.Tasks.Relations.NoHigherLocalChargesExcludesThreeLocalConservedQuantity

/-! On periodic chains, `NoHigherLocalCharges` excludes a self-adjoint local conserved quantity of
exact range three beyond a uniform size threshold, since the generating bond density bounds the
eventual interaction range by two. -/

namespace Lean4QIntegrability.Results.Relations.NoHigherLocalChargesExcludesThreeLocalConservedQuantity

/-- On periodic chains, `NoHigherLocalCharges` and `ThreeLocalConservedQuantity` cannot both
hold in their common scope. -/
public theorem periodic :
    Tasks.Relations.NoHigherLocalChargesExcludesThreeLocalConservedQuantity.periodic := by
  rintro H - - ⟨-, unbounded, -, h, -, ⟨-, gen⟩, -, -⟩ ⟨r, ⟨-, least⟩, absent⟩ ⟨B₂, -, hasCharge⟩
  have boundTwo : NoHigherLocalCharges.EventualRange H 2 :=
    ⟨2, fun N hN h₂ => gen N hN h₂ ▸ Chain.translationSum_mem_rangeLE h₂ le_rfl h⟩
  have hr : r ≤ 2 := least boundTwo
  obtain ⟨B₁, collapse⟩ := absent 3 (Nat.lt_succ_of_le hr)
  obtain ⟨N, hN, large⟩ := unbounded (max B₁ B₂)
  obtain ⟨Q, -, charge, notTwo⟩ := hasCharge N hN ((le_max_right B₁ B₂).trans large)
  exact notTwo (Chain.rangeLE_mono hr (collapse N hN ((le_max_left B₁ B₂).trans large) Q charge))

end Lean4QIntegrability.Results.Relations.NoHigherLocalChargesExcludesThreeLocalConservedQuantity
