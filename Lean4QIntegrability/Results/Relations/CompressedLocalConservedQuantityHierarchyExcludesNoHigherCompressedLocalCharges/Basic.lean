module

public import Lean4QIntegrability.Tasks.Relations.CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges

namespace Lean4QIntegrability.Results.Relations.CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges

/-- On a periodic physical chain, a commuting compressed local conserved-quantity hierarchy
supplies a conserved quantity of exact compressed range `range 1 > r`, contradicting the
collapse of all commuting compressed operators of range `range 1` into range `r`. -/
public theorem periodic :
    Tasks.Relations.CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges.periodic := by
  rintro H - ⟨-, unbounded, -, -, -⟩ -
    ⟨r, hr, range, threshold, first, -, hierarchy⟩ ⟨s, hs, absent⟩
  have hsr : s = r := hs.unique hr
  subst hsr
  obtain ⟨B, collapse⟩ := absent (range 1) first
  obtain ⟨L, hL, large⟩ := unbounded (max (threshold 1) B)
  obtain ⟨Q, witness, -⟩ := hierarchy L hL
  obtain ⟨-, exact, comm⟩ := witness ⟨1, le_rfl, (le_max_left _ _).trans large⟩
  have hmem : Q ⟨1, le_rfl, (le_max_left _ _).trans large⟩ ∈ H.localSpace L hL s :=
    collapse L hL ((le_max_right _ _).trans large) _ exact.2.1 comm
  exact exact.2.2 (H.localSpace_mono L hL (Nat.le_sub_one_of_lt first) hmem)

end Lean4QIntegrability.Results.Relations.CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges
