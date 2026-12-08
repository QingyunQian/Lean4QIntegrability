module

public import Lean4QIntegrability.Tasks.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges

namespace Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges

/-- On either boundary, a chain family with a hierarchy of commuting local conserved
quantities has a local conserved quantity beyond its interaction range. The first witness
of the hierarchy has range exactly `range 1`, which exceeds the interaction range, so at a
large enough allowed length it contradicts `NoHigherLocalCharges`. -/
private theorem excludes (b : Boundary) :
    Criterion.Excludes (LocalConservedQuantityHierarchy.criterion b)
      (NoHigherLocalCharges.criterion b) (fun _ => True) := by
  rintro H - ⟨-, unbounded, -, -⟩ - ⟨r, ⟨bound, -⟩, range, threshold, first, -, hierarchy⟩
    ⟨s, least, absent⟩
  -- Step 1: the interaction range `s` of `NoHigherLocalCharges` is at most that of the hierarchy.
  have below : s ≤ r := least.2 bound
  -- Step 3: the threshold of `NoHigherLocalCharges` at the range of the first witness.
  obtain ⟨B, collapse⟩ := absent (range 1) (below.trans_lt first)
  -- Step 4: an allowed length beyond both thresholds.
  obtain ⟨N, hN, large⟩ := unbounded (max (threshold 1) B)
  -- Step 2: the first witness of the hierarchy at that length.
  obtain ⟨Q, witness, -⟩ := hierarchy N hN
  obtain ⟨-, charge, exact⟩ := witness ⟨1, le_rfl, (le_max_left _ _).trans large⟩
  -- Step 5: the witness would have range at most `s`, which is below `range 1`.
  exact exact (Chain.rangeLE_mono (Nat.le_sub_one_of_lt (below.trans_lt first))
    (collapse N hN ((le_max_right _ _).trans large) _ charge))

/-- On a ring, the hierarchy of commuting local conserved quantities excludes the absence
of local conserved quantities beyond the interaction range. -/
public theorem periodic :
    Tasks.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic :=
  excludes .periodic

/-- With free ends, the hierarchy of commuting local conserved quantities excludes the
absence of local conserved quantities beyond the interaction range. -/
public theorem openFree :
    Tasks.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree :=
  excludes .openFree

end Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges
