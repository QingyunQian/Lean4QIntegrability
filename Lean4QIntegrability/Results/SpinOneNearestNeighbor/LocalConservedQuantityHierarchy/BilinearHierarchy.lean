module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.PureBiquadratic
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.Tb
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainApplication
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas

/-! # Periodic hierarchies for the Takhtajan–Babujian and pure biquadratic points -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinOneNearestNeighbor

private theorem Train.applicable (p : Parameters) :
    Lean4QIntegrability.LocalConservedQuantityHierarchy.Applicable (periodic.family p) :=
  ⟨show 2 ≤ 3 by decide,
    fun k => ⟨max k 2, show 2 ≤ max k 2 from le_max_right _ _, le_max_left _ _⟩,
    fun N _ => hamiltonian_isHermitian .periodic p N,
    2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩

public theorem periodicTB :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.tb where
  nonempty := ⟨⟨blbqExchange (-3) 1, 0⟩, 1, one_ne_zero, by simp, rfl⟩
  applicable p _ := Train.applicable p
  satisfies := Train.tb_family

public theorem periodicPureBiquadratic :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.pureBiquadratic where
  nonempty := ⟨⟨blbqExchange (-1) 1, 0⟩, 1, one_ne_zero, by simp, rfl⟩
  applicable p _ := Train.applicable p
  satisfies := Train.pure_family

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
