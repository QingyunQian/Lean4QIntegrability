module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.Hyc1
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.Hyc2
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.PerkSchultz
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.TlQ
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainHecke
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainContraction
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Periodic hierarchies for the signed exchange, contractions and Perk–Schultz chain -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinOneNearestNeighbor

private theorem Train.quadratic_applicable (p : Parameters) :
    Lean4QIntegrability.LocalConservedQuantityHierarchy.Applicable (periodic.family p) :=
  ⟨show 2 ≤ 3 by decide,
    fun k => ⟨max k 2, show 2 ≤ max k 2 from le_max_right _ _, le_max_left _ _⟩,
    fun N _ => hamiltonian_isHermitian .periodic p N,
    2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩

private theorem unit_scale (a b c d e h : ℝ) :
    scaledAxial ⟨axialExchange a b c d e, diagonalField 0 h⟩ 1 a b c d e h := by
  refine ⟨by simp, by simp [diagonalField], ?_⟩
  intro i hi
  fin_cases i <;> first | rfl | contradiction

public theorem periodicHYC1 :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.hyc1 where
  nonempty := ⟨_, 1, 1, 1, 1, 0, one_ne_zero, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    unit_scale _ _ _ _ _ _⟩
  applicable p _ := Train.quadratic_applicable p
  satisfies := Train.hyc1_family

public theorem periodicHYC2 :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.hyc2 where
  nonempty := ⟨_, 1, 1, one_ne_zero, Or.inl rfl, unit_scale _ _ _ _ _ _⟩
  applicable p _ := Train.quadratic_applicable p
  satisfies := Train.hyc2_family

public theorem periodicTLQ :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.tlQ where
  nonempty := ⟨⟨_, _⟩, 1, 1, one_ne_zero, one_pos, rfl, rfl⟩
  applicable p _ := Train.quadratic_applicable p
  satisfies := Train.tlq_family

public theorem periodicPerkSchultz :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.perkSchultz where
  nonempty := ⟨⟨_, _⟩, 1, 1, by norm_num, rfl, rfl⟩
  applicable p _ := Train.quadratic_applicable p
  satisfies := Train.perk_family

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
