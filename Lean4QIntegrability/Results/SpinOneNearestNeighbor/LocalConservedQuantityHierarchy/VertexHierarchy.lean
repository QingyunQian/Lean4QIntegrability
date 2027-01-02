module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.Hyc3
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.Hyc4
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.Hyc5
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.Hyc6
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.Xxc
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.Zf
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainStationary
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainHyperbolic
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Periodic hierarchies for the HYC3–6, the XXC model and the Zamolodchikov–Fateev model -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinOneNearestNeighbor

private theorem Train.vertex_applicable (p : Parameters) :
    Lean4QIntegrability.LocalConservedQuantityHierarchy.Applicable (periodic.family p) :=
  ⟨show 2 ≤ 3 by decide,
    fun k => ⟨max k 2, show 2 ≤ max k 2 from le_max_right _ _, le_max_left _ _⟩,
    fun N _ => hamiltonian_isHermitian .periodic p N,
    2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩

private theorem vertex_unit_scale (a b c d e h : ℝ) :
    scaledAxial ⟨axialExchange a b c d e, diagonalField 0 h⟩ 1 a b c d e h := by
  refine ⟨by simp, by simp [diagonalField], ?_⟩
  intro i hi
  fin_cases i <;> first | rfl | contradiction

public theorem periodicHYC3 :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.hyc3 where
  nonempty := ⟨_, 1, 1, one_ne_zero, Or.inl rfl, vertex_unit_scale _ _ _ _ _ _⟩
  applicable p _ := Train.vertex_applicable p
  satisfies := Train.hyc3_family

public theorem periodicHYC4 :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.hyc4 where
  nonempty := ⟨_, 1, 1, one_ne_zero, Or.inl rfl, vertex_unit_scale _ _ _ _ _ _⟩
  applicable p _ := Train.vertex_applicable p
  satisfies := Train.hyc4_family

public theorem periodicHYC5 :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.hyc5 where
  nonempty := ⟨_, 1, 1, one_ne_zero, Or.inl rfl, vertex_unit_scale _ _ _ _ _ _⟩
  applicable p _ := Train.vertex_applicable p
  satisfies := Train.hyc5_family

public theorem periodicHYC6 :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.hyc6 where
  nonempty := ⟨_, 1, 1, 0, one_ne_zero, Or.inl rfl, by norm_num, by norm_num,
    vertex_unit_scale _ _ _ _ _ _⟩
  applicable p _ := Train.vertex_applicable p
  satisfies := Train.hyc6_family

public theorem periodicZF :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.zf where
  nonempty := ⟨_, 1, 0, one_ne_zero, vertex_unit_scale _ _ _ _ _ _⟩
  applicable p _ := Train.vertex_applicable p
  satisfies := Train.zf_family

public theorem periodicXXC : Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xxc where
  nonempty := ⟨⟨Matrix.diagonal ![-1 / 2, -1 / 2, 0, 0, 0, 0, -1 / 2, -1 / 2], 0⟩, 1, 0, one_ne_zero,
    by norm_num, by funext i; fin_cases i <;> norm_num [diagonalField]⟩
  applicable p _ := Train.vertex_applicable p
  satisfies := Train.xxc_family

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
