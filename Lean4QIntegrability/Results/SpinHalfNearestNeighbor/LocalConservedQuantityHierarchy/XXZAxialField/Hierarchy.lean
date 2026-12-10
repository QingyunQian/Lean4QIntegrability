module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.LogRange
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.ConservedFamily
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Hierarchy
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas

/-! The complete registered hierarchy predicate on the nondegenerate standard-axis
XXZ subdomain. Each sufficiently long ring has one family of observables at all
active ranges, including arbitrary uniform longitudinal field. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy

/-- All active ranges r ≥ 3 occur simultaneously once the ring has at least 2r sites. -/
public theorem standardAxis_satisfies (p : Parameters) (J K : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, K]) (hx : p.b 0 = 0) (hy : p.b 1 = 0)
    (planar : J ≠ 0) (pos : K / J ≠ 1) (neg : K / J ≠ -1) :
    Satisfies (periodic.family p) := by
  classical
  obtain ⟨q, _, reg, charge⟩ := exists_conserved_family p J K shape hx hy planar pos neg
  have two : EventualRangeBound (periodic.family p) 2 :=
    ⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  have finite : ∃ t, EventualRangeBound (periodic.family p) t := ⟨2, two⟩
  have least := Nat.find_min' finite two
  refine ⟨Nat.find finite, ⟨Nat.find_spec finite, fun _ hs => Nat.find_min finite hs⟩,
    fun a => a + 2, fun a => 2 * (a + 2), (show Nat.find finite < 3 by omega),
    fun a _ => ⟨Nat.add_lt_add_right (Nat.lt_succ_self a) 2, le_rfl⟩, fun N hN => ?_⟩
  have size : 2 ≤ N := hN
  obtain ⟨conserved, commuting, outside⟩ := charge N size
  refine ⟨fun a => conservedCharge q N (a.val + 1), fun a => ?_, fun a c => commuting _ _⟩
  have room : 2 * (a.val + 2) ≤ N := a.2.2
  have localLog := logCoeff_mem_range (N := N) (k := a.val + 1) q (sub_ne_zero.mpr reg) (by omega)
  have scaled := Submodule.smul_mem _ (chargePhase q N (a.val + 1)) localLog
  exact ⟨(conserved _).1, ⟨Submodule.add_mem _ scaled (XXX.adjoint_local scaled), (conserved _).2.symm⟩,
    outside (a.val + 1) (by omega) (by omega)⟩

/-- The standard-axis nondegenerate parameter family is nonempty and has the
full commuting local-charge hierarchy, including the planar value K = 0. -/
public theorem standardAxis_claim : Claim periodic
    Lean4QIntegrability.LocalConservedQuantityHierarchy.periodic (fun p =>
      ∃ J K : ℝ, p.J = Matrix.diagonal ![J, J, K] ∧ p.b 0 = 0 ∧ p.b 1 = 0 ∧
        J ≠ 0 ∧ K / J ≠ 1 ∧ K / J ≠ -1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨⟨Matrix.diagonal ![1, 1, 2], 0⟩, 1, 2, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num⟩
  · intro p _
    exact ⟨le_rfl, fun m => ⟨max 2 m, (show 2 ≤ max 2 m from le_max_left _ _), le_max_right _ _⟩,
      fun N _ => hamiltonian_isHermitian .periodic p N,
      2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  · rintro p ⟨J, K, shape, hx, hy, planar, pos, neg⟩
    exact standardAxis_satisfies p J K shape hx hy planar pos neg

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
