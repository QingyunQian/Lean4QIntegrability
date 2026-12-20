module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.EndpointCharges
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.EndpointRange
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.Hierarchy
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.PhysicalTransfer
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas

/-! The two regular spectral charts cover all full-rank uniaxial exchanges
with distinct axial and planar couplings. A single uniform change of spin
basis transports their complete local hierarchies to the physical axis. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy

namespace XXZAxialField

private theorem endpoint_satisfies (J b : ℝ) :
    Satisfies (periodic.family (axisParameters J (-J) b)) := by
  classical
  let p := axisParameters J (-J) b
  have two : EventualRangeBound (periodic.family p) 2 :=
    ⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  have finite : ∃ t, EventualRangeBound (periodic.family p) t := ⟨2, two⟩
  have least := Nat.find_min' finite two
  refine ⟨Nat.find finite, ⟨Nat.find_spec finite, fun _ hs => Nat.find_min finite hs⟩,
    fun a => a + 2, fun a => 2 * (a + 2), (show Nat.find finite < 3 by omega),
    fun a _ => ⟨Nat.lt_succ_self _, le_rfl⟩, fun N hN => ?_⟩
  obtain ⟨conserved, commuting, outside⟩ :=
    NegativeEndpoint.conserved_family (N := N) hN p J rfl rfl rfl
  refine ⟨fun a => NegativeEndpoint.conservedCharge N (a.val + 1), fun a => ?_, fun a c => commuting _ _⟩
  have room : 2 * (a.val + 2) ≤ N := a.2.2
  have localLog := NegativeEndpoint.logCoeff_mem_range (N := N) (k := a.val + 1) (by omega)
  have scaled := Submodule.smul_mem _ (NegativeEndpoint.chargePhase N (a.val + 1)) localLog
  exact ⟨(conserved _).1, ⟨Submodule.add_mem _ scaled (XXX.adjoint_local scaled), (conserved _).2.symm⟩,
    outside (a.val + 1) (by omega) (by omega)⟩

private theorem in_frame {p : Parameters} (f : PhysicalFrame p) :
    Satisfies (periodic.family p) := by
  let axis := axisParameters f.planar f.axial f.fieldStrength
  have inAxis : Satisfies (periodic.family axis) := by
    by_cases endpoint : f.axial = -f.planar
    · simpa only [axis, endpoint] using endpoint_satisfies f.planar f.fieldStrength
    · exact standardAxis_satisfies axis f.planar f.axial rfl rfl rfl f.planar_ne_zero
        (fun eq => f.distinct (by simpa using ((div_eq_iff f.planar_ne_zero).mp eq).symm))
        (fun eq => endpoint (by simpa using (div_eq_iff f.planar_ne_zero).mp eq))
  have ranges (s : ℕ) : EventualRangeBound (periodic.family p) s ↔
      EventualRangeBound (periodic.family axis) s := by
    have mem (N : ℕ) : hamiltonian .periodic p N ∈ Chain.rangeLE (Fin 2) .periodic N s ↔
        hamiltonian .periodic axis N ∈ Chain.rangeLE (Fin 2) .periodic N s := by
      rw [← f.transport_hamiltonian .periodic N]
      exact f.transport_mem_range_iff _
    constructor <;> rintro ⟨B,h⟩
    · exact ⟨B, fun N hN hB => (mem N).mp (h N hN hB)⟩
    · exact ⟨B, fun N hN hB => (mem N).mpr (h N hN hB)⟩
  obtain ⟨r, hr, size, threshold, first, grow, charges⟩ := inAxis
  refine ⟨r, ⟨(ranges r).mpr hr.1, fun s hs h => hr.2 s hs ((ranges s).mp h)⟩,
    size, threshold, first, grow, fun N hN => ?_⟩
  obtain ⟨Q, hQ, commute⟩ := charges N hN
  refine ⟨fun a => f.transport (Q a), fun a => ?_, fun a c =>
    NoHigherLocalCharges.IsingMixed.commute_conj f.involution (commute a c)⟩
  obtain ⟨herm, charge, exactRange⟩ := hQ a
  refine ⟨?_, ?_, fun h => exactRange ((f.transport_mem_range_iff _).mp h)⟩
  · change (f.transport (Q a)).conjTranspose = f.transport (Q a)
    exact (f.transport_adjoint (Q a)).trans (congrArg (fun A : Op XXX.Spin (Fin N) => f.transport A) herm.eq)
  · change Chain.IsLocalCharge .periodic (size a.val) (hamiltonian .periodic p N) (f.transport (Q a))
    rw [← f.transport_hamiltonian .periodic N]
    exact NoHigherLocalCharges.IsingMixed.isLocalCharge_conj f.involution charge

end XXZAxialField

/-- All registered periodic XXZ parameters with an axial field admit a common
hierarchy of Hermitian conserved charges of strictly increasing exact ranges. -/
public theorem periodicXXZAxialField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xxzAxialField where
  nonempty := NoHigherLocalCharges.periodicXXZAxialField.nonempty
  applicable := NoHigherLocalCharges.periodicXXZAxialField.applicable
  satisfies p hp := XXZAxialField.in_frame (Classical.choice (XXZAxialField.exists_physicalFrame p hp))

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
