module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.MagnonFront
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas

/-! Assemble the mutually commuting finite-ring logarithmic charges into the
periodic XXX hierarchy, with one common choice of phase and a uniform size threshold. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy

public theorem adjoint_local {b : Boundary} {N k : ℕ} {A : Op Spin (Fin N)}
    (bounded : A ∈ Chain.rangeLE Spin b N k) : A.conjTranspose ∈ Chain.rangeLE Spin b N k := by
  induction bounded using Submodule.span_induction with
  | mem M mem =>
    rcases mem with rfl | ⟨m, hm, hk, j, hj, B, rfl⟩
    · simpa only [Matrix.conjTranspose_one] using (Chain.one_mem_rangeLE (B := Spin) (b := b) (N := N) (k := k))
    · rw [Op.embed_conjTranspose]
      exact Chain.embed_shift_mem_rangeLE hm hk hj _
  | zero => simp
  | add _ _ _ _ ih ih' =>
    rw [Matrix.conjTranspose_add]
    exact Submodule.add_mem _ ih ih'
  | smul a _ _ ih =>
    rw [Matrix.conjTranspose_smul]
    exact Submodule.smul_mem _ _ ih

/-- An upper bound for the logarithmic coefficients completes the hierarchy:
each active order has a self-adjoint charge of exact range on every allowed ring. -/
public theorem periodicXXX_of_log_local
    (upper : ∀ {N k : ℕ}, 0 < k → 2 * (k + 1) ≤ N →
      logCoeff N k ∈ Chain.rangeLE Spin .periodic N (k + 1)) :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xxx where
  nonempty := NoHigherLocalCharges.periodicXXX.nonempty
  applicable p hp := NoHigherLocalCharges.periodicXXX.applicable p hp
  satisfies p hp := by
    classical
    have two : EventualRangeBound (periodic.family p) 2 :=
      ⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
    have finite : ∃ t, EventualRangeBound (periodic.family p) t := ⟨2, two⟩
    have least := Nat.find_min' finite two
    refine ⟨Nat.find finite, ⟨Nat.find_spec finite, fun _ hs => Nat.find_min finite hs⟩,
      fun a => a + 2, fun a => 2 * (a + 2), (show Nat.find finite < 3 by omega),
      fun a _ => ⟨Nat.add_lt_add_right (Nat.lt_succ_self a) 2, le_rfl⟩, fun N hN => ?_⟩
    have size : 2 ≤ N := hN
    let phase : ℂ := 1 + Complex.I
    refine ⟨fun a => hermitianLogCoeff N (a.val + 1) phase, fun a => ?_, fun a c => ?_⟩
    · have threshold : 2 * (a.val + 2) ≤ N := a.2.2
      have bounded := upper (N := N) (k := a.val + 1) (by omega) threshold
      have scaled := Submodule.smul_mem _ phase bounded
      refine ⟨hermitianLogCoeff_isHermitian _ _ _, ⟨?_, ?_⟩, ?_⟩
      · exact Submodule.add_mem _ scaled (adjoint_local scaled)
      · exact (hermitianLogCoeff_commute_hamiltonian size p hp _ phase).symm
      · exact hermitianLogCoeff_not_mem_range (k := a.val + 1) (by omega) (by omega)
    · exact hermitianLogCoeff_commute (by omega) _ _ _ _

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
