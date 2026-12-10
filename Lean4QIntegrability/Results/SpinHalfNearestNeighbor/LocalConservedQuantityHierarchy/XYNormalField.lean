module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYNormalField.Charges
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYNormalField.Frame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYNormalField
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
open IsingTransverse

private theorem hierarchy_in_frame (p : Parameters) (S T P R U : Matrix (Fin 2) (Fin 2) ℂ)
    (Jy Jz g : ℝ) (inv : S * T = 1) (hP : P.IsHermitian) (hR : R.IsHermitian)
    (hU : U.IsHermitian) (toZ : S * P * T = Pauli.Z.matrix) (toX : S * R * T = Pauli.X.matrix)
    (toY : S * U * T = Pauli.Y.matrix) (form : ∀ N, 2 ≤ N →
      conj S T (hamiltonian .periodic p N) =
        hamiltonian .periodic ⟨Matrix.diagonal ![0, Jy, Jz], ![g, 0, 0]⟩ N) :
    Satisfies (periodic.family p) := by
  classical
  have inv' := mul_eq_one_comm.mp inv
  have two : EventualRangeBound (periodic.family p) 2 :=
    ⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  have finite : ∃ t, EventualRangeBound (periodic.family p) t := ⟨2, two⟩
  have small := Nat.find_min' finite two
  refine ⟨Nat.find finite, ⟨Nat.find_spec finite, fun _ hs => Nat.find_min finite hs⟩,
    fun a => a + 2, fun a => 2 * (a + 2), (show Nat.find finite < 3 by omega),
    fun a _ => ⟨Nat.add_lt_add_right (Nat.lt_succ_self a) 2, le_rfl⟩, fun N hN => ?_⟩
  have h₂ : 2 ≤ N := hN
  have : NeZero N := ⟨by omega⟩
  have fits (a : Available (fun a => 2 * (a + 2)) N) : a.val + 1 + 1 ≤ N := by
    have reached : 2 * (a.val + 2) ≤ N := a.2.2
    omega
  refine ⟨fun a => frameCharge P R U N (a.val + 1) (fits a), fun a => ?_, fun a c => ?_⟩
  · have one : 1 ≤ a.val := a.2.1
    have reached : 2 * (a.val + 2) ≤ N := a.2.2
    have moved := conj_frameCharge inv toZ toX toY (fits a)
    refine ⟨Chain.translationSum_isHermitian _ _ (frameDensity_isHermitian hP hR hU _),
      ⟨Chain.translationSum_mem_rangeLE (fits a) le_rfl _, ?_⟩, ?_⟩
    · have conserved := commute_conj inv'
        (XYNormalField.axisCharge_commute_xy (by omega : 2 ≤ a.val + 1) (by omega) (fits a) Jy Jz g)
      rw [← form N h₂, ← moved, conj_conj inv, conj_conj inv] at conserved
      exact conserved
    · intro low
      have mem : frameCharge P R U N (a.val + 1) (fits a) ∈
          Chain.rangeLE (Fin 2) .periodic N (a.val + 1) := low
      have movedLow := conj_mem_rangeLE inv mem
      rw [moved] at movedLow
      exact axisCharge_not_mem (by omega) (by omega) (fits a) movedLow
  · have ra : 2 * (a.val + 2) ≤ N := a.2.2
    have rc : 2 * (c.val + 2) ≤ N := c.2.2
    have commute := commute_conj inv' (axisCharge_commute (N := N)
      (by omega : 1 ≤ a.val + 1) (by omega : 1 ≤ c.val + 1) (by omega) (fits a) (fits c))
    rw [← conj_frameCharge inv toZ toX toY (fits a), ← conj_frameCharge inv toZ toX toY (fits c),
      conj_conj inv, conj_conj inv] at commute
    exact commute

/-- For a symmetric rank-two exchange with a field normal to the exchange plane, the
periodic chain admits mutually commuting self-adjoint charges of every exact range
from three upwards. At range k the witness works on every ring of size at least 2k. -/
public theorem periodicXYNormalField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xyNormalField where
  nonempty := NoHigherLocalCharges.periodicXYNormalField.nonempty
  applicable p hp := NoHigherLocalCharges.periodicXYNormalField.applicable p hp
  satisfies p hp := by
    obtain ⟨S, T, P, R, U, Jz, Jy, g, inv, hP, hR, hU, toZ, toX, toY, form⟩ :=
      XYNormalField.exists_normal_frame hp
    exact hierarchy_in_frame p S T P R U Jy Jz g inv hP hR hU toZ toX toY form

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
