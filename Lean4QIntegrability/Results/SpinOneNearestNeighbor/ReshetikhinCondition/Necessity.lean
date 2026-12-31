module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialColumns
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Necessity of the nine axial identities for a fixed density

Subtract the explicit witness from an arbitrary two-site witness. Every
remaining matrix entry must be a difference of two entries of the same
matrix, supported on triples with a common end. These support restrictions
and the consistency of the repeated entries give the nine scalar tests.
No symmetry of the unknown witness is assumed.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial.Weights

open Lean4QIntegrability.ReshetikhinCondition
  (leftBond rightBond leftBond_apply rightBond_apply LocalIdentity)

noncomputable section

variable (w : Weights)

theorem residual_entry {K : Two} (h : LocalIdentity w.bond K) (i j k l m n : Fin 3) :
    w.expansion l m n ![i, j, k] =
      (if i = l then (K - w.witness.bond) ![j, k] ![m, n] else 0) -
      (if k = n then (K - w.witness.bond) ![i, j] ![l, m] else 0) := by
  have d : w.residual = rightBond (K - w.witness.bond) - leftBond (K - w.witness.bond) := by
    rw [residual, h]
    simp only [leftBond, rightBond, Op.embed_sub]
    abel
  rw [← columns, ket, Matrix.mulVec_single_one, Matrix.col_apply, d,
    Matrix.sub_apply, leftBond_apply, rightBond_apply]
  rfl

/-- Read the residual on a handful of triples. In each pair used below either the
two bond entries are identical, or they occur with opposite signs. -/
theorem vanish_of_identity {K : Two} (h : LocalIdentity w.bond K) : w.Vanish := by
  have f := w.residual_entry h
  generalize K - w.witness.bond = B at f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [expansion, ket_apply] using f 0 0 2 1 0 1
  · simpa [expansion, ket_apply] using f 0 0 2 1 1 0
  · have e := f 0 1 1 0 2 0
    have b := f 1 1 0 2 0 0
    simp [expansion, ket_apply] at e b
    linear_combination -e - b
  · have e := f 0 1 1 1 0 1
    have b := f 0 1 0 1 0 0
    simp [expansion, ket_apply] at e b
    linear_combination e - b
  · have e := f 0 1 2 0 2 1
    have b := f 2 1 2 2 2 1
    simp [expansion, ket_apply] at e b
    linear_combination b - e
  · simpa [expansion, ket_apply] using f 0 1 2 1 2 0
  · have e := f 0 2 1 0 2 1
    have b := f 0 2 2 0 2 2
    have c := f 2 2 1 2 2 1
    simp [expansion, ket_apply] at e b c
    linear_combination (-e + b + c) / 2
  · have e := f 0 2 1 1 1 1
    have b := f 0 0 2 0 1 1
    simp [expansion, ket_apply] at e b
    linear_combination e + b
  · have e := f 0 2 1 2 0 1
    have b := f 0 0 2 0 2 0
    simp [expansion, ket_apply] at e b
    linear_combination e + b

/-- This equivalence concerns the displayed density. It does not quantify
over representatives of the same periodic Hamiltonian. -/
theorem exists_witness_iff : (∃ K : Two, LocalIdentity w.bond K) ↔ w.Vanish := by
  constructor
  · rintro ⟨K, id⟩
    exact w.vanish_of_identity id
  · exact fun h => ⟨_, w.identity_of_vanish h⟩

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial.Weights
