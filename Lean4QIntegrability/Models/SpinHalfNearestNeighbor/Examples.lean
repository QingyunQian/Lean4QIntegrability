module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The six catalog columns in site order, checked on every computational basis row. -/

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.Examples

noncomputable def oriented : Parameters :=
  ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 0], ![0, 0, 1]⟩

noncomputable def xxField : Parameters :=
  ⟨!![1, 0, 0; 0, 0, 0; 0, 0, 0], ![1, 0, 0]⟩

noncomputable def oneSpin : Parameters :=
  ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], ![1, 2, 3]⟩

local macro "catalog_entry" : tactic => `(tactic| (
  simp [oriented, xxField, oneSpin, periodic, openFree, family, hamiltonian, bondDensity, axis, Chain.translationSum,
    Boundary.starts, Chain.offset, Op.embed_apply, PauliString.toOp, Pauli.matrix,
    Op.site, Function.update, Matrix.one_apply, Finset.sum_filter, Fin.sum_univ_two,
    Fin.sum_univ_three, Fin.prod_univ_two, Fin.prod_univ_three,
    Fin.forall_fin_succ, Function.comp_def, Matrix.smul_apply, Complex.ext_iff] <;> norm_num))

theorem periodic_oriented_two (a b : Fin 2) :
    (periodic.family oriented).hamiltonian 2 (by change 2 ≤ 2; decide)
      ![a, b] (![0, 1] : Fin 2 → Fin 2) = 0 := by
  fin_cases a <;> fin_cases b <;> catalog_entry

theorem openFree_oriented_two (a b : Fin 2) :
    (openFree.family oriented).hamiltonian 2 (by change 1 ≤ 2; decide)
      ![a, b] (![0, 1] : Fin 2 → Fin 2) =
      (if a = 1 ∧ b = 0 then -2 * Complex.I else 0) := by
  fin_cases a <;> fin_cases b <;> catalog_entry

theorem periodic_oriented_three (a b c : Fin 2) :
    (periodic.family oriented).hamiltonian 3 (by change 2 ≤ 3; decide)
      ![a, b, c] (![1, 0, 0] : Fin 3 → Fin 2) =
      (if a = 1 ∧ b = 0 ∧ c = 0 then 1
       else if a = 0 ∧ b = 1 ∧ c = 0 then 2 * Complex.I
       else if a = 0 ∧ b = 0 ∧ c = 1 then -2 * Complex.I else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> catalog_entry

theorem periodic_xx_two (a b : Fin 2) :
    (periodic.family xxField).hamiltonian 2 (by change 2 ≤ 2; decide)
      ![a, b] (![0, 0] : Fin 2 → Fin 2) =
      (if a = 1 ∧ b = 1 then 2 else if a ≠ b then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> catalog_entry

theorem openFree_xx_two (a b : Fin 2) :
    (openFree.family xxField).hamiltonian 2 (by change 1 ≤ 2; decide)
      ![a, b] (![0, 0] : Fin 2 → Fin 2) = (if a = 0 ∧ b = 0 then 0 else 1) := by
  fin_cases a <;> fin_cases b <;> catalog_entry

theorem openFree_one (a : Fin 2) :
    (openFree.family oneSpin).hamiltonian 1 (by change 1 ≤ 1; decide)
      ![a] (![0] : Fin 1 → Fin 2) = (if a = 0 then 3 else 1 + 2 * Complex.I) := by
  fin_cases a <;> catalog_entry

end Lean4QIntegrability.SpinHalfNearestNeighbor.Examples
