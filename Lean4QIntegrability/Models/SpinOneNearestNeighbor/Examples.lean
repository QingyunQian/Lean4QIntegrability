module

public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Lean4QIntegrability.SpinOneNearestNeighbor.Examples

noncomputable def dipoleQuadrupole (t : ℝ) : Parameters where
  K a b := if a = 2 ∧ b = 3 then t else 0
  v a := if a = 2 then 1 else 0

noncomputable def orientedQuadrupoles (t : ℝ) : Parameters where
  K a b := if a = 5 ∧ b = 3 then t else 0
  v := 0

private theorem dipole_bond (t : ℝ) : bondDensity (dipoleQuadrupole t) =
    (t : ℂ) • Op.tensor ![generator 2, generator 3] := by
  simp [bondDensity, dipoleQuadrupole, apply_ite, ite_and]

private theorem quadrupole_bond (t : ℝ) : bondDensity (orientedQuadrupoles t) =
    (t : ℂ) • Op.tensor ![generator 5, generator 3] := by
  simp [bondDensity, orientedQuadrupoles, apply_ite, ite_and]

private theorem dipole_potential (t : ℝ) : potential (dipoleQuadrupole t) = generator 2 := by
  simp [potential, dipoleQuadrupole, apply_ite]

private theorem quadrupole_potential (t : ℝ) : potential (orientedQuadrupoles t) = 0 := by
  simp [potential, orientedQuadrupoles]

local macro "catalog_entry" : tactic => `(tactic| (
  simp [periodic, openFree, family, hamiltonian, dipole_bond, quadrupole_bond, dipole_potential,
    quadrupole_potential, Chain.translationSum, Boundary.starts, Finset.sum_filter, Chain.offset, Op.embed_apply,
    Op.site, Function.update, Matrix.one_apply, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.prod_univ_two, Fin.prod_univ_three, Fin.forall_fin_succ, Function.comp_def,
    Matrix.smul_apply, generator, Spin.sz, Matrix.diagonal_apply] <;> norm_num <;> ring))

/-- The two orientations of the short ring put the quadrupole on either site. -/
theorem dipoleQuadrupole_two (t : ℝ) (a b : Fin 3) :
    (periodic.family (dipoleQuadrupole t)).hamiltonian 2 (by change 2 ≤ 2; decide)
      ![a, b] (![0, 0] : Fin 2 → Fin 3) =
      (if a = 0 ∧ b = 0 then 2 else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then t else 0 : ℂ) := by
  fin_cases a <;> fin_cases b <;> catalog_entry

/-- Only the closing bond contributes to this three-site oriented matrix entry. -/
theorem orientedQuadrupoles_three (t : ℝ) :
    (periodic.family (orientedQuadrupoles t)).hamiltonian 3 (by change 2 ≤ 3; decide)
      (![2, 0, 2] : Fin 3 → Fin 3) (![0, 0, 0] : Fin 3 → Fin 3) = Complex.I * t := by
  catalog_entry

/-- The entire one-site Hamiltonian consists of one copy of the potential. -/
theorem openFree_one (p : Parameters) :
    (openFree.family p).hamiltonian 1 (by change 1 ≤ 1; decide) =
      Op.site (potential p) (0 : Fin 1) := by
  simp [openFree, family, hamiltonian]

/-- The sole bond acts from left to right. Each endpoint contributes one Z term. -/
theorem openFree_dipoleQuadrupole_two (t : ℝ) (a b : Fin 3) :
    (openFree.family (dipoleQuadrupole t)).hamiltonian 2 (by change 1 ≤ 2; decide)
      ![a, b] (![0, 0] : Fin 2 → Fin 3) =
      (if a = 0 ∧ b = 0 then 2 else if a = 0 ∧ b = 2 then t else 0 : ℂ) := by
  fin_cases a <;> fin_cases b <;> catalog_entry

/-- The end-to-end entry of the periodic example vanishes with free ends. -/
theorem openFree_orientedQuadrupoles_three (t : ℝ) :
    (openFree.family (orientedQuadrupoles t)).hamiltonian 3 (by change 1 ≤ 3; decide)
      (![2, 0, 2] : Fin 3 → Fin 3) (![0, 0, 0] : Fin 3 → Fin 3) = 0 := by
  catalog_entry

end Lean4QIntegrability.SpinOneNearestNeighbor.Examples
