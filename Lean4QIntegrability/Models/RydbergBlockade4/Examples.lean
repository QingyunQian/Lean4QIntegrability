module

public import Lean4QIntegrability.Models.RydbergBlockade4.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lean4QIntegrability.RydbergBlockade4.Examples

local macro "catalog_entry" : tactic => `(tactic| (
  simp [periodic, family, BlockadeFamily.toPhysical, hamiltonian, Chain.translationSum,
    Boundary.starts, Fin.sum_univ_six, Chain.offset, Op.embed_apply, Op.tensor_apply,
    Fin.forall_fin_succ, Function.comp_def, Fin.prod_univ_four,
    Matrix.smul_apply, Pauli.matrix, occupied, vacant]
  <;> ring))

/-- A spin two sites away is empty on both sides. -/
theorem flip_from_vacuum (p : Parameters) :
    (periodic.family p).hamiltonian 6 (by change 6 ≤ 6; decide)
      (⟨![1, 0, 0, 0, 0, 0], by decide⟩ : Blockade.Basis .periodic 6)
      (⟨![0, 0, 0, 0, 0, 0], by decide⟩ : Blockade.Basis .periodic 6)
      = (p.a : ℂ) + 2 * p.b := by
  catalog_entry

/-- The two spin-dependent parts of the flip cancel. -/
theorem flip_by_excitation (p : Parameters) :
    (periodic.family p).hamiltonian 6 (by change 6 ≤ 6; decide)
      (⟨![1, 0, 1, 0, 0, 0], by decide⟩ : Blockade.Basis .periodic 6)
      (⟨![0, 0, 1, 0, 0, 0], by decide⟩ : Blockade.Basis .periodic 6)
      = (p.a : ℂ) := by
  catalog_entry

/-- The energy of a single isolated excitation. -/
theorem one_excitation (p : Parameters) :
    (periodic.family p).hamiltonian 6 (by change 6 ≤ 6; decide)
      (⟨![1, 0, 0, 0, 0, 0], by decide⟩ : Blockade.Basis .periodic 6)
      (⟨![1, 0, 0, 0, 0, 0], by decide⟩ : Blockade.Basis .periodic 6)
      = (p.u : ℂ) := by
  catalog_entry

/-- One start sees both excitations at distance two. -/
theorem separation_two (p : Parameters) :
    (periodic.family p).hamiltonian 6 (by change 6 ≤ 6; decide)
      (⟨![1, 0, 1, 0, 0, 0], by decide⟩ : Blockade.Basis .periodic 6)
      (⟨![1, 0, 1, 0, 0, 0], by decide⟩ : Blockade.Basis .periodic 6)
      = 2 * (p.u : ℂ) + p.v := by
  catalog_entry

/-- Both starts see the opposite excitation at distance three. -/
theorem separation_three (p : Parameters) :
    (periodic.family p).hamiltonian 6 (by change 6 ≤ 6; decide)
      (⟨![1, 0, 0, 1, 0, 0], by decide⟩ : Blockade.Basis .periodic 6)
      (⟨![1, 0, 0, 1, 0, 0], by decide⟩ : Blockade.Basis .periodic 6)
      = 2 * (p.u : ℂ) + 2 * p.w := by
  catalog_entry

/-- Hopping across the closing bond. -/
theorem closing_bond (p : Parameters) :
    (periodic.family p).hamiltonian 6 (by change 6 ≤ 6; decide)
      (⟨![0, 0, 0, 0, 0, 1], by decide⟩ : Blockade.Basis .periodic 6)
      (⟨![1, 0, 0, 0, 0, 0], by decide⟩ : Blockade.Basis .periodic 6)
      = (p.k : ℂ) := by
  catalog_entry

end Lean4QIntegrability.RydbergBlockade4.Examples
