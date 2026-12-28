import Lean4QIntegrability.Models.RydbergBlockade4.Conditions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.RydbergBlockade4

macro "allowed_size" : tactic => `(tactic| (change 6 ≤ _; decide))

macro "expand_entry" : tactic => `(tactic| (
  simp [periodic, family, BlockadeFamily.toPhysical, hamiltonian, Chain.translationSum,
    Boundary.starts, Finset.sum_filter, Fin.sum_univ_six, Fin.sum_univ_seven, Fin.sum_univ_eight,
    Chain.offset, Op.embed_apply, Op.tensor_apply, Fin.forall_fin_succ, Function.comp_def,
    Fin.prod_univ_four,
    Matrix.smul_apply, Pauli.matrix, occupied, vacant]
  <;> norm_num <;> ring))

namespace ReviewChecks

noncomputable def refEntry1 : Parameters → ℂ :=
  fun (p : Parameters) => (p.a : ℂ) + 2 * (p.b : ℂ)

noncomputable def refEntry2 : Parameters → ℂ :=
  fun (p : Parameters) => (p.a : ℂ)

noncomputable def refEntry3 : Parameters → ℂ :=
  fun (p : Parameters) => (p.u : ℂ)

noncomputable def refEntry4 : Parameters → ℂ :=
  fun (p : Parameters) => 2 * (p.u : ℂ) + (p.v : ℂ)

noncomputable def refEntry5 : Parameters → ℂ :=
  fun (p : Parameters) => 2 * (p.u : ℂ) + 2 * (p.w : ℂ)

noncomputable def refEntry6 : Parameters → ℂ :=
  fun (p : Parameters) => (p.k : ℂ)

def refSizes : ℕ → Prop :=
  fun (N : ℕ) => 6 ≤ N

theorem sizes (p : Parameters) (N : ℕ) :
    N ∈ (periodic.family p).sizes ↔ refSizes N := Iff.rfl

set_option maxHeartbeats 1200000 in
theorem referenceEntry (p : Parameters) :
    (periodic.family (p : Parameters)).hamiltonian 6 (by allowed_size)
      (⟨(![1, 0, 0, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6)
      (⟨(![0, 0, 0, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6) = refEntry1 p ∧
    (periodic.family (p : Parameters)).hamiltonian 6 (by allowed_size)
      (⟨(![1, 0, 1, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6)
      (⟨(![0, 0, 1, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6) = refEntry2 p ∧
    (periodic.family (p : Parameters)).hamiltonian 6 (by allowed_size)
      (⟨(![1, 0, 0, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6)
      (⟨(![1, 0, 0, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6) = refEntry3 p ∧
    (periodic.family (p : Parameters)).hamiltonian 6 (by allowed_size)
      (⟨(![1, 0, 1, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6)
      (⟨(![1, 0, 1, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6) = refEntry4 p ∧
    (periodic.family (p : Parameters)).hamiltonian 6 (by allowed_size)
      (⟨(![1, 0, 0, 1, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6)
      (⟨(![1, 0, 0, 1, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6) = refEntry5 p ∧
    (periodic.family (p : Parameters)).hamiltonian 6 (by allowed_size)
      (⟨(![0, 0, 0, 0, 0, 1] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6)
      (⟨(![1, 0, 0, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6) = refEntry6 p := by
  unfold refEntry1 refEntry2 refEntry3 refEntry4 refEntry5 refEntry6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> expand_entry

end ReviewChecks
