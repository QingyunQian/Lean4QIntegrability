import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

macro "allowed_size" : tactic => `(tactic| (change 1 ≤ _; decide))

macro "expand_entry" : tactic => `(tactic| (
  simp [periodic, openFree, family, hamiltonian, bondDensity, axis, Chain.translationSum,
    Chain.productSum, Chain.productAt, Op.tensor_mul, Boundary.starts, Chain.offset, Op.embed_apply, PauliString.toOp, Pauli.matrix,
    Op.site, Function.update, Matrix.one_apply, Finset.sum_filter, Fin.sum_univ_two,
    Fin.sum_univ_three, Fin.prod_univ_two, Fin.prod_univ_three,
    Fin.forall_fin_succ, Function.comp_def, Matrix.smul_apply, Complex.ext_iff] <;> norm_num))

namespace ReviewChecks

noncomputable def refEntry : Parameters → ℂ :=
  fun (p : Parameters) => (p.J 0 0 : ℂ) - (p.J 1 1 : ℂ) + Complex.I * ((p.J 0 1 : ℂ) + (p.J 1 0 : ℂ))

def refSizes : ℕ → Prop :=
  fun (N : ℕ) => 1 ≤ N

theorem sizes (p : Parameters) (N : ℕ) :
    N ∈ (openFree.family p).sizes ↔ refSizes N := Iff.rfl

theorem referenceEntry (p : Parameters) :
    (openFree.family p).hamiltonian 2 (by allowed_size)
      (![1, 1] : Fin 2 → Fin 2) (![0, 0] : Fin 2 → Fin 2) = refEntry p := by
  unfold refEntry
  expand_entry
  ring

end ReviewChecks
