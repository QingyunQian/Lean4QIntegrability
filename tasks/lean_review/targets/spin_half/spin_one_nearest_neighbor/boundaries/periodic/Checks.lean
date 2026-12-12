import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

macro "allowed_size" : tactic => `(tactic| (change 2 ≤ _; decide))

macro "expand_entry" : tactic => `(tactic| (
  simp [periodic, family, hamiltonian, bondDensity, potential, Chain.translationSum,
    Boundary.starts, Chain.offset, Op.embed_apply, Op.site, Function.update,
    Matrix.one_apply, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.prod_univ_two, Fin.prod_univ_three, Fin.forall_fin_succ, Function.comp_def,
    Matrix.smul_apply, Fin.sum_univ_eight, generator, Spin.sx, Spin.sy, Spin.sz,
    Spin.lowering_apply, Spin.raising, Spin.Level, Matrix.diagonal_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.sum_univ_succ, Matrix.mul_apply] <;> norm_num <;> ring_nf <;> norm_num [← Complex.ofReal_pow] <;> ring))

namespace ReviewChecks

noncomputable def refEntry : Parameters → ℂ :=
  fun (p : Parameters) => (p.K 3 3 : ℂ) - (p.K 5 5 : ℂ) + Complex.I * ((p.K 3 5 : ℂ) + (p.K 5 3 : ℂ))

def refSizes : ℕ → Prop :=
  fun (N : ℕ) => 2 ≤ N

theorem sizes (p : Parameters) (N : ℕ) :
    N ∈ (periodic.family p).sizes ↔ refSizes N := Iff.rfl

theorem referenceEntry (p : Parameters) :
    (periodic.family p).hamiltonian 3 (by allowed_size)
      (![2, 0, 2] : Fin 3 → Fin 3) (![0, 0, 0] : Fin 3 → Fin 3) = refEntry p := by
  unfold refEntry
  expand_entry

end ReviewChecks
