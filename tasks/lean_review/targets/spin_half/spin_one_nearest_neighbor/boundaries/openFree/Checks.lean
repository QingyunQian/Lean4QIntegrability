import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

macro "allowed_size" : tactic => `(tactic| (change 1 ≤ _; decide))

macro "expand_entry" : tactic => `(tactic| (
  simp [openFree, family, hamiltonian, bondDensity, potential, Chain.translationSum,
    Boundary.starts, Chain.offset, Op.embed_apply, Op.site, Function.update, Matrix.transpose_apply,
    Matrix.one_apply, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.prod_univ_two, Fin.prod_univ_three, Fin.forall_fin_succ, Function.comp_def,
    Matrix.smul_apply, Fin.sum_univ_eight, generator, Spin.sx, Spin.sy, Spin.sz,
    Spin.lowering_apply, Spin.raising, Spin.Level, Matrix.diagonal_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.sum_univ_succ, Matrix.mul_apply] <;> norm_num <;> ring_nf <;> norm_num [← Complex.ofReal_pow] <;> ring))

namespace ReviewChecks

theorem allowedLengths (p : Parameters) (N : ℕ) :
    N ∈ (openFree.family p).sizes ↔ 1 ≤ N := Iff.rfl

theorem isolatedSite (p : Parameters) (s t : Fin 1 → Fin 3) :
    (openFree.family p).hamiltonian 1 (by allowed_size) s t = potential p (s 0) (t 0) := by
  simp [openFree, family, hamiltonian, Op.site, Op.tensor_apply]

end ReviewChecks
