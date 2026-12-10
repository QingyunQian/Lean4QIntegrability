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
    Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.sum_univ_succ, Matrix.mul_apply] <;> norm_num <;> ring))

namespace ReviewChecks

end ReviewChecks
