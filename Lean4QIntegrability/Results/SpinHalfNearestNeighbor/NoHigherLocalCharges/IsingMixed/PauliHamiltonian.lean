module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.AxisModel
public import Lean4QIntegrability.Knowledge.Pauli.Locality
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

def fieldWord {N} (j : Fin N) (p : Pauli) : PauliWord N :=
  fun i => if i = j then p else .I

/-- Two Z factors on a one-site periodic chain multiply to the identity. -/
def bondWord {N} (j : Fin N) : PauliWord N :=
  fun i => if (decide (i = j)) ^^ (decide (i = offset j 1)) then .Z else .I

/-- Per-site contribution to Chiba's H, Eq. (1). g is the transverse field. -/
noncomputable def interaction (p : AxisParameters) {N} (j : Fin N) : Op (Fin 2) (Fin N) :=
  (-(p.J : ℂ)) • (bondWord j).matrix +
  (-(p.g : ℂ)) • (fieldWord j .X).matrix +
  (-(p.h : ℂ)) • (fieldWord j .Z).matrix

private theorem field_product {N} (j : Fin N) (a : Pauli) :
    Chain.productAt ![a.matrix] j = (fieldWord j a).matrix := by
  simp only [Chain.productAt, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Fin.val_zero, Chain.offset_zero, Matrix.cons_val_zero]
  apply congrArg Op.tensor
  funext i
  by_cases h : i = j <;> simp [Function.update, fieldWord, h, Pauli.matrix]

private theorem bond_product {N} (j : Fin N) :
    Chain.productAt ![Pauli.matrix .Z, Pauli.matrix .Z] j = (bondWord j).matrix := by
  have zz : Pauli.Z.matrix * Pauli.Z.matrix = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue]
  simp only [Chain.productAt, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Fin.val_zero, Chain.offset_zero, Op.site, Op.tensor_mul]
  apply congrArg Op.tensor
  funext i
  change Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j Pauli.Z.matrix i *
    Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (offset j 1) Pauli.Z.matrix i =
    (bondWord j i).matrix
  unfold bondWord
  generalize offset j 1 = l
  by_cases first : i = j <;> by_cases second : i = l <;>
    subst_vars <;> simp_all [Function.update, show Pauli.I.matrix = 1 by rfl]

/-- Pauli expansion of the fixed-axis periodic Hamiltonian, including short rings. -/
theorem hamiltonian_eq_sum (p : AxisParameters) (N : ℕ) :
    axisHamiltonian .periodic p N = ∑ j : Fin N, interaction p j := by
  simp [axisHamiltonian, Chain.productSum, Boundary.starts, interaction, bond_product, field_product,
    Finset.smul_sum, Finset.sum_add_distrib]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
