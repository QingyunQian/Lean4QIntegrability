module

public import Lean4QIntegrability.Core.Lattice.Operator
public import Lean4QIntegrability.Core.Spin.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lean4QIntegrability

/-- Labels of the identity and the three Pauli matrices. -/
inductive Pauli where
  | I | X | Y | Z
  deriving DecidableEq, Repr

namespace Pauli

/-- The Pauli matrices in the basis up, down. -/
def matrix : Pauli → Matrix (Fin 2) (Fin 2) ℂ
  | .I => 1
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, -Complex.I; Complex.I, 0]
  | .Z => !![1, 0; 0, -1]

theorem matrix_isHermitian (p : Pauli) : p.matrix.IsHermitian := by
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [matrix, Matrix.conjTranspose_apply]

/-- The Pauli matrices are twice the spin-1/2 matrices. -/
theorem two_sx : (2 : ℂ) • Spin.sx 1 = matrix .X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Spin.sx, Spin.lowering, Spin.raising, matrix, Matrix.conjTranspose_apply]

theorem two_sy : (2 : ℂ) • Spin.sy 1 = matrix .Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Spin.sy, Spin.lowering, Spin.raising, matrix, Matrix.conjTranspose_apply] <;> ring

theorem two_sz : (2 : ℂ) • Spin.sz 1 = matrix .Z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Spin.sz, Matrix.diagonal, matrix]

end Pauli

/-- One Pauli label for every site. -/
abbrev PauliString (ι : Type*) := ι → Pauli

namespace PauliString

variable {ι : Type*} [Fintype ι]

/-- The tensor product of the Pauli matrices named by the string. -/
def toOp (w : PauliString ι) : Op (Fin 2) ι :=
  Op.tensor fun i => (w i).matrix

theorem toOp_isHermitian (w : PauliString ι) : w.toOp.IsHermitian := by
  rw [Matrix.IsHermitian, toOp, Op.tensor_conjTranspose]
  exact congrArg Op.tensor (funext fun i => (w i).matrix_isHermitian)

end PauliString

end Lean4QIntegrability
