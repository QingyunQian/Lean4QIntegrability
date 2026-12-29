module

public import Lean4QIntegrability.Models.AlternatingPXP.Basic
public import Lean4QIntegrability.Models.AlternatingPXP.Orbits

@[expose] public section

namespace Lean4QIntegrability.AlternatingPXP

theorem hamiltonian_isHermitian (p : Parameters) (L : ℕ) :
    (hamiltonian p L).IsHermitian :=
  MatrixPath.transportedLog_hermitian _ _ _ _

theorem hamiltonian_chirality (p : Parameters) (L : ℕ) :
    hamiltonian p L * Blockade.chirality .periodic L =
      Blockade.chirality .periodic L * (-hamiltonian p L) :=
  layers_chirality L (step p) (step_pos p).le

namespace Examples

open Blockade MatrixPath
noncomputable section

/-- The reduced matrix h, with both layers normalized in the orbit basis. -/
def reducedHamiltonian (p : Parameters) : Matrix (Fin 8) (Fin 8) ℂ :=
  reducedLog (step p) (step_pos p).le

theorem intertwine_hamiltonian (p : Parameters) :
    hamiltonian p 6 * embedding = embedding * reducedHamiltonian p :=
  intertwine_log (step p) (step_pos p).le

theorem from_vacuum (p : Parameters) (x : Six) :
    hamiltonian p 6 x vacuum = factor (orbit x.val) * reducedHamiltonian p (orbit x.val) 0 :=
  log_from_vacuum (step p) (step_pos p).le x

/-- The all-odd word 010101 is a singleton orbit. -/
theorem allOdd_from_vacuum (p : Parameters) :
    hamiltonian p 6 allOdd vacuum = reducedHamiltonian p 6 0 := by
  rw [from_vacuum, show orbit allOdd.val = 6 by decide, show factor 6 = 1 by rfl, one_mul]

/-- The word 000001 occurs in an orbit of three distinct words. -/
theorem singleOdd_from_vacuum (p : Parameters) :
    hamiltonian p 6 singleOdd vacuum = reducedHamiltonian p 1 0 / Real.sqrt 3 := by
  rw [from_vacuum, show orbit singleOdd.val = 1 by decide,
    show factor 1 = (Real.sqrt 3 : ℂ)⁻¹ by rfl, div_eq_mul_inv, mul_comm]

/-- The input 000000 and output 000101 have equal occupation parity. -/
theorem doubleOdd_from_vacuum (p : Parameters) : hamiltonian p 6 doubleOdd vacuum = 0 :=
  same_parity_entry 6 (step p) (step_pos p).le doubleOdd vacuum (by decide +kernel)

end
end Examples
end Lean4QIntegrability.AlternatingPXP
