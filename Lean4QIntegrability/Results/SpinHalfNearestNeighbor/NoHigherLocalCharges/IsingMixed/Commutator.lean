module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.PauliHamiltonian
public import Lean4QIntegrability.Knowledge.Pauli.PauliAlgebra

@[expose] public section

namespace Lean4QIntegrability.PauliWord

@[simp] theorem combine_comm {N} (w v : PauliWord N) : w.combine v = v.combine w := by
  funext i
  change (w i).combine (v i) = (v i).combine (w i)
  cases w i <;> cases v i <;> rfl

/-- Coefficient of [v,Q] tested against w. Cyclicity of trace moves the
commutator onto the test word, regardless of the support of Q. -/
noncomputable def response {N} (w v : PauliWord N) (Q : Op (Fin 2) (Fin N)) : ℂ :=
  (w.phase v - v.phase w) * (w.combine v).coeff Q

theorem response_eq {N} (w v : PauliWord N) (Q : Op (Fin 2) (Fin N)) :
    w.coeff (v.matrix * Q - Q * v.matrix) = response w v Q := by
  classical
  unfold coeff response
  rw [mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle' w.matrix Q v.matrix, ← Matrix.mul_assoc]
  simp only [matrix_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [combine_comm v w]
  unfold coeff
  ring

@[simp] theorem coeff_sub {N} (w : PauliWord N) (A B : Op (Fin 2) (Fin N)) :
    w.coeff (A-B) = w.coeff A - w.coeff B := by simp [coeff, mul_sub, sub_div]

@[simp] theorem coeff_sum {ι N} (s : Finset ι) (w : PauliWord N) (A : ι → Op (Fin 2) (Fin N)) :
    w.coeff (∑ i ∈ s, A i) = ∑ i ∈ s, w.coeff (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [ha, ih]

end Lean4QIntegrability.PauliWord

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

/-- The complete set of Pauli-coefficient equations for a commuting operator.
Each bond is counted once, including the periodic boundary. -/
theorem conservation_equation {N} {p : AxisParameters} {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (axisHamiltonian .periodic p N) Q) (w : PauliWord N) :
    ∑ j : Fin N, ((p.J : ℂ) * w.response (bondWord j) Q +
      (p.g : ℂ) * w.response (fieldWord j .X) Q +
      (p.h : ℂ) * w.response (fieldWord j .Z) Q) = 0 := by
  have eq := congrArg w.coeff (sub_eq_zero.mpr hc.eq)
  simp only [hamiltonian_eq_sum, interaction, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib,
    PauliWord.coeff_sum, PauliWord.coeff_zero, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, PauliWord.coeff_sub, PauliWord.coeff_add, PauliWord.coeff_smul] at eq
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
  convert eq using 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [← PauliWord.response_eq, PauliWord.coeff_sub]
  ring

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
