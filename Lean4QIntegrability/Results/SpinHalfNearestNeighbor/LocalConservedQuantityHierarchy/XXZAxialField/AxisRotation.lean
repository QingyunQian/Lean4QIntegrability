module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Transfer
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Frame
import Mathlib.Tactic.FieldSimp

/-! A Hermitian unitary change of spin basis takes an arbitrary real unit
axis to the Cartesian Z axis. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open NoHigherLocalCharges.IsingMixed (spin spin_eq spin_mul_self spin_decompose)

/-- A Hermitian involution conjugates the Pauli spin along `u` to Z. Away from
the south pole its axis is the bisector of `u` and Z. At the south pole X works. -/
theorem exists_axial_unitary (u : Fin 3 → ℝ) (hu : dotProduct u u = 1) :
    ∃ S : XXX.Aux, S.IsHermitian ∧ S * S = 1 ∧ S * spin u * S = Pauli.Z.matrix := by
  let z : Fin 3 → ℝ := ![0, 0, 1]
  let v (k : Fin 3) := u k + z k
  have axis : spin z = Pauli.Z.matrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spin_eq, z, Pauli.matrix]
  have bisector : spin v = spin u + Pauli.Z.matrix := by
    simpa only [one_mul, Complex.ofReal_one, one_smul, axis] using spin_decompose 1 u z
  by_cases south : v = 0
  · have zero : spin u + Pauli.Z.matrix = 0 := by
      rw [← bisector, south]
      simp [spin]
    have antipodal : spin u = -Pauli.Z.matrix := eq_neg_of_add_eq_zero_left zero
    refine ⟨Pauli.X.matrix, Pauli.matrix_isHermitian _, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [antipodal]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two]
  · have positive : 0 < dotProduct v v :=
      lt_of_le_of_ne (Finset.sum_nonneg fun k _ => mul_self_nonneg (v k))
        fun h => south (dotProduct_self_eq_zero.mp h.symm)
    let d := Real.sqrt (dotProduct v v)
    have nz : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr positive).ne'
    have square : (d : ℂ) * d = ((dotProduct v v : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt positive.le
    let S : XXX.Aux := (d : ℂ)⁻¹ • spin v
    have invol : S * S = 1 := by
      rw [show S = (d : ℂ)⁻¹ • spin v from rfl, Matrix.smul_mul, Matrix.mul_smul, spin_mul_self,
        smul_smul, smul_smul, ← square]
      field_simp
      exact one_smul _ _
    have unitU : spin u * spin u = 1 := by rw [spin_mul_self, hu]; simp
    have unitZ : Pauli.Z.matrix * Pauli.Z.matrix = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two]
    have intertwine : S * spin u = Pauli.Z.matrix * S := by
      rw [show S = (d : ℂ)⁻¹ • spin v from rfl, Matrix.smul_mul, Matrix.mul_smul, bisector,
        add_mul, mul_add, unitU, unitZ, add_comm]
    refine ⟨S, ?_, invol, ?_⟩
    · rw [Matrix.IsHermitian, show S = (d : ℂ)⁻¹ • spin v from rfl, Matrix.conjTranspose_smul,
        (IsingTransverse.spin_isHermitian v).eq, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    · rw [intertwine, Matrix.mul_assoc, invol, mul_one]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
