module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Reduction
public import Mathlib.LinearAlgebra.CrossProduct

/-! A common oriented orthonormal frame for a real directed exchange and uniform field. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame

open Lean4QIntegrability.SpinHalfNearestNeighbor
open IsingMixed (spin spin_eq)
open scoped Matrix

/-- Coordinates of the physical parameters in the frame whose axes are the columns of O. -/
noncomputable def coordinates (p : Parameters) (O : Matrix (Fin 3) (Fin 3) ℝ) : Parameters :=
  ⟨O.transpose * p.J * O, O.transpose.mulVec p.b⟩

private theorem spin_product (x y : Fin 3 → ℝ) :
    spin x * spin y = ((x ⬝ᵥ y : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      Complex.I • spin (crossProduct x y) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [IsingMixed.spin_eq, cross_apply, Matrix.mul_apply, Fin.sum_univ_two, dotProduct,
      Fin.sum_univ_three, Matrix.smul_apply, Complex.mul_re, Complex.mul_im] <;> ring

private theorem spin_axes (O : Matrix (Fin 3) (Fin 3) ℝ) (orth : O.transpose * O = 1)
    (orient : O.col 1 = crossProduct (O.col 2) (O.col 0)) :
    ∃ S T : Matrix (Fin 2) (Fin 2) ℂ, S * T = 1 ∧
      ∀ a, S * spin (O.col a) * T = (axis a).matrix := by
  have dots (a b : Fin 3) : O.col a ⬝ᵥ O.col b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a b) orth
  have unit (a : Fin 3) : spin (O.col a) * spin (O.col a) = 1 := by
    simp [IsingMixed.spin_mul_self, dots]
  have perpendicular : O.col 2 ⬝ᵥ O.col 0 = 0 := by simpa using dots 2 0
  obtain ⟨S, T, inv, z, x⟩ := IsingMixed.exists_frame (unit 2) (unit 0)
    (IsingMixed.spin_anticomm perpendicular)
  have product := spin_product (O.col 2) (O.col 0)
  rw [perpendicular, Complex.ofReal_zero, zero_smul, zero_add, ← orient] at product
  have rotated : S * (spin (O.col 2) * spin (O.col 0)) * T =
      (S * spin (O.col 2) * T) * (S * spin (O.col 0) * T) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc T S, mul_eq_one_comm.mp inv, one_mul]
  have xy : Pauli.Z.matrix * Pauli.X.matrix = Complex.I • Pauli.Y.matrix := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two]
  rw [z, x, xy, product, Matrix.mul_smul, Matrix.smul_mul] at rotated
  have y : S * spin (O.col 1) * T = Pauli.Y.matrix :=
    (smul_right_injective _ Complex.I_ne_zero) rotated
  refine ⟨S, T, inv, fun a => ?_⟩
  fin_cases a <;> first | exact x | exact y | exact z

private theorem cast_sum (f : Fin 3 → ℝ) :
    ((∑ i, f i : ℝ) : ℂ) = ∑ i, (f i : ℂ) :=
  map_sum Complex.ofRealHom f Finset.univ

private theorem axis_in_frame (O : Matrix (Fin 3) (Fin 3) ℝ) (orth : O.transpose * O = 1)
    (S T : Matrix (Fin 2) (Fin 2) ℂ)
    (axes : ∀ a, S * spin (O.col a) * T = (axis a).matrix) (i : Fin 3) :
    S * (axis i).matrix * T = ∑ a, (O i a : ℂ) • (axis a).matrix := by
  have back : (∑ a, (O i a : ℂ) • spin (O.col a)) = (axis i).matrix := by
    calc
      _ = ∑ t, (((O * O.transpose) i t : ℝ) : ℂ) • (axis t).matrix := by
        simp only [spin, Matrix.mul_apply, Matrix.transpose_apply, cast_sum,
          Complex.ofReal_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        rfl
      _ = _ := by
        rw [mul_eq_one_comm.mp orth, Finset.sum_eq_single i]
        · simp
        · intro j _ ne; simp [ne.symm]
        · simp
  conv_lhs => rw [← back]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, axes]

private theorem rotated_bond (p : Parameters) (O : Matrix (Fin 3) (Fin 3) ℝ)
    (S T : Matrix (Fin 2) (Fin 2) ℂ)
    (rows : ∀ i, S * (axis i).matrix * T = ∑ a, (O i a : ℂ) • (axis a).matrix) :
    IsingMixed.conj S T (bondDensity p) = bondDensity (coordinates p O) := by
  have pair (a b : Fin 3) : IsingMixed.conj S T (PauliString.toOp ![axis a, axis b]) =
      Op.tensor ![∑ u, (O a u : ℂ) • (axis u).matrix, ∑ u, (O b u : ℂ) • (axis u).matrix] := by
    rw [PauliString.toOp, IsingMixed.conj_tensor]
    congr 1
    funext l; fin_cases l <;> simp [rows]
  simp only [bondDensity, IsingMixed.conj_sum, IsingMixed.conj_smul, pair]
  ext v w
  simp only [coordinates, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Fin.prod_univ_two, PauliString.toOp, Op.tensor_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_add, Complex.ofReal_mul, smul_eq_mul]
  ring

/-- A common frame rotation implements the coordinate change on the entire
Hamiltonian, preserving the orientation of every bond and the field on every site. -/
theorem hamiltonian_in_frame (p : Parameters) (O : Matrix (Fin 3) (Fin 3) ℝ)
    (orth : O.transpose * O = 1) (orient : O.col 1 = crossProduct (O.col 2) (O.col 0)) :
    ∃ S T : Matrix (Fin 2) (Fin 2) ℂ, S * T = 1 ∧ ∀ (bc : Boundary) (N : ℕ),
      IsingMixed.conj S T (hamiltonian bc p N) = hamiltonian bc (coordinates p O) N := by
  obtain ⟨S, T, inv, axes⟩ := spin_axes O orth orient
  have rows := axis_in_frame O orth S T axes
  have field : S * spin p.b * T = spin (O.transpose.mulVec p.b) := by
    simp only [spin, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, rows,
      Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, cast_sum,
      Complex.ofReal_mul, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_comm (p.b b : ℂ)]
  refine ⟨S, T, inv, fun bc N => ?_⟩
  have exchange (hN : 2 ≤ N) : IsingMixed.conj S T (Chain.translationSum bc hN (bondDensity p)) =
      Chain.translationSum bc hN (bondDensity (coordinates p O)) := by
    simp only [Chain.translationSum, IsingMixed.conj_sum, IsingMixed.conj_embed inv,
      rotated_bond p O S T rows]
  unfold hamiltonian
  simp only [IsingMixed.field_eq, IsingMixed.conj_add, IsingMixed.conj_sum, IsingMixed.conj_site inv,
    field, coordinates]
  split <;> rename_i h
  · rw [exchange]; rfl
  · simp [IsingMixed.conj]

/-- One basis change rotates all three spin axes and every two-site exchange density. -/
theorem axes_and_bond_in_frame (O : Matrix (Fin 3) (Fin 3) ℝ) (orth : O.transpose * O = 1)
    (orient : O.col 1 = crossProduct (O.col 2) (O.col 0)) :
    ∃ S T : Matrix (Fin 2) (Fin 2) ℂ, S * T = 1 ∧
      (∀ a, S * spin (O.col a) * T = (axis a).matrix) ∧
      ∀ p : Parameters, IsingMixed.conj S T (bondDensity p) = bondDensity (coordinates p O) := by
  obtain ⟨S, T, inv, axes⟩ := spin_axes O orth orient
  exact ⟨S, T, inv, axes, fun p => rotated_bond p O S T (axis_in_frame O orth S T axes)⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
