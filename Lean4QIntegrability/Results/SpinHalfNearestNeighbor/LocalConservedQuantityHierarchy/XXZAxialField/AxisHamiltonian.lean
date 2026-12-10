module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.AxisRotation
public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Uniaxial

/-! Rotating the simple axis of the uniaxial exchange also rotates its aligned
field. The same change of spin basis works for both boundary conditions. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters hamiltonian bondDensity axialMatrix)
open NoHigherLocalCharges.IsingMixed

/-- Cartesian exchange and field parameters when the simple axis is Z. -/
noncomputable def axisParameters (J K b : ℝ) : Parameters :=
  ⟨Matrix.diagonal ![J, J, K], ![0, 0, b]⟩

private theorem conj_swap (S : XXX.Aux) (unit : S * S = 1) :
    conj S S (XXX.swap (B := XXX.Spin) (0 : Fin 2) 1) = XXX.swap 0 1 := by
  let T : Op XXX.Spin (Fin 2) := Op.tensor fun _ => S
  let P := XXX.swap (B := XXX.Spin) (0 : Fin 2) 1
  have comm : T * P = P * T := by
    ext s t
    have test (w : Fin 2 → XXX.Spin) : w ∘ Equiv.swap 0 1 = t ↔ w = t ∘ Equiv.swap 0 1 := by
      constructor <;> rintro rfl <;> funext i <;> simp [Function.comp_def]
    simp only [Matrix.mul_apply, P, XXX.swap_apply, test, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [T, Fin.prod_univ_two, mul_comm]
  change T * P * T = P
  rw [comm, Matrix.mul_assoc, show T * T = 1 from uniform_mul unit, mul_one]

private theorem axial_density (p : Parameters) (J K : ℝ) (u : Fin 3 → ℝ)
    (shape : p.J = axialMatrix J K u) :
    bondDensity p = (J : ℂ) • ((2 : ℕ) • XXX.swap 0 1 - 1) +
      ((K - J : ℝ) : ℂ) • Op.tensor ![spin u, spin u] := by
  rw [← XXX.pauli_bond_eq_swap]
  ext s t
  simp [bondDensity, shape, axialMatrix, Matrix.vecMulVec, Matrix.one_apply, spin,
    Lean4QIntegrability.SpinHalfNearestNeighbor.axis, PauliString.toOp, Fin.sum_univ_three,
    Fin.prod_univ_two]
  ring

private theorem bond_in_frame (p : Parameters) (J K b : ℝ) (u : Fin 3 → ℝ)
    (shape : p.J = axialMatrix J K u) (S : XXX.Aux) (unit : S * S = 1)
    (rot : S * spin u * S = Pauli.Z.matrix) :
    conj S S (bondDensity p) = bondDensity (axisParameters J K b) := by
  let z : Fin 3 → ℝ := ![0, 0, 1]
  have axis : spin z = Pauli.Z.matrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spin_eq, z, Pauli.matrix]
  have fixed : (axisParameters J K b).J = axialMatrix J K z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisParameters, axialMatrix, Matrix.vecMulVec, z]
  have iso : conj S S ((2 : ℕ) • XXX.swap (B := XXX.Spin) (0 : Fin 2) 1 - 1) =
      (2 : ℕ) • XXX.swap 0 1 - 1 := by
    rw [two_nsmul, sub_eq_add_neg, conj_add, conj_add, conj_swap S unit]
    congr 1
    simp [conj, uniform_mul unit]
  have along : conj S S (Op.tensor ![spin u, spin u]) =
      Op.tensor ![Pauli.Z.matrix, Pauli.Z.matrix] := by
    rw [conj_tensor]
    congr 1
    funext j
    fin_cases j <;> exact rot
  rw [axial_density p J K u shape, axial_density _ J K z fixed, conj_add, conj_smul,
    conj_smul, iso, along, axis]

/-- A common change of all single-site bases rotates the uniaxial exchange
and its aligned uniform field into the Cartesian XXZ Hamiltonian. This holds
at all sizes, including sizes where the model contains only the field. -/
theorem hamiltonian_in_axial_frame (p : Parameters) (J K b : ℝ) (u : Fin 3 → ℝ)
    (shape : p.J = axialMatrix J K u) (field : ∀ i, p.b i = b * u i)
    (S : XXX.Aux) (unit : S * S = 1) (rot : S * spin u * S = Pauli.Z.matrix)
    (bc : Boundary) (N : ℕ) :
    conj S S (hamiltonian bc p N) = hamiltonian bc (axisParameters J K b) N := by
  have align : spin p.b = (b : ℂ) • spin u := by
    simp only [spin, field, Complex.ofReal_mul, ← Finset.smul_sum, mul_smul]
  have axial : spin (axisParameters J K b).b = (b : ℂ) • Pauli.Z.matrix := by
    simp [spin, axisParameters, Fin.sum_univ_three, Lean4QIntegrability.SpinHalfNearestNeighbor.axis]
  simp only [hamiltonian, field_eq, conj_add]
  congr 1
  · split_ifs with h
    · simp only [Chain.translationSum, conj_sum, conj_embed unit, bond_in_frame p J K b u shape S unit rot]
    · exact conj_zero
  · simp only [conj_sum, conj_site unit, align, axial, Matrix.mul_smul, Matrix.smul_mul, rot]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
