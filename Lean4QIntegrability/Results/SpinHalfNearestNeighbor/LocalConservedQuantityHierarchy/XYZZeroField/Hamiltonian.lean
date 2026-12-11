module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.CommutingCoefficients
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.MatrixSeries
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.GateCut
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.MarkedBond
public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Basic

/-! The transfer tangent inserts the XYZ Hamiltonian density on every oriented
bond. The cyclic shift on the right is the regular transfer itself. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open Matrix PowerSeries
open Lean4QIntegrability.SpinHalfNearestNeighbor
noncomputable section

private theorem regular_vertex (g : ℂ) (s t : Spin) :
    vertex g 1 0 s t = XXX.vertex 0 s t := by
  ext i j
  fin_cases i <;> fin_cases j <;> fin_cases s <;> fin_cases t <;>
    simp [vertex, weights, Weights.matrix, XXX.vertex]

private theorem regular_row (g : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    row g 1 0 N s t = XXX.rowMonodromy 0 N s t := by
  induction N with
  | zero => rfl
  | succ N ih => rw [row, XXX.rowMonodromy, regular_vertex, ih]

theorem transferCoeff_zero (g z : ℂ) (N : ℕ) : transferCoeff g z N 0 = XXX.transfer N 0 := by
  change (transfer _ _ _ _).map (coeff 0) = _
  rw [coeff_zero_eq_constantCoeff]
  change constantCoeff.mapMatrix (transfer _ _ _ _) = _
  rw [mapTransfer, parallelSeries_zero, constantCoeff_X, constantCoeff_C]
  ext s t
  exact congrArg Matrix.trace (regular_row g N s t)

def tangent (g z : ℂ) : Op Spin (Fin 2) := fun s t =>
  coeff 1 ((weights (C g) (parallelSeries g z) X).matrix (s 0,s 1) (t 0,t 1))

private theorem vertex_first (g z : ℂ) (s t : Spin) :
    (vertex (C g) (parallelSeries g z) X s t).map (coeff 1) =
      fun a b => tangent g z ![a,s] ![b,t] := rfl

private theorem vertex_zero (g z : ℂ) (s t : Spin) :
    (vertex (C g) (parallelSeries g z) X s t).map constantCoeff = XXX.vertex 0 s t := by
  rw [← regular_vertex g]
  ext i j
  simp [vertex, weights, Weights.matrix, apply_ite constantCoeff, parallelSeries_zero]

private theorem row_product {K : Type*} [CommRing K] (g A B : K) (N : ℕ) (s t : Fin N → Spin) :
    row g A B N s t = (List.ofFn fun i => vertex g A B (s i) (t i)).prod := by
  induction N with
  | zero => simp [row]
  | succ N ih => rw [row, List.ofFn_succ, List.prod_cons, ih]; rfl

theorem transferCoeff_one (g z : ℂ) {N : ℕ} (size : 2 ≤ N) :
    transferCoeff g z N 1 = Chain.translationSum .periodic size (tangent g z * XXX.swap 0 1) *
      XXX.transfer N 0 := by
  have marked : transferCoeff g z N 1 = ∑ i : Fin N, XXZAxialField.markedTrace i (tangent g z) := by
    ext s t
    let V (i : Fin N) := vertex (C g) (parallelSeries g z) X (s i) (t i)
    have jet := first_product (fun i => matrixSeries (V i))
    have push (L : List (Matrix Spin Spin Series)) :
        (L.map matrixSeries).prod = matrixSeries L.prod := (map_list_prod _ _).symm
    have tensor : (List.ofFn fun i => matrixSeries (V i)).prod = matrixSeries (List.ofFn V).prod := by
      exact (congrArg List.prod (List.map_ofFn (g := matrixSeries) (f := V))).symm.trans (push _)
    rw [tensor, coeff_matrixSeries] at jet
    have twist (j : Fin N) :
        constantCoeff (matrixSeries (V j)) = XXX.vertex 0 (s j) (t j) := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_matrixSeries, coeff_zero_eq_constantCoeff]
      exact vertex_zero g z _ _
    simp only [twist, coeff_matrixSeries, V, vertex_first] at jet
    have eq := congrArg Matrix.trace jet
    change coeff 1 (row (C g) (parallelSeries g z) X N s t).trace = _
    rw [row_product, AddMonoidHom.map_trace]
    simpa only [Matrix.trace_sum, XXZAxialField.markedTrace, Matrix.sum_apply] using eq
  rw [marked]
  simp_rw [XXZAxialField.markedTrace_eq size]
  rw [← Finset.sum_mul]
  congr 1
  exact (finRotate N).symm.sum_comp (fun j => Op.embed (Chain.shift j size) (tangent g z * XXX.swap 0 1))

theorem density_tangent (p : Parameters) (x y t : ℝ) (shape : p.J = Matrix.diagonal ![x, y, t])
    (g z : ℂ) (pair : ((x : ℂ) + y) * g = x - y) (axial : ((x : ℂ) + y) * z = 2 * t) :
    bondDensity p = ((x : ℂ) + y) • (tangent g z * XXX.swap 0 1) - (t : ℂ) • 1 := by
  ext s u
  have vec (v : Fin 2 → Spin) : ∃ a b, v = ![a,b] := by
    refine ⟨v 0, v 1, funext fun i => ?_⟩
    fin_cases i <;> rfl
  obtain ⟨a,b,rfl⟩ := vec s
  obtain ⟨c,d,rfl⟩ := vec u
  rw [← XXZAxialField.checkedGate_eq_mul_swap]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [bondDensity, shape, Matrix.diagonal, axis, Fin.sum_univ_three, PauliString.toOp,
      Pauli.matrix, Fin.prod_univ_two, Matrix.one_apply, XXZAxialField.checkedGate, tangent, weights,
      Weights.matrix, parallelSeries_one, parallelSeries_zero, coeff_one_mul, Complex.I_mul_I,
      funext_iff, Fin.forall_fin_succ] <;> first | linear_combination -pair | linear_combination -axial

theorem hamiltonian_transferCoeff (p : Parameters) (x y t : ℝ) (shape : p.J = Matrix.diagonal ![x, y, t])
    (field : p.b = 0) (g z : ℂ) (pair : ((x : ℂ) + y) * g = x - y)
    (axial : ((x : ℂ) + y) * z = 2 * t) {N : ℕ} (size : 2 ≤ N) (n : ℕ) :
    Commute (hamiltonian .periodic p N) (transferCoeff g z N n) := by
  let T := XXX.transfer N 0
  let S := transferCoeff g z N n
  let H := Chain.translationSum .periodic size (tangent g z * XXX.swap 0 1)
  have first : transferCoeff g z N 1 = H * T := transferCoeff_one g z size
  have reg : T * T⁻¹ = 1 := by
    have pos : 0 < N := by omega
    rw [show T = XXX.transfer N 0 from rfl, XXX.transfer_zero_inv N pos, XXX.transfer_zero N pos,
      ← XXX.sitePermutation_mul]
    change XXX.sitePermutation (B := Spin) ((finRotate N)⁻¹ * finRotate N) = 1
    rw [inv_mul_cancel]
    exact Matrix.permMatrix_one (n := Fin N → Spin) (R := ℂ)
  have comm : Commute T S := by
    change Commute (XXX.transfer N 0) _
    rw [← transferCoeff_zero g z N]
    exact transferCoeff_commute g z N 0 n
  have inverse : Commute T⁻¹ S := by
    calc T⁻¹ * S = T⁻¹ * (S * T) * T⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, reg, mul_one]
         _ = S * T⁻¹ := by rw [← comm.eq, ← Matrix.mul_assoc, mul_eq_one_comm.mp reg, one_mul]
  have density : Commute H S := by
    have norm : H = transferCoeff g z N 1 * T⁻¹ := by rw [first, Matrix.mul_assoc, reg, mul_one]
    rw [norm]
    exact (transferCoeff_commute g z N 1 n).mul_left inverse
  simp only [hamiltonian, field, Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero,
    add_zero, dite_eq_left size, density_tangent p x y t shape g z pair axial, Chain.translationSum,
    Boundary.starts, Op.embed_smul, Op.embed_sub, Op.embed_one, ← Finset.smul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact (density.smul_left _).sub_left (((Commute.one_left S).smul_left N).smul_left (t : ℂ))

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
