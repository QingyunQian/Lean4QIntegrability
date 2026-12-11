module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.PeriodicSum
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.Crossing
public import Mathlib.Algebra.Star.Subalgebra

/-! The regular eight - vertex gate and its operator - valued logarithmic
derivative on the physical cyclic spin chain. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open Matrix PowerSeries
open Lean4QIntegrability.SpinHalfNearestNeighbor
noncomputable section

def checked (g z : ℂ) : OpSeries 2 := mk (fun k s t =>
  coeff k ((weights (C g) (parallelSeries g z) X).matrix (s 0,s 1) (t 1,t 0)))

@[simp] theorem checked_coeff (g z : ℂ) (k : ℕ) (s t : Fin 2 → Spin) :
    coeff k (checked g z) s t = coeff k ((weights (C g) (parallelSeries g z) X).matrix (s 0,s 1) (t 1,t 0)) := by
  exact congrFun (congrFun (coeff_mk k (fun j => (fun s t => coeff j
    ((weights (C g) (parallelSeries g z) X).matrix (s 0,s 1) (t 1,t 0)) : Op Spin (Fin 2)))) s) t

theorem checked_regular (g z : ℂ) : constantCoeff (checked g z) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  ext s t
  have vec (v : Fin 2 → Spin) : ∃ a b, v = ![a,b] := by
    refine ⟨v 0, v 1, funext fun i => ?_⟩
    fin_cases i <;> rfl
  obtain ⟨a,b,rfl⟩ := vec s
  obtain ⟨c,d,rfl⟩ := vec t
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [checked_coeff]
  all_goals simp [weights, Weights.matrix, coeff_zero_eq_constantCoeff_apply,
      parallelSeries_zero, funext_iff, Fin.forall_fin_succ]

theorem checked_one (g z : ℂ) : coeff 1 (checked g z) = tangent g z * XXX.swap 0 1 := by
  rw [← XXZAxialField.checkedGate_eq_mul_swap]
  ext s t
  exact checked_coeff g z 1 s t

private theorem gate_checked (g z : ℂ) (s t : Spin) :
    gateVertex (checked g z) s t = vertex (C g) (parallelSeries g z) X s t := by
  ext i j k
  simp [gateVertex, vertex]

theorem uniformRow_coeff (g z : ℂ) (N k : ℕ) :
    coeff k (uniformRow (checked g z) N) = transferCoeff g z N k := by
  ext s t
  have prod (m : ℕ) (s t : Fin m → Spin) : seriesRow (fun _ => checked g z) s t =
      row (C g) (parallelSeries g z) X m s t := by
    induction m with
    | zero => simp [seriesRow, row]
    | succ m ih =>
      rw [row]
      have h := ih (Fin.tail s) (Fin.tail t)
      simpa only [seriesRow, List.ofFn_succ, List.prod_cons, gate_checked, Fin.tail] using
        congrArg (vertex (C g) (parallelSeries g z) X (s 0) (t 0) * ·) h
  have eq := close_cut (fun _ : Fin N => checked g z) s t
  rw [prod] at eq
  simpa only [coeff_entry, uniformRow, transferCoeff, transfer, Matrix.map_apply] using congrArg (coeff k) eq

theorem regular_shift (g z : ℂ) (N : ℕ) (pos : 0 < N) :
    let T := transferCoeff g z N 0
    T * T.conjTranspose = 1 := by
  rw [transferCoeff_zero, XXX.transfer_zero N pos]
  simp only [XXX.sitePermutation, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

def shiftUnit (g z : ℂ) {N : ℕ} (pos : 0 < N) : (Op Spin (Fin N))ˣ :=
  { val := transferCoeff g z N 0
    inv := (transferCoeff g z N 0).conjTranspose
    val_inv := regular_shift g z N pos
    inv_val := mul_eq_one_comm.mp (regular_shift g z N pos) }

def normalizer (g z : ℂ) {N : ℕ} (pos : 0 < N) : OpSeries N :=
  invOfUnit (uniformRow (checked g z) N) (shiftUnit g z pos)

theorem row_inverse (g z : ℂ) {N : ℕ} (pos : 0 < N) :
    uniformRow (checked g z) N * normalizer g z pos = 1 ∧ normalizer g z pos * uniformRow (checked g z) N = 1 := by
  have eq : constantCoeff (uniformRow (checked g z) N) = (shiftUnit g z pos : Op Spin (Fin N)) := by
    rw [← coeff_zero_eq_constantCoeff_apply, uniformRow_coeff]
    rfl
  exact ⟨mul_invOfUnit _ _ eq, invOfUnit_mul _ _ eq⟩

def charge (g z : ℂ) {N : ℕ} (pos : 0 < N) (k : ℕ) : Op Spin (Fin N) :=
  coeff k (physicalDerivative (uniformRow (checked g z) N) * normalizer g z pos)

def gateInverse (g z : ℂ) : OpSeries 2 := invOfUnit (checked g z) 1

def density (g z : ℂ) (k : ℕ) : Op Spin (Fin (k + 2)) :=
  coeff k (markedCurrent (checked g z) (gateInverse g z)
    (physicalDerivative (checked g z) * gateInverse g z) k)

theorem charge_eq_sum (g z : ℂ) {N k : ℕ} (size : k + 2 ≤ N) :
    charge g z (by omega : 0 < N) k = Chain.translationSum .periodic size (density g z k) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have reg := checked_regular g z
  have norm := row_inverse g z (by omega : 0 < n + 2)
  exact logarithmicDerivative_sum (checked g z) (gateInverse g z) reg
    (mul_invOfUnit _ _ reg) (invOfUnit_mul _ _ reg) (by omega) _ norm.1 norm.2

def coefficientAlgebra (g z : ℂ) (N : ℕ) : StarSubalgebra ℂ (Op Spin (Fin N)) :=
  StarAlgebra.adjoin ℂ (Set.range (transferCoeff g z N))

theorem algebra_commutative (g z : ℝ) (generic : g ^ 2 ≠ 1) (axial : z ≠ 0) (N : ℕ) :
    IsMulCommutative (coefficientAlgebra g z N) := by
  apply StarAlgebra.isMulCommutative_adjoin
  · rintro _ ⟨i,rfl⟩
    exact ⟨(transferCoeff_commute_adjoint g z generic axial N i i).symm⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact transferCoeff_commute g z N i j
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact transferCoeff_commute_adjoint g z generic axial N i j

theorem charge_mem (g z : ℂ) {N : ℕ} (pos : 0 < N) (k : ℕ) :
    charge g z pos k ∈ coefficientAlgebra g z N := by
  let A := coefficientAlgebra g z N
  let T := uniformRow (checked g z) N
  have raw (j : ℕ) : transferCoeff g z N j ∈ A :=
    StarAlgebra.subset_adjoin ℂ _ ⟨j,rfl⟩
  have memT (j : ℕ) : coeff j T ∈ A := uniformRow_coeff g z N j ▸ raw j
  have shift : ((shiftUnit g z pos)⁻¹ : (Op Spin (Fin N))ˣ).val ∈ A := A.star_mem' (raw 0)
  have inverse (j : ℕ) : coeff j (normalizer g z pos) ∈ A := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rw [normalizer, coeff_invOfUnit]
      split
      · exact shift
      · apply A.mul_mem (A.neg_mem shift)
        apply A.sum_mem
        intro a _
        split
        · exact A.mul_mem (memT _) (ih _ ‹_›)
        · exact A.zero_mem
  rw [charge, coeff_mul]
  apply A.sum_mem
  intro p _
  rw [coeff_physicalDerivative]
  exact A.mul_mem (A.toSubalgebra.toSubmodule.nsmul_mem (memT _) _) (inverse _)

theorem hamiltonian_mem (p : Parameters) (x y t : ℝ) (shape : p.J = Matrix.diagonal ![x, y, t])
    (field : p.b = 0) (g z : ℂ) (pair : ((x : ℂ) + y) * g = x - y)
    (axial : ((x : ℂ) + y) * z = 2 * t) {N : ℕ} (size : 2 ≤ N) :
    hamiltonian .periodic p N ∈ coefficientAlgebra g z N := by
  let A := coefficientAlgebra g z N
  let H := Chain.translationSum .periodic size (tangent g z * XXX.swap 0 1)
  have raw (j : ℕ) : transferCoeff g z N j ∈ A := StarAlgebra.subset_adjoin ℂ _ ⟨j,rfl⟩
  have Hmem : H ∈ A := by
    have eq : H = transferCoeff g z N 1 * (transferCoeff g z N 0).conjTranspose := by
      rw [transferCoeff_one g z size, ← transferCoeff_zero g z N, mul_assoc,
        regular_shift g z N (by omega), mul_one]
    rw [eq]
    exact A.mul_mem (raw 1) (A.star_mem' (raw 0))
  simp only [hamiltonian, field, Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero,
    add_zero, dite_eq_left size, density_tangent p x y t shape g z pair axial, Chain.translationSum,
    Boundary.starts, Op.embed_smul, Op.embed_sub, Op.embed_one, ← Finset.smul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact A.sub_mem (A.smul_mem Hmem _) (A.smul_mem (A.toSubalgebra.toSubmodule.nsmul_mem A.one_mem N) _)

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
