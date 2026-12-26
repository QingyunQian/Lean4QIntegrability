module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin.OpenCommute
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.Hamiltonian
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.PhysicalCharges
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.Propagation
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.SeriesRow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! Exact cut-product factorization `S_N = tr_0(D_N) = E_0 * W_N` for the open double-row
eight-vertex transfer matrix, exact identification of the order-0 charge with the open
Hamiltonian plus a scalar, commutation with the open Hamiltonian for `b_z = 0` or `g = 0`,
and the exact open-chain locality bound `range ≤ k + 2` for both `openCharge` and `sweepLog`. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin

open Matrix PowerSeries
open Lean4QIntegrability.SpinHalfNearestNeighbor
open XYZZeroField (Spin Weights weights vertex row OpSeries embedRing place tail first
  coeff_place place_X entry coeff_entry gateVertex seriesRow cutProduct seriesRow_cut
  physicalDerivative coeff_physicalDerivative checked checked_coeff checked_regular
  checked_one gateInverse markedCurrent markedCurrent_local gateTail split_gate
  parallelSeries parallelSeries_zero parallelSeries_one tangent density_tangent
  matrixSeries coeff_matrixSeries)

noncomputable section

local notation "scons" => Fin.cons (α := fun _ => Spin)
local notation "ssnoc" => Fin.snoc (α := fun _ => Spin)

/-! ### Partial trace over site 0 and entrywise transpose on operator series -/

/-- Partial trace over site `0` of an operator series on `Fin (n + 1)`. -/
def tr0 {n : ℕ} (F : OpSeries (n + 1)) : OpSeries n :=
  mk fun k s t => ∑ a : Spin, coeff k F (scons a s) (scons a t)

@[simp] theorem coeff_tr0 {n : ℕ} (F : OpSeries (n + 1)) (k : ℕ) (s t : Fin n → Spin) :
    coeff k (tr0 F) s t = ∑ a : Spin, coeff k F (scons a s) (scons a t) :=
  congrFun (congrFun (coeff_mk k (fun j => (fun s t =>
    ∑ a : Spin, coeff j F (scons a s) (scons a t) : Op Spin (Fin n)))) s) t

theorem tr0_add {n : ℕ} (F G : OpSeries (n + 1)) : tr0 (F + G) = tr0 F + tr0 G := by
  ext k s t; simp [Finset.sum_add_distrib]

theorem tr0_smul {n : ℕ} (c : ℂ) (F : OpSeries (n + 1)) : tr0 (c • F) = c • tr0 F := by
  ext k s t
  simp only [coeff_tr0]
  simp [mul_add]

private theorem tail_mul_entry0 {n : ℕ} (Q : Op Spin (Fin n)) (F : Op Spin (Fin (n + 1)))
    (s t : Fin n → Spin) (a : Spin) :
    (Op.embed (Fin.succEmb n) Q * F) (scons a s) (scons a t) =
      ∑ u : Fin n → Spin, Q s u * F (scons a u) (scons a t) := by
  rw [Matrix.mul_apply, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Spin)).sum_comp]
  simp [Fintype.sum_prod_type, Fin.consEquiv_apply, XXZAxialField.tail_embed_apply, ite_mul]

private theorem mul_tail_entry0 {n : ℕ} (F : Op Spin (Fin (n + 1))) (Q : Op Spin (Fin n))
    (s t : Fin n → Spin) (a : Spin) :
    (F * Op.embed (Fin.succEmb n) Q) (scons a s) (scons a t) =
      ∑ u : Fin n → Spin, F (scons a s) (scons a u) * Q u t := by
  rw [Matrix.mul_apply, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Spin)).sum_comp]
  simp [Fintype.sum_prod_type, Fin.consEquiv_apply, XXZAxialField.tail_embed_apply, mul_ite]

theorem tr0_tail_mul {n : ℕ} (Q : OpSeries n) (F : OpSeries (n + 1)) :
    tr0 (tail Q * F) = Q * tr0 F := by
  ext k s t
  simp only [coeff_tr0, coeff_mul, Matrix.sum_apply, tail, coeff_place]
  conv_rhs => simp only [Matrix.mul_apply, coeff_tr0, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [tail_mul_entry0]
  exact Finset.sum_comm

theorem tr0_mul_tail {n : ℕ} (F : OpSeries (n + 1)) (Q : OpSeries n) :
    tr0 (F * tail Q) = tr0 F * Q := by
  ext k s t
  simp only [coeff_tr0, coeff_mul, Matrix.sum_apply, tail, coeff_place]
  conv_rhs => simp only [Matrix.mul_apply, coeff_tr0, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [mul_tail_entry0]
  exact Finset.sum_comm

theorem tr0_one {n : ℕ} : tr0 (1 : OpSeries (n + 1)) = C ((2 : ℂ) • (1 : Op Spin (Fin n))) := by
  ext k s t
  by_cases hk : k = 0
  · subst hk
    simp only [coeff_tr0, coeff_one, ↓reduceIte, coeff_C, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hiff (a : Spin) : scons a s = scons a t ↔ s = t := by
      constructor
      · intro h; exact congrArg Fin.tail h
      · intro h; rw [h]
    simp [hiff]
  · simp [coeff_tr0, coeff_one, hk, coeff_C]

theorem tr0_tail {n : ℕ} (Q : OpSeries n) :
    tr0 (tail Q) = C ((2 : ℂ) • (1 : Op Spin (Fin n))) * Q := by
  rw [← mul_one (tail Q), tr0_tail_mul, tr0_one]
  ext k
  rw [coeff_mul_C, coeff_C_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

theorem tr0_deriv {n : ℕ} (F : OpSeries (n + 1)) :
    tr0 (physicalDerivative F) = physicalDerivative (tr0 F) := by
  ext k s t
  simp [coeff_tr0, coeff_physicalDerivative, Matrix.smul_apply]

/-- Entrywise matrix transpose lifted coefficientwise to operator series. -/
def transposeOpSeries {n : ℕ} (F : OpSeries n) : OpSeries n :=
  mk fun k => (coeff k F).transpose

@[simp] theorem coeff_transposeOpSeries {n : ℕ} (F : OpSeries n) (k : ℕ) :
    coeff k (transposeOpSeries F) = (coeff k F).transpose := coeff_mk _ _

theorem transposeOpSeries_one {n : ℕ} : transposeOpSeries (1 : OpSeries n) = 1 := by
  ext k s t
  by_cases hk : k = 0 <;> simp [coeff_one, hk, Matrix.one_apply, eq_comm]

theorem transposeOpSeries_mul {n : ℕ} (F G : OpSeries n) :
    transposeOpSeries (F * G) = transposeOpSeries G * transposeOpSeries F := by
  ext k s t
  simp only [coeff_transposeOpSeries, coeff_mul, Matrix.transpose_sum,
    Matrix.transpose_mul, Matrix.sum_apply]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  rfl

theorem transposeOpSeries_place {m n : ℕ} (e : Fin m ↪ Fin n) (F : OpSeries m) :
    transposeOpSeries (place e F) = place e (transposeOpSeries F) := by
  ext k s t
  simp only [coeff_transposeOpSeries, coeff_place, Matrix.transpose_apply, Op.embed_apply]
  congr 1
  exact propext (forall₂_congr fun _ _ => eq_comm)

theorem checked_transpose (g z : ℂ) :
    transposeOpSeries (checked g z) = checked g z := by
  ext k s t
  simp only [coeff_transposeOpSeries, Matrix.transpose_apply]
  have vec (v : Fin 2 → Spin) : ∃ a b, v = ![a, b] := by
    refine ⟨v 0, v 1, funext fun i => ?_⟩
    fin_cases i <;> rfl
  obtain ⟨a, b, rfl⟩ := vec s
  obtain ⟨c, d, rfl⟩ := vec t
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [checked_coeff, weights, Weights.matrix]

theorem checked_mul_inverse (g z : ℂ) : checked g z * gateInverse g z = 1 :=
  PowerSeries.mul_invOfUnit _ _ (checked_regular g z)

theorem inverse_mul_checked (g z : ℂ) : gateInverse g z * checked g z = 1 :=
  PowerSeries.invOfUnit_mul _ _ (checked_regular g z)

theorem gateInverse_regular (g z : ℂ) : constantCoeff (gateInverse g z) = 1 := by
  simp [gateInverse]

private theorem gate_checked_eq (g z : ℂ) (s t : Spin) :
    gateVertex (checked g z) s t = vertex (C g) (parallelSeries g z) X s t := by
  ext i j k
  simp [gateVertex, vertex]

/-! ### Cut-product double-sweep factorization `S_N = tr_0(W_{N+1}) = E_0 * W_N` -/

/-- Forward row of `N` checked eight-vertex gates on `Fin (N + 1)` (`0` = auxiliary). -/
def cutChain (g z : ℂ) (N : ℕ) : OpSeries (N + 1) :=
  cutProduct N (fun _ => checked g z)

/-- Pure physical double sweep `G_{0,1} ... G_{N-1,N} G_{N-1,N} ... G_{0,1}` on `Fin (N + 1)`. -/
def doubleSweep (g z : ℂ) (N : ℕ) : OpSeries (N + 1) :=
  cutChain g z N * transposeOpSeries (cutChain g z N)

@[simp] theorem doubleSweep_zero (g z : ℂ) : doubleSweep g z 0 = 1 := by
  simp [doubleSweep, cutChain, cutProduct, transposeOpSeries_one]

theorem doubleSweep_succ (g z : ℂ) (N : ℕ) :
    doubleSweep g z (N + 1) =
      first N (checked g z) * tail (doubleSweep g z N) * first N (checked g z) := by
  have hcut : cutChain g z (N + 1) = first N (checked g z) * tail (cutChain g z N) := rfl
  simp only [doubleSweep, hcut, transposeOpSeries_mul, transposeOpSeries_place,
    checked_transpose, map_mul, mul_assoc]

theorem doubleSweep_regular (g z : ℂ) (N : ℕ) :
    constantCoeff (doubleSweep g z N) = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [doubleSweep_succ, map_mul, map_mul]
    have hf : constantCoeff (first N (checked g z)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, coeff_zero_eq_constantCoeff_apply,
        checked_regular, Op.embed_one]
    have ht : constantCoeff (tail (doubleSweep g z N)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, coeff_zero_eq_constantCoeff_apply,
        ih, Op.embed_one]
    simp [hf, ht]

/-- Formal inverse of `doubleSweep g z N`. -/
def doubleSweepInv (g z : ℂ) (N : ℕ) : OpSeries (N + 1) :=
  invOfUnit (doubleSweep g z N) 1

theorem doubleSweep_mul_inv (g z : ℂ) (N : ℕ) :
    doubleSweep g z N * doubleSweepInv g z N = 1 :=
  mul_invOfUnit _ _ (doubleSweep_regular g z N)

theorem doubleSweep_inv_mul (g z : ℂ) (N : ℕ) :
    doubleSweepInv g z N * doubleSweep g z N = 1 :=
  invOfUnit_mul _ _ (doubleSweep_regular g z N)

theorem doubleSweepInv_succ (g z : ℂ) (N : ℕ) :
    doubleSweepInv g z (N + 1) =
      first N (gateInverse g z) * tail (doubleSweepInv g z N) * first N (gateInverse g z) := by
  have hmul : doubleSweep g z (N + 1) *
      (first N (gateInverse g z) * tail (doubleSweepInv g z N) * first N (gateInverse g z)) = 1 := by
    rw [doubleSweep_succ]
    calc (first N (checked g z) * tail (doubleSweep g z N) * first N (checked g z)) *
          (first N (gateInverse g z) * tail (doubleSweepInv g z N) * first N (gateInverse g z))
        = first N (checked g z) * tail (doubleSweep g z N) *
            (first N (checked g z) * first N (gateInverse g z)) *
            tail (doubleSweepInv g z N) * first N (gateInverse g z) := by
            simp only [mul_assoc]
      _ = first N (checked g z) *
            (tail (doubleSweep g z N) * tail (doubleSweepInv g z N)) *
            first N (gateInverse g z) := by
            rw [← map_mul, checked_mul_inverse, map_one, mul_one]
            simp only [mul_assoc]
      _ = 1 := by
            rw [← map_mul, doubleSweep_mul_inv, map_one, mul_one,
              ← map_mul, checked_mul_inverse, map_one]
  calc doubleSweepInv g z (N + 1)
      = doubleSweepInv g z (N + 1) * (doubleSweep g z (N + 1) *
          (first N (gateInverse g z) * tail (doubleSweepInv g z N) * first N (gateInverse g z))) := by
          rw [hmul, mul_one]
    _ = first N (gateInverse g z) * tail (doubleSweepInv g z N) * first N (gateInverse g z) := by
          rw [← mul_assoc, doubleSweep_inv_mul, one_mul]

/-- Exact factorization of the open double-row transfer matrix as the auxiliary trace
of the `(N + 1)`-site double sweep. -/
theorem openTransferSeries_eq_tr0_doubleSweep (g z : ℂ) (N : ℕ) :
    openTransferSeries g z N = tr0 (doubleSweep g z N) := by
  have hprod (m : ℕ) (s t : Fin m → Spin) :
      seriesRow (fun _ : Fin m => checked g z) s t =
        zrow (C g) (parallelSeries g z) X m s t := by
    induction m with
    | zero => simp [seriesRow, zrow, XYZZeroField.row]
    | succ m ih =>
      rw [zrow, XYZZeroField.row]
      have h := ih (Fin.tail s) (Fin.tail t)
      simpa only [seriesRow, List.ofFn_succ, List.prod_cons, gate_checked_eq, Fin.tail] using
        congrArg (vertex (C g) (parallelSeries g z) X (s 0) (t 0) * ·) h
  ext k s t
  simp only [openTransferSeries, coeff_matrixSeries, Matrix.map_apply, coeff_tr0]
  have haux (a : Spin) :
      doubleAux (C g) (parallelSeries g z) X N s t a a =
        entry (doubleSweep g z N) (scons a s) (scons a t) := by
    ext r
    simp only [doubleAux, Matrix.sum_apply, Matrix.mul_apply, rowRev, Matrix.transpose_apply,
      coeff_entry, doubleSweep, coeff_mul, coeff_transposeOpSeries]
    have hrow (u v : Fin N → Spin) (x y : Spin) :
        zrow (C g) (parallelSeries g z) X N u v x y =
          entry (cutChain g z N) (scons x u) (ssnoc v y) := by
      rw [← hprod N u v]
      exact seriesRow_cut (fun _ => checked g z) u v x y
    simp_rw [hrow]
    change coeff r (∑ m : Fin N → Spin, ∑ b : Spin,
        entry (cutChain g z N) (scons a s) (ssnoc m b) *
          entry (cutChain g z N) (scons a t) (ssnoc m b)) = _
    rw [map_sum]
    simp_rw [map_sum, coeff_mul, coeff_entry]
    conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    symm
    rw [← (Fin.snocEquiv (fun _ : Fin (N + 1) => Spin)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    rfl
  have htr : openTransfer (C g) (parallelSeries g z) X N s t =
      ∑ a : Spin, entry (doubleSweep g z N) (scons a s) (scons a t) := by
    change (∑ a : Spin, doubleAux (C g) (parallelSeries g z) X N s t a a) = _
    exact Finset.sum_congr rfl fun a _ => haux a
  simpa only [map_sum, coeff_entry] using congrArg (coeff k) htr

/-- The boundary factor `E_0` satisfying `S_{n+1} = E_0 * W_{n+1}`. -/
def borderSeries (g z : ℂ) (n : ℕ) : OpSeries (n + 1) :=
  tr0 (first n (checked g z) * tail (doubleSweep g z n) *
    first n (checked g z) * tail (doubleSweepInv g z n))

theorem borderSeries_regular (g z : ℂ) (n : ℕ) :
    constantCoeff (borderSeries g z n) = (2 : ℂ) • (1 : Op Spin (Fin (n + 1))) := by
  have hf : constantCoeff (first n (checked g z)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, coeff_zero_eq_constantCoeff_apply,
      checked_regular, Op.embed_one]
  have hd : constantCoeff (tail (doubleSweep g z n)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, coeff_zero_eq_constantCoeff_apply,
      doubleSweep_regular, Op.embed_one]
  have hdi : constantCoeff (tail (doubleSweepInv g z n)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, coeff_zero_eq_constantCoeff_apply,
      show constantCoeff (doubleSweepInv g z n) = 1 by simp [doubleSweepInv], Op.embed_one]
  have hprod : coeff 0 (first n (checked g z) * tail (doubleSweep g z n) *
      first n (checked g z) * tail (doubleSweepInv g z n)) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, map_mul, hf, hd, hdi]
    simp
  rw [← coeff_zero_eq_constantCoeff_apply]
  ext s t
  simp only [borderSeries, coeff_tr0, hprod]
  have h0 : coeff 0 (tr0 (1 : OpSeries (n + 2))) s t =
      ∑ a : Spin, (1 : Op Spin (Fin (n + 2))) (scons a s) (scons a t) := by
    simp [coeff_tr0, coeff_one]
  rw [← h0, tr0_one, coeff_C, ite_eq_left rfl]

def borderInv (g z : ℂ) (n : ℕ) : OpSeries (n + 1) :=
  invOfUnit (borderSeries g z n) (twoUnit (n + 1))

theorem border_mul_inv (g z : ℂ) (n : ℕ) :
    borderSeries g z n * borderInv g z n = 1 :=
  mul_invOfUnit _ _ (borderSeries_regular g z n)

theorem border_inv_mul (g z : ℂ) (n : ℕ) :
    borderInv g z n * borderSeries g z n = 1 :=
  invOfUnit_mul _ _ (borderSeries_regular g z n)

/-- Exact factorization `S_{n+1} = E_0 * W_{n+1}` separating the left auxiliary boundary. -/
theorem openTransferSeries_eq_border_mul_doubleSweep (g z : ℂ) (n : ℕ) :
    openTransferSeries g z (n + 1) = borderSeries g z n * doubleSweep g z n := by
  rw [openTransferSeries_eq_tr0_doubleSweep, doubleSweep_succ, borderSeries, ← tr0_mul_tail,
    mul_assoc (first n (checked g z) * tail (doubleSweep g z n) * first n (checked g z)),
    ← map_mul, doubleSweep_inv_mul, map_one, mul_one]

/-- Logarithmic derivative of the pure physical double sweep `W_{n+1}`. -/
def sweepLog (g z : ℂ) (n : ℕ) : OpSeries (n + 1) :=
  physicalDerivative (doubleSweep g z n) * doubleSweepInv g z n

/-- Leibniz rule for the formal operator derivative `physicalDerivative`. -/
theorem physicalDerivative_mul {n : ℕ} (F G : OpSeries n) :
    physicalDerivative (F * G) = physicalDerivative F * G + F * physicalDerivative G := by
  ext k s t
  have hl : coeff k (physicalDerivative (F * G)) s t =
      coeff k (derivative (R := ℂ) (∑ u : Fin n → Spin, entry F s u * entry G u t)) := by
    have h : (∑ u : Fin n → Spin, entry F s u * entry G u t) = entry (F * G) s t := by
      ext r
      simp only [map_sum, coeff_mul, coeff_entry, Matrix.sum_apply, Matrix.mul_apply]
      exact Finset.sum_comm
    rw [h, ← XYZZeroField.entry_derivative, coeff_entry]
  rw [hl, map_sum, map_sum]
  simp_rw [Derivation.leibniz, smul_eq_mul, map_add]
  rw [Finset.sum_add_distrib, Matrix.add_apply, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [coeff_mul, Matrix.sum_apply]
    trans (∑ u : Fin n → Spin, ∑ c ∈ Finset.antidiagonal k,
        coeff c.1 (physicalDerivative F) s u * coeff c.2 G u t)
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_comm, coeff_mul]
      simp_rw [← XYZZeroField.entry_derivative, coeff_entry]
    · simp_rw [Matrix.mul_apply]
      exact Finset.sum_comm
  · rw [coeff_mul, Matrix.sum_apply]
    trans (∑ u : Fin n → Spin, ∑ c ∈ Finset.antidiagonal k,
        coeff c.1 F s u * coeff c.2 (physicalDerivative G) u t)
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [coeff_mul]
      simp_rw [← XYZZeroField.entry_derivative, coeff_entry]
    · simp_rw [Matrix.mul_apply]
      exact Finset.sum_comm

theorem openLogSeries_eq_border_add_sweep (g z : ℂ) (n : ℕ) :
    openLogSeries g z (n + 1) =
      physicalDerivative (borderSeries g z n) * borderInv g z n +
        borderSeries g z n * sweepLog g z n * borderInv g z n := by
  have hinv : openTransferInv g z (n + 1) = doubleSweepInv g z n * borderInv g z n := by
    have hmul : openTransferSeries g z (n + 1) * (doubleSweepInv g z n * borderInv g z n) = 1 := by
      rw [openTransferSeries_eq_border_mul_doubleSweep, mul_assoc,
        ← mul_assoc (doubleSweep g z n), doubleSweep_mul_inv, one_mul, border_mul_inv]
    calc openTransferInv g z (n + 1)
        = openTransferInv g z (n + 1) *
            (openTransferSeries g z (n + 1) * (doubleSweepInv g z n * borderInv g z n)) := by
            rw [hmul, mul_one]
      _ = doubleSweepInv g z n * borderInv g z n := by
            rw [← mul_assoc, openTransfer_inv_mul, one_mul]
  rw [openLogSeries, hinv, openTransferSeries_eq_border_mul_doubleSweep,
    physicalDerivative_mul, add_mul]
  congr 1
  · rw [mul_assoc, ← mul_assoc (doubleSweep g z n), doubleSweep_mul_inv, one_mul]
  · simp only [sweepLog, mul_assoc]

/-! ### Order-0 charge and commutation with the open Hamiltonian -/

private theorem coeff_one_doubleSweep (g z : ℂ) (N : ℕ) :
    coeff 1 (doubleSweep g z N) =
      (2 : ℂ) • ∑ j : Fin N, Op.embed (XXZAxialField.cutBond j) (coeff 1 (checked g z)) := by
  induction N with
  | zero => simp [coeff_one]
  | succ N ih =>
    have hf0 : coeff 0 (first N (checked g z)) = 1 := by
      rw [coeff_place, coeff_zero_eq_constantCoeff_apply, checked_regular, Op.embed_one]
    have hf1 : coeff 1 (first N (checked g z)) =
        Op.embed (XXZAxialField.cutBond (0 : Fin (N + 1))) (coeff 1 (checked g z)) := by
      rw [coeff_place]
    have ht0 : coeff 0 (tail (doubleSweep g z N)) = 1 := by
      rw [coeff_place, coeff_zero_eq_constantCoeff_apply, doubleSweep_regular, Op.embed_one]
    have ht1 : coeff 1 (tail (doubleSweep g z N)) =
        Op.embed (Fin.succEmb (N + 1)) (coeff 1 (doubleSweep g z N)) := coeff_place _ _ _
    have hmul1 {m : ℕ} (P Q : OpSeries m) :
        coeff 1 (P * Q) = coeff 0 P * coeff 1 Q + coeff 1 P * coeff 0 Q := by
      rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl]
      simp
    rw [doubleSweep_succ, hmul1, hmul1,
      show coeff 0 (first N (checked g z) * tail (doubleSweep g z N)) = 1 by
        rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
          ← coeff_zero_eq_constantCoeff_apply, hf0, ht0, one_mul]]
    rw [hf0, hf1, ht0, ht1, ih]
    simp only [one_mul, mul_one, Op.embed_smul,
      show Op.embed (Fin.succEmb (N + 1)) (∑ j : Fin N, Op.embed (XXZAxialField.cutBond j) (coeff 1 (checked g z))) =
        ∑ j : Fin N, Op.embed (Fin.succEmb (N + 1)) (Op.embed (XXZAxialField.cutBond j) (coeff 1 (checked g z))) from
        map_sum (embedRing (Fin.succEmb (N + 1))) _ _,
      Fin.sum_univ_succ, smul_add]
    have hbond (j : Fin N) :
        Op.embed (Fin.succEmb (N + 1)) (Op.embed (XXZAxialField.cutBond j) (coeff 1 (checked g z))) =
          Op.embed (XXZAxialField.cutBond j.succ) (coeff 1 (checked g z)) := by
      rw [Op.embed_embed]
      congr 1
      apply Function.Embedding.ext
      intro i
      fin_cases i <;> rfl
    simp_rw [hbond]
    module

private theorem tr0_first_checked_one (g z : ℂ) (n : ℕ) :
    coeff 0 (tr0 (first n (C (coeff 1 (checked g z))))) =
      z • (1 : Op Spin (Fin (n + 1))) := by
  have h1 : coeff 1 (checked g z) =
      ((1 + g) / 2) • PauliWord.matrix (![.X, .X] : PauliWord 2) +
      ((1 - g) / 2) • PauliWord.matrix (![.Y, .Y] : PauliWord 2) +
      (z / 2) • PauliWord.matrix (![.Z, .Z] : PauliWord 2) +
      (z / 2) • (1 : Op Spin (Fin 2)) := by
    ext s t
    have vec (v : Fin 2 → Spin) : ∃ a b, v = ![a, b] := by
      refine ⟨v 0, v 1, funext fun i => ?_⟩
      fin_cases i <;> rfl
    obtain ⟨a, b, rfl⟩ := vec s
    obtain ⟨c, d, rfl⟩ := vec t
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [checked_coeff, weights, Weights.matrix, parallelSeries_one, coeff_one_mul,
        parallelSeries_zero, PauliWord.matrix, PauliString.toOp, Pauli.matrix,
        Fin.prod_univ_two, Matrix.one_apply, funext_iff, Fin.forall_fin_succ] <;> ring
  ext s t
  simp only [coeff_tr0, coeff_place, coeff_C, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [h1]
  simp only [Op.embed_add, Op.embed_smul, Op.embed_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hvan (P : Pauli) (hP : P ≠ .I) (hdiag : (P.matrix 0 0 + P.matrix 1 1 = 0)) :
      ∑ a : Spin, Op.embed (XXZAxialField.cutBond (0 : Fin (n + 1)))
        (PauliWord.matrix (![P, P] : PauliWord 2)) (scons a s) (scons a t) = 0 := by
    have hval (a : Spin) :
        Op.embed (XXZAxialField.cutBond (0 : Fin (n + 1)))
          (PauliWord.matrix (![P, P] : PauliWord 2)) (scons a s) (scons a t) =
        if (∀ j : Fin n, s j.succ = t j.succ) then
          P.matrix a a * P.matrix (s 0) (t 0)
        else 0 := by
      rw [Op.embed_apply]
      by_cases hj : ∀ j : Fin n, s j.succ = t j.succ
      · rw [ite_eq_left hj, ite_eq_left (by
          intro i hi
          cases i using Fin.cases with
          | zero => exact absurd rfl (hi 0)
          | succ j =>
            cases j using Fin.cases with
            | zero => exact absurd rfl (hi 1)
            | succ k => exact hj k)]
        simp [PauliWord.matrix, PauliString.toOp, Op.tensor_apply,
          Fin.prod_univ_two, XXZAxialField.cutBond]
      · rw [ite_eq_right hj, ite_eq_right (by
          intro h; exact hj fun k => h k.succ.succ (by
            intro m; fin_cases m <;> simp [XXZAxialField.cutBond, Fin.ext_iff]))]
    simp_rw [hval]
    split_ifs
    · rw [Fin.sum_univ_two]
      have : P.matrix 0 0 * P.matrix (s 0) (t 0) + P.matrix 1 1 * P.matrix (s 0) (t 0) =
          (P.matrix 0 0 + P.matrix 1 1) * P.matrix (s 0) (t 0) := by ring
      rw [this, hdiag, zero_mul]
    · simp
  rw [hvan .X (by decide) (by simp [Pauli.matrix]),
    hvan .Y (by decide) (by simp [Pauli.matrix]),
    hvan .Z (by decide) (by simp [Pauli.matrix])]
  simp only [mul_zero, zero_add]
  have hiff (a : Spin) : scons a s = scons a t ↔ s = t := by
    constructor
    · intro h; exact congrArg Fin.tail h
    · intro h; rw [h]
  simp only [hiff, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Fintype.card Spin = 2 by decide]
  split_ifs <;> ring

/-- The order-0 open-chain charge is the open Hamiltonian plus a scalar multiple of the identity. -/
theorem openCharge_zero (g z : ℂ) {N : ℕ} (hN : 2 ≤ N) :
    openCharge g z N 0 =
      z • (1 : Op Spin (Fin N)) + (2 : ℂ) • Chain.translationSum .openFree hN (coeff 1 (checked g z)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hinv0 : coeff 0 (openTransferInv g z (n + 1)) = (1 / 2 : ℂ) • 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    simp [openTransferInv, twoUnit]
  rw [openCharge, openLogSeries, coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} from rfl]
  simp only [Finset.sum_singleton, coeff_physicalDerivative, hinv0,
    mul_smul_comm, mul_one, openTransferSeries_eq_tr0_doubleSweep]
  have hcoeff1 : coeff 1 (tr0 (doubleSweep g z (n + 1))) =
      (2 : ℂ) • (z • (1 : Op Spin (Fin (n + 1))) +
        (2 : ℂ) • Chain.translationSum .openFree hN (coeff 1 (checked g z))) := by
    ext s t
    simp only [coeff_tr0, coeff_one_doubleSweep, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.add_apply, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    rw [Fin.sum_univ_succ]
    congr 1
    · have h := congrFun (congrFun (tr0_first_checked_one g z n) s) t
      simpa [coeff_tr0, coeff_place, coeff_C] using h
    · simp only [Chain.translationSum, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_nbij (fun j : Fin n => (⟨j.val, by omega⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_
      · intro j _; simp [Boundary.starts]
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        simp [Boundary.starts] at hj
        exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _
        have hbond : XXZAxialField.cutBond j.succ =
            (Chain.shift (⟨j.val, by omega⟩ : Fin (n + 1)) hN).trans (Fin.succEmb (n + 1)) := by
          apply Function.Embedding.ext
          intro i
          fin_cases i <;>
            (apply Fin.ext
             simp [XXZAxialField.cutBond, Chain.shift, Chain.offset,
               Nat.mod_eq_of_lt (by omega : j.val < n + 1),
               Nat.mod_eq_of_lt (by omega : j.val + 1 < n + 1)])
        rw [hbond, ← Op.embed_embed]
        simp only [XXZAxialField.tail_embed_apply, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          show Fintype.card Spin = 2 by decide, Nat.cast_ofNat]
  rw [hcoeff1]
  simp only [zero_add, one_smul, smul_smul]
  norm_num

/-- Commutation of every open-chain charge with the diagonal open Hamiltonian when either
the axial field vanishes (`b_z = 0`) or the model is six-vertex (`g = 0`). -/
theorem openCharge_commute_hamiltonian (p : Parameters) (x y t bz : ℝ)
    (hJ : p.J = Matrix.diagonal ![x, y, t]) (hb : p.b = ![0, 0, bz])
    (g z : ℝ) (hpair : (x + y) * g = x - y) (haxial : (x + y) * z = 2 * t)
    (generic : (g : ℂ) ^ 2 ≠ 1) (hcond : bz = 0 ∨ g = 0)
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    Commute (hamiltonian .openFree p N) (openCharge (g : ℂ) (z : ℂ) N k) := by
  have hpairC : ((x : ℂ) + y) * g = x - y := by exact_mod_cast hpair
  have haxialC : ((x : ℂ) + y) * z = 2 * t := by exact_mod_cast haxial
  have hbond : bondDensity p =
      ((x : ℂ) + y) • coeff 1 (checked (g : ℂ) (z : ℂ)) - (t : ℂ) • 1 := by
    rw [checked_one]
    exact density_tangent p x y t hJ g z hpairC haxialC
  have hexch : Chain.translationSum .openFree hN (bondDensity p) =
      (((x : ℂ) + y) / 2) • openCharge (g : ℂ) (z : ℂ) N 0 -
        ((((x : ℂ) + y) / 2) * z + ((N - 1 : ℕ) : ℂ) * t) • 1 := by
    rw [openCharge_zero (g : ℂ) (z : ℂ) hN, hbond]
    simp only [Chain.translationSum, Op.embed_sub, Op.embed_smul, Op.embed_one,
      Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    have hcard : (Boundary.starts .openFree N 2).card = N - 1 := by
      let f : Fin (N - 1) → Fin N := fun j => ⟨j.val, by omega⟩
      have heq : Boundary.starts .openFree N 2 = Finset.image f Finset.univ := by
        ext j
        simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj => ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩,
          fun ⟨i, hi⟩ => by have := i.isLt; subst hi; dsimp [f]; omega⟩
      rw [heq, Finset.card_image_of_injective Finset.univ
          (fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)),
        Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    module
  have hham : hamiltonian .openFree p N =
      Chain.translationSum .openFree hN (bondDensity p) +
        (bz : ℂ) • ∑ j : Fin N, Op.site (Pauli.matrix .Z) j := by
    have hb0 : (![(0 : ℝ), 0, bz] : Fin 3 → ℝ) 0 = 0 := rfl
    have hb1 : (![(0 : ℝ), 0, bz] : Fin 3 → ℝ) 1 = 0 := rfl
    have hb2 : (![(0 : ℝ), 0, bz] : Fin 3 → ℝ) 2 = bz := rfl
    simp only [hamiltonian, hb, dite_eq_left hN, Fin.sum_univ_three, hb0, hb1, hb2,
      Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, zero_add,
      show axis 2 = Pauli.Z from rfl, Finset.smul_sum]
  rw [hham, hexch]
  have hc_exch : Commute
      ((((x : ℂ) + y) / 2) • openCharge (g : ℂ) (z : ℂ) N 0 -
        ((((x : ℂ) + y) / 2) * z + ((N - 1 : ℕ) : ℂ) * t) • 1)
      (openCharge (g : ℂ) (z : ℂ) N k) :=
    ((openCharge_commute (g : ℂ) (z : ℂ) generic N 0 k).smul_left _).sub_left
      ((Commute.one_left _).smul_left _)
  rcases hcond with hbz | hg0
  · subst hbz
    simpa using hc_exch
  · subst hg0
    simpa using hc_exch.add_left ((openCharge_commute_totalZ (z : ℂ) N k).smul_left (bz : ℂ))

/-! ### Right-extension factorization and exact open-chain locality -/

/-- The right-extension operator `M_n = G_0 ... G_{n-1} G_n^2 G_{n-1}⁻¹ ... G_0⁻¹`. -/
def rightStep (g z : ℂ) (n : ℕ) : OpSeries (n + 2) :=
  markedCurrent (checked g z) (gateInverse g z) (checked g z * checked g z) n

/-- The inverse right-extension operator `M_n⁻¹`. -/
def rightStepInv (g z : ℂ) (n : ℕ) : OpSeries (n + 2) :=
  markedCurrent (checked g z) (gateInverse g z) (gateInverse g z * gateInverse g z) n

theorem rightStep_mul_inv (g z : ℂ) (n : ℕ) :
    rightStep g z n * rightStepInv g z n = 1 := by
  induction n with
  | zero =>
    simp only [rightStep, rightStepInv, markedCurrent]
    calc (checked g z * checked g z) * (gateInverse g z * gateInverse g z)
        = checked g z * (checked g z * gateInverse g z) * gateInverse g z := by
            simp only [mul_assoc]
      _ = 1 := by rw [checked_mul_inverse, mul_one, checked_mul_inverse]
  | succ n ih =>
    let A := markedCurrent (checked g z) (gateInverse g z) (checked g z * checked g z) n
    let B := markedCurrent (checked g z) (gateInverse g z) (gateInverse g z * gateInverse g z) n
    change (first (n + 1) (checked g z) * tail A * first (n + 1) (gateInverse g z)) *
        (first (n + 1) (checked g z) * tail B * first (n + 1) (gateInverse g z)) = 1
    have hih : A * B = 1 := ih
    calc (first (n + 1) (checked g z) * tail A * first (n + 1) (gateInverse g z)) *
          (first (n + 1) (checked g z) * tail B * first (n + 1) (gateInverse g z))
        = first (n + 1) (checked g z) * tail A *
            (first (n + 1) (gateInverse g z) * first (n + 1) (checked g z)) *
            tail B * first (n + 1) (gateInverse g z) := by
            simp only [mul_assoc]
      _ = first (n + 1) (checked g z) * tail (A * B) * first (n + 1) (gateInverse g z) := by
            rw [← map_mul, inverse_mul_checked, map_one, mul_one, map_mul]
            simp only [mul_assoc]
      _ = 1 := by
            rw [hih, map_one, mul_one, ← map_mul, checked_mul_inverse, map_one]

theorem rightStep_inv_mul (g z : ℂ) (n : ℕ) :
    rightStepInv g z n * rightStep g z n = 1 := by
  induction n with
  | zero =>
    simp only [rightStep, rightStepInv, markedCurrent]
    calc (gateInverse g z * gateInverse g z) * (checked g z * checked g z)
        = gateInverse g z * (gateInverse g z * checked g z) * checked g z := by
            simp only [mul_assoc]
      _ = 1 := by rw [inverse_mul_checked, mul_one, inverse_mul_checked]
  | succ n ih =>
    let A := markedCurrent (checked g z) (gateInverse g z) (gateInverse g z * gateInverse g z) n
    let B := markedCurrent (checked g z) (gateInverse g z) (checked g z * checked g z) n
    change (first (n + 1) (checked g z) * tail A * first (n + 1) (gateInverse g z)) *
        (first (n + 1) (checked g z) * tail B * first (n + 1) (gateInverse g z)) = 1
    have hih : A * B = 1 := ih
    calc (first (n + 1) (checked g z) * tail A * first (n + 1) (gateInverse g z)) *
          (first (n + 1) (checked g z) * tail B * first (n + 1) (gateInverse g z))
        = first (n + 1) (checked g z) * tail A *
            (first (n + 1) (gateInverse g z) * first (n + 1) (checked g z)) *
            tail B * first (n + 1) (gateInverse g z) := by
            simp only [mul_assoc]
      _ = first (n + 1) (checked g z) * tail (A * B) * first (n + 1) (gateInverse g z) := by
            rw [← map_mul, inverse_mul_checked, map_one, mul_one, map_mul]
            simp only [mul_assoc]
      _ = 1 := by
            rw [hih, map_one, mul_one, ← map_mul, checked_mul_inverse, map_one]

/-- Tight locality form of `rightStep`: `rightStep = 1 + X * rightStepTail`. -/
def rightStepTail (g z : ℂ) (n : ℕ) : OpSeries (n + 2) :=
  markedCurrent (checked g z) (gateInverse g z) (gateTail (checked g z * checked g z)) n

/-- Tight locality form of `rightStepInv`: `rightStepInv = 1 + X * rightStepInvTail`. -/
def rightStepInvTail (g z : ℂ) (n : ℕ) : OpSeries (n + 2) :=
  markedCurrent (checked g z) (gateInverse g z) (gateTail (gateInverse g z * gateInverse g z)) n

theorem rightStep_eq_one_add_X (g z : ℂ) (n : ℕ) :
    rightStep g z n = 1 + X * rightStepTail g z n := by
  induction n with
  | zero =>
    simp only [rightStep, rightStepTail, markedCurrent]
    apply split_gate
    rw [map_mul, checked_regular, one_mul]
  | succ n ih =>
    simp only [rightStep, rightStepTail, markedCurrent] at ih ⊢
    rw [ih, map_add, map_one, map_mul, place_X, mul_add, add_mul, mul_one,
      ← map_mul, checked_mul_inverse, map_one]
    congr 1
    rw [← mul_assoc (first (n + 1) (checked g z)),
      (PowerSeries.commute_X (first (n + 1) (checked g z))).eq]
    simp only [mul_assoc]

theorem rightStepInv_eq_one_add_X (g z : ℂ) (n : ℕ) :
    rightStepInv g z n = 1 + X * rightStepInvTail g z n := by
  induction n with
  | zero =>
    simp only [rightStepInv, rightStepInvTail, markedCurrent]
    apply split_gate
    rw [map_mul, gateInverse_regular, one_mul]
  | succ n ih =>
    simp only [rightStepInv, rightStepInvTail, markedCurrent] at ih ⊢
    rw [ih, map_add, map_one, map_mul, place_X, mul_add, add_mul, mul_one,
      ← map_mul, checked_mul_inverse, map_one]
    congr 1
    rw [← mul_assoc (first (n + 1) (checked g z)),
      (PowerSeries.commute_X (first (n + 1) (checked g z))).eq]
    simp only [mul_assoc]

private theorem rightStep_coeff_suffix (g z : ℂ) {n r : ℕ} (hr : r ≤ n + 1) :
    ∃ B : Op Spin (Fin (r + 1)),
      coeff r (rightStep g z n) = Op.embed (XYZZeroField.suffix (by omega : r + 1 ≤ n + 2)) B := by
  cases r with
  | zero =>
    refine ⟨1, ?_⟩
    rw [rightStep_eq_one_add_X, map_add, coeff_one, ite_eq_left rfl,
      show coeff 0 (X * rightStepTail g z n) = 0 by rw [coeff_zero_eq_constantCoeff_apply]; simp,
      add_zero, Op.embed_one]
  | succ r =>
    refine ⟨coeff r (rightStepTail g z r), ?_⟩
    rw [rightStep_eq_one_add_X, map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero r), zero_add,
      coeff_succ_X_mul, rightStepTail,
      markedCurrent_local (checked g z) (gateInverse g z) _ (checked_regular g z)
        (checked_mul_inverse g z) (by omega)]
    rfl

private theorem rightStepInv_coeff_suffix (g z : ℂ) {n r : ℕ} (hr : r ≤ n + 1) :
    ∃ B : Op Spin (Fin (r + 1)),
      coeff r (rightStepInv g z n) = Op.embed (XYZZeroField.suffix (by omega : r + 1 ≤ n + 2)) B := by
  cases r with
  | zero =>
    refine ⟨1, ?_⟩
    rw [rightStepInv_eq_one_add_X, map_add, coeff_one, ite_eq_left rfl,
      show coeff 0 (X * rightStepInvTail g z n) = 0 by rw [coeff_zero_eq_constantCoeff_apply]; simp,
      add_zero, Op.embed_one]
  | succ r =>
    refine ⟨coeff r (rightStepInvTail g z r), ?_⟩
    rw [rightStepInv_eq_one_add_X, map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero r), zero_add,
      coeff_succ_X_mul, rightStepInvTail,
      markedCurrent_local (checked g z) (gateInverse g z) _ (checked_regular g z)
        (checked_mul_inverse g z) (by omega)]
    rfl

private theorem rightStep_coeff_tail (g z : ℂ) {n r : ℕ} (hr : r ≤ n + 1) :
    coeff r (rightStep g z (n + 1)) = Op.embed (Fin.succEmb (n + 2)) (coeff r (rightStep g z n)) := by
  cases r with
  | zero =>
    rw [rightStep_eq_one_add_X, rightStep_eq_one_add_X]
    simp [Op.embed_one]
  | succ r =>
    rw [rightStep_eq_one_add_X, rightStep_eq_one_add_X, map_add, map_add, coeff_one, coeff_one,
      ite_eq_right (Nat.succ_ne_zero r), ite_eq_right (Nat.succ_ne_zero r), zero_add, zero_add,
      coeff_succ_X_mul, coeff_succ_X_mul, rightStepTail, rightStepTail,
      markedCurrent_local _ _ _ (checked_regular g z) (checked_mul_inverse g z) (by omega : r ≤ n + 1),
      markedCurrent_local _ _ _ (checked_regular g z) (checked_mul_inverse g z) (by omega : r ≤ n),
      Op.embed_embed]
    congr 1
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    change i.val + (n + 1 + 2 - (r + 2)) = i.val + (n + 2 - (r + 2)) + 1
    omega

private theorem first_place_castSucc {m : ℕ} (G : OpSeries 2) :
    place (Fin.castSuccEmb (n := m + 2)) (first m G) = first (m + 1) G := by
  ext k s t
  simp only [coeff_place, Op.embed_embed]
  congr 1
  apply Function.Embedding.ext
  intro i
  fin_cases i <;> rfl

private theorem tail_place_castSucc {m : ℕ} (F : OpSeries (m + 1)) :
    place (Fin.castSuccEmb (n := m + 2)) (tail F) =
      tail (place (Fin.castSuccEmb (n := m + 1)) F) := by
  ext k s t
  simp only [coeff_place, Op.embed_embed]
  rfl

/-- Exact recursive factorization when adding one spin on the right end of the chain. -/
theorem doubleSweep_right_step (g z : ℂ) (n : ℕ) :
    doubleSweep g z (n + 1) =
      rightStep g z n * place (Fin.castSuccEmb (n := n + 1)) (doubleSweep g z n) := by
  induction n with
  | zero =>
    rw [doubleSweep_succ, doubleSweep_zero, map_one, mul_one, map_one, mul_one]
    rfl
  | succ n ih =>
    rw [doubleSweep_succ, ih, map_mul, mul_assoc, mul_assoc]
    have hstep :
        first (n + 1) (checked g z) *
          (tail (rightStep g z n) *
            (tail (place (Fin.castSuccEmb (n := n + 1)) (doubleSweep g z n)) *
              first (n + 1) (checked g z))) =
        rightStep g z (n + 1) *
          (first (n + 1) (checked g z) *
            tail (place (Fin.castSuccEmb (n := n + 1)) (doubleSweep g z n)) *
            first (n + 1) (checked g z)) := by
      simp only [rightStep, markedCurrent, mul_assoc]
      rw [← mul_assoc (first (n + 1) (gateInverse g z)) (first (n + 1) (checked g z)),
        ← map_mul, inverse_mul_checked, map_one, one_mul]
    rw [hstep]
    congr 1
    rw [← ih, doubleSweep_succ, map_mul, map_mul, first_place_castSucc, tail_place_castSucc]

private theorem openTransfer_right_step_coeff (g z : ℂ) {n r : ℕ} (hr : r ≤ n + 1) :
    coeff r (openTransferSeries g z (n + 2)) =
      coeff r (rightStep g z n * place (Fin.castSuccEmb (n := n + 1)) (openTransferSeries g z (n + 1))) := by
  rw [openTransferSeries_eq_tr0_doubleSweep, doubleSweep_right_step g z (n + 1)]
  ext s t
  simp only [openTransferSeries_eq_tr0_doubleSweep]
  simp only [coeff_tr0, coeff_mul, Matrix.sum_apply, coeff_place]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_sum := Finset.mem_antidiagonal.mp hp
  have hM := rightStep_coeff_tail g z (n := n) (r := p.1) (by omega)
  rw [hM]
  simp_rw [tail_mul_entry0]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [Op.embed_apply]
  have hval (a : Spin) :
      (if ∀ i : Fin (n + 3), (∀ b : Fin (n + 2), Fin.castSuccEmb b ≠ i) →
          scons a u i = scons a t i then
        coeff p.2 (doubleSweep g z (n + 1))
          (scons a u ∘ ⇑(Fin.castSuccEmb (n := n + 2)))
          (scons a t ∘ ⇑(Fin.castSuccEmb (n := n + 2)))
      else 0) =
      (if ∀ i : Fin (n + 2), (∀ b : Fin (n + 1), Fin.castSuccEmb b ≠ i) →
          u i = t i then
        coeff p.2 (doubleSweep g z (n + 1))
          (scons a (u ∘ ⇑(Fin.castSuccEmb (n := n + 1))))
          (scons a (t ∘ ⇑(Fin.castSuccEmb (n := n + 1))))
      else 0) := by
    have hcond :
        (∀ i : Fin (n + 3), (∀ b : Fin (n + 2), Fin.castSuccEmb b ≠ i) →
          scons a u i = scons a t i) ↔
        (∀ i : Fin (n + 2), (∀ b : Fin (n + 1), Fin.castSuccEmb b ≠ i) →
          u i = t i) := by
      constructor
      · intro h i hi
        have hli : i = Fin.last (n + 1) := Fin.ext (by
          by_contra hne
          exact hi ⟨i.val, by have := i.isLt; simp only [Fin.val_last] at hne; omega⟩ rfl)
        subst hli
        exact h (Fin.last (n + 2)) (fun m hm => by
          have hmv := congrArg Fin.val hm
          simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at hmv
          have := m.isLt; omega)
      · intro h i hi
        have hli : i = Fin.last (n + 2) := Fin.ext (by
          by_contra hne
          exact hi ⟨i.val, by have := i.isLt; simp only [Fin.val_last] at hne; omega⟩ rfl)
        subst hli
        exact h (Fin.last (n + 1)) (fun m hm => by
          have hmv := congrArg Fin.val hm
          simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at hmv
          have := m.isLt; omega)
    have hcomp (v : Fin (n + 2) → Spin) :
        scons a v ∘ ⇑(Fin.castSuccEmb (n := n + 2)) = scons a (v ∘ ⇑(Fin.castSuccEmb (n := n + 1))) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [hcomp u, hcomp t]
    exact if_congr hcond rfl rfl
  trans ∑ a : Spin,
      if ∀ i : Fin (n + 2), (∀ b : Fin (n + 1), Fin.castSuccEmb b ≠ i) → u i = t i then
        coeff p.2 (doubleSweep g z (n + 1))
          (scons a (u ∘ ⇑(Fin.castSuccEmb (n := n + 1))))
          (scons a (t ∘ ⇑(Fin.castSuccEmb (n := n + 1))))
      else 0
  · exact Finset.sum_congr rfl fun a _ => by convert hval a
  · split_ifs
    · rw [coeff_tr0]
    · simp

/-- Every operator on `Fin N` belongs to `Chain.rangeLE Spin .openFree N k` whenever `N ≤ k`. -/
theorem mem_openRangeLE_of_le {N k : ℕ} (hle : N ≤ k) (A : Op Spin (Fin N)) :
    A ∈ Chain.rangeLE Spin .openFree N k := by
  have hfull : A ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix N)) := by
    rw [PauliWord.span_all]; exact Submodule.mem_top
  induction hfull using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨w, rfl⟩ := hM
    by_cases hN : N = 0
    · subst hN
      have : w.matrix = 1 := by
        ext s t; simp [PauliWord.matrix, PauliString.toOp, Matrix.one_apply, Subsingleton.elim s t]
      rw [this]; exact Chain.one_mem_rangeLE
    · let e : Fin N ↪ Fin N := Function.Embedding.refl (Fin N)
      have hshift : Chain.shift (⟨0, by omega⟩ : Fin N) (le_refl N) = e := by
        apply Function.Embedding.ext; intro i
        simp [Chain.shift, Chain.offset, e, Nat.mod_eq_of_lt i.isLt]
      have : w.matrix = Op.embed (Chain.shift (⟨0, by omega⟩ : Fin N) (le_refl N)) w.matrix := by
        rw [hshift]
        ext s t; simp [Op.embed_apply, e]; rfl
      rw [this]
      exact Chain.embed_shift_mem_rangeLE (le_refl N) hle (by simp [Boundary.starts]) _
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => exact Submodule.smul_mem _ _ ha

/-- Any operator embedded in a suffix of length `m ≤ k` belongs to `rangeLE .openFree N k`. -/
theorem embed_suffix_mem_openRangeLE {N m k : ℕ} (hm : m ≤ N) (hmk : m ≤ k)
    (B : Op Spin (Fin m)) :
    Op.embed (XYZZeroField.suffix hm) B ∈ Chain.rangeLE Spin .openFree N k := by
  by_cases h0 : m = 0
  · subst h0
    have hB : B = (B Fin.elim0 Fin.elim0) • (1 : Op Spin (Fin 0)) := by
      ext s t; simp [Subsingleton.elim s Fin.elim0, Subsingleton.elim t Fin.elim0]
    rw [hB, Op.embed_smul, Op.embed_one]
    exact Submodule.smul_mem _ _ Chain.one_mem_rangeLE
  · have hpos : 0 < N := by omega
    have hshift : XYZZeroField.suffix hm =
        Chain.shift (⟨N - m, by omega⟩ : Fin N) hm := by
      apply Function.Embedding.ext; intro i
      apply Fin.ext
      change i.val + (N - m) = ((N - m) + i.val) % N
      rw [add_comm, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    rw [hshift]
    exact Chain.embed_shift_mem_rangeLE hm hmk (by simp [Boundary.starts]; omega) B

/-- Embedding under `Fin.castSuccEmb` preserves `Chain.rangeLE .openFree`. -/
theorem embed_castSucc_mem_openRangeLE {N k : ℕ} {A : Op Spin (Fin N)}
    (hA : A ∈ Chain.rangeLE Spin .openFree N k) :
    Op.embed (Fin.castSuccEmb (n := N)) A ∈ Chain.rangeLE Spin .openFree (N + 1) k := by
  induction hA using Submodule.span_induction with
  | mem M hM =>
    rcases hM with rfl | ⟨m, hmN, hmk, j, hj, B, rfl⟩
    · rw [Op.embed_one]; exact Chain.one_mem_rangeLE
    · simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Op.embed_embed]
      have hshift : (Chain.shift j hmN).trans (Fin.castSuccEmb (n := N)) =
          Chain.shift (⟨j.val, by omega⟩ : Fin (N + 1)) (by omega : m ≤ N + 1) := by
        apply Function.Embedding.ext; intro i
        apply Fin.ext
        change (j.val + i.val) % N = (j.val + i.val) % (N + 1)
        rw [Nat.mod_eq_of_lt (by have := i.isLt; omega),
          Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      rw [hshift]
      exact Chain.embed_shift_mem_rangeLE (by omega) hmk (by simp [Boundary.starts]; omega) B
  | zero => simp
  | add _ _ _ _ ha hb => rw [Op.embed_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [Op.embed_smul]; exact Submodule.smul_mem _ _ ha

/-- General right-extension locality step: if `F` has logarithmic-derivative range `≤ d + 2`
for all `d ≤ k` on `Fin (n + 2)`, then `rightStep (n + 1) * castSucc F` has logarithmic-derivative
range `≤ k + 2` on `Fin (n + 3)`. -/
private theorem log_rightStep_mem_rangeLE (g z : ℂ) {n k : ℕ}
    (F : OpSeries (n + 2)) (Finv : OpSeries (n + 2)) (hF1 : F * Finv = 1) (_hF2 : Finv * F = 1)
    (hloc : ∀ d ≤ k, coeff d (physicalDerivative F * Finv) ∈ Chain.rangeLE Spin .openFree (n + 2) (d + 2))
    (hroom : k ≤ n) :
    coeff k (physicalDerivative (rightStep g z (n + 1) * place (Fin.castSuccEmb (n := n + 2)) F) *
        (place (Fin.castSuccEmb (n := n + 2)) Finv * rightStepInv g z (n + 1))) ∈
      Chain.rangeLE Spin .openFree (n + 3) (k + 2) := by
  let M := rightStep g z (n + 1)
  let Minv := rightStepInv g z (n + 1)
  let e := Fin.castSuccEmb (n := n + 2)
  have hd_place : physicalDerivative (place e F) = place e (physicalDerivative F) := by
    ext r s t
    simp only [coeff_physicalDerivative, coeff_place]
    exact congrFun (congrFun (map_nsmul (XYZZeroField.embedRing e) (r + 1) (coeff (r + 1) F)).symm s) t
  have hlog :
      physicalDerivative (M * place e F) * (place e Finv * Minv) =
        physicalDerivative M * Minv +
          M * place e (physicalDerivative F * Finv) * Minv := by
    rw [physicalDerivative_mul, add_mul, hd_place]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [mul_assoc (physicalDerivative M), ← mul_assoc (place e F), ← map_mul, hF1, map_one, one_mul]
    · simp only [map_mul, mul_assoc]
  rw [hlog, map_add]
  refine Submodule.add_mem _ ?_ ?_
  · rw [coeff_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    rw [coeff_physicalDerivative]
    obtain ⟨B1, hB1⟩ := rightStep_coeff_suffix g z (n := n + 1) (r := p.1 + 1) (by omega)
    obtain ⟨B2, hB2⟩ := rightStepInv_coeff_suffix g z (n := n + 1) (r := p.2) (by omega)
    have hlift1 : Op.embed (XYZZeroField.suffix (by omega : p.1 + 2 ≤ n + 3)) B1 =
        Op.embed (XYZZeroField.suffix (by omega : k + 2 ≤ n + 3))
          (Op.embed (XYZZeroField.suffix (by omega : p.1 + 2 ≤ k + 2)) B1) := by
      rw [Op.embed_embed]; congr 1; apply Function.Embedding.ext; intro i; apply Fin.ext
      change i.val + (n + 3 - (p.1 + 2)) = i.val + (k + 2 - (p.1 + 2)) + (n + 3 - (k + 2))
      omega
    have hlift2 : Op.embed (XYZZeroField.suffix (by omega : p.2 + 1 ≤ n + 3)) B2 =
        Op.embed (XYZZeroField.suffix (by omega : k + 2 ≤ n + 3))
          (Op.embed (XYZZeroField.suffix (by omega : p.2 + 1 ≤ k + 2)) B2) := by
      rw [Op.embed_embed]; congr 1; apply Function.Embedding.ext; intro i; apply Fin.ext
      change i.val + (n + 3 - (p.2 + 1)) = i.val + (k + 2 - (p.2 + 1)) + (n + 3 - (k + 2))
      omega
    have hprod : Op.embed (XYZZeroField.suffix (by omega : p.1 + 2 ≤ n + 3)) B1 *
        Op.embed (XYZZeroField.suffix (by omega : p.2 + 1 ≤ n + 3)) B2 ∈
        Chain.rangeLE Spin .openFree (n + 3) (k + 2) := by
      rw [hlift1, hlift2, ← Op.embed_mul]
      exact embed_suffix_mem_openRangeLE (by omega) le_rfl _
    have hM1 : coeff (p.1 + 1) M = Op.embed (XYZZeroField.suffix (by omega : p.1 + 2 ≤ n + 3)) B1 := hB1
    have hM2 : coeff p.2 Minv = Op.embed (XYZZeroField.suffix (by omega : p.2 + 1 ≤ n + 3)) B2 := hB2
    rw [hM1, hM2, smul_mul_assoc]
    exact nsmul_mem hprod _
  · -- Term 2: `coeff k (M * place e L * Minv)`
    have hconj_term (d : ℕ) (hd : d ≤ k) (A : Op Spin (Fin (n + 2)))
        (hA : A ∈ Chain.rangeLE Spin .openFree (n + 2) (d + 2)) :
        coeff (k - d) (M * C (Op.embed e A) * Minv) ∈
          Chain.rangeLE Spin .openFree (n + 3) (k + 2) := by
      induction hA using Submodule.span_induction with
      | zero => simp [Op.embed_zero]
      | add X Y _ _ hX hY =>
        rw [Op.embed_add, map_add, mul_add, add_mul, map_add]
        exact Submodule.add_mem _ hX hY
      | smul c X _ hX =>
        have hC_smul : C (c • Op.embed e X) = c • C (Op.embed e X) := by
          ext r i j; by_cases hr : r = 0 <;> simp [coeff_C, hr]
        have hcoeff_smul (Q : OpSeries (n + 3)) : coeff (k - d) (c • Q) = c • coeff (k - d) Q := by
          ext i j; simp [Matrix.smul_apply]
        rw [Op.embed_smul, hC_smul, mul_smul_comm, smul_mul_assoc, hcoeff_smul]
        exact Submodule.smul_mem _ c hX
      | mem X hX =>
        rcases hX with rfl | ⟨m, hmN, hmd, j, hj, B, rfl⟩
        · rw [Op.embed_one, map_one, mul_one, rightStep_mul_inv]
          by_cases hkd : k - d = 0
          · simp only [coeff_one, hkd, ↓reduceIte]; exact Chain.one_mem_rangeLE
          · simp [coeff_one, hkd]
        · simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_cases hkd : k - d = 0
          · rw [hkd, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
              show constantCoeff M = 1 by dsimp only [M]; rw [rightStep_eq_one_add_X]; simp,
              show constantCoeff Minv = 1 by dsimp only [Minv]; rw [rightStepInv_eq_one_add_X]; simp,
              one_mul, mul_one, constantCoeff_C]
            exact Chain.rangeLE_mono (by omega) (embed_castSucc_mem_openRangeLE
              (Chain.embed_shift_mem_rangeLE hmN hmd (by simp [Boundary.starts]; omega) B))
          · by_cases hfar : j.val + m + (k - d) ≤ n + 2
            · -- Disjoint support: `M` and `Minv` commute with `Op.embed e (Op.embed (shift j hmN) B)` at all orders `≤ k - d`
              have hdisj (r : ℕ) (hr : r ≤ k - d) :
                  Commute (coeff r M) (Op.embed e (Op.embed (Chain.shift j hmN) B)) ∧
                  Commute (coeff r Minv) (Op.embed e (Op.embed (Chain.shift j hmN) B)) := by
                obtain ⟨B1, hB1⟩ := rightStep_coeff_suffix g z (n := n + 1) (r := r) (by omega)
                obtain ⟨B2, hB2⟩ := rightStepInv_coeff_suffix g z (n := n + 1) (r := r) (by omega)
                have hd1 : ∀ a : Fin (r + 1), ∀ b : Fin m,
                    (XYZZeroField.suffix (by omega : r + 1 ≤ n + 3) a) ≠
                      ((Chain.shift j hmN).trans e) b := by
                  intro a b eq
                  have hv : a.val + (n + 3 - (r + 1)) = (j.val + b.val) % (n + 2) :=
                    congrArg Fin.val eq
                  rw [Nat.mod_eq_of_lt (by have := b.isLt; omega)] at hv
                  have hb := b.isLt
                  omega
                rw [hB1, hB2, Op.embed_embed]
                exact ⟨XXZ.NoHigherLocalCharges.ZeroField.commute_embed_of_disjoint _ _ hd1 _ _,
                  XXZ.NoHigherLocalCharges.ZeroField.commute_embed_of_disjoint _ _ hd1 _ _⟩
              have hzero : coeff (k - d) (M * C (Op.embed e (Op.embed (Chain.shift j hmN) B)) * Minv) = 0 := by
                let A0 := Op.embed e (Op.embed (Chain.shift j hmN) B)
                have hmove : coeff (k - d) (M * C A0 * Minv) = coeff (k - d) (M * Minv * C A0) := by
                  simp only [coeff_mul, Finset.sum_mul]
                  calc ∑ p ∈ Finset.antidiagonal (k - d),
                        ∑ q ∈ Finset.antidiagonal p.1, coeff q.1 M * coeff q.2 (C A0) * coeff p.2 Minv
                      = ∑ p ∈ Finset.antidiagonal (k - d), coeff p.1 M * A0 * coeff p.2 Minv := by
                        refine Finset.sum_congr rfl fun p _ => ?_
                        rw [Finset.sum_eq_single (p.1, 0)]
                        · simp [coeff_C]
                        · intro q hq hne; have := Finset.mem_antidiagonal.mp hq
                          simp [coeff_C, show q.2 ≠ 0 from fun h0 => hne (Prod.ext (by omega) h0)]
                        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero p.1)) h
                    _ = ∑ p ∈ Finset.antidiagonal (k - d), coeff p.1 M * coeff p.2 Minv * A0 := by
                        refine Finset.sum_congr rfl fun p hp => ?_
                        have := Finset.mem_antidiagonal.mp hp
                        rw [mul_assoc, (hdisj p.2 (by omega)).2.symm.eq, ← mul_assoc]
                    _ = ∑ p ∈ Finset.antidiagonal (k - d),
                        ∑ q ∈ Finset.antidiagonal p.1, coeff q.1 M * coeff q.2 Minv * coeff p.2 (C A0) := by
                        symm
                        rw [Finset.sum_eq_single (k - d, 0)]
                        · simp [coeff_C]
                        · intro p hp hne; have := Finset.mem_antidiagonal.mp hp
                          simp [coeff_C, show p.2 ≠ 0 from fun h0 => hne (Prod.ext (by omega) h0)]
                        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero (k - d))) h
                rw [hmove, rightStep_mul_inv, one_mul, coeff_C, ite_eq_right hkd]
              rw [hzero]
              exact Submodule.zero_mem _
            · -- Close to right boundary: `j ≥ n + 3 - (k + 2)` so everything sits in `suffix (k + 2)`
              have hj_lo : n + 3 - (k + 2) ≤ j.val := by omega
              rw [coeff_mul]
              refine Submodule.sum_mem _ fun p hp => ?_
              have hp_sum := Finset.mem_antidiagonal.mp hp
              rw [coeff_mul]
              simp only [Finset.sum_mul]
              refine Submodule.sum_mem _ fun q hq => ?_
              have hq_sum := Finset.mem_antidiagonal.mp hq
              by_cases hq2 : q.2 = 0
              · rw [hq2, coeff_C, ite_eq_left rfl]
                obtain ⟨B1, hB1⟩ := rightStep_coeff_suffix g z (n := n + 1) (r := q.1) (by omega)
                obtain ⟨B2, hB2⟩ := rightStepInv_coeff_suffix g z (n := n + 1) (r := p.2) (by omega)
                have hl1 : Op.embed (XYZZeroField.suffix (by omega : q.1 + 1 ≤ n + 3)) B1 =
                    Op.embed (XYZZeroField.suffix (by omega : k + 2 ≤ n + 3))
                      (Op.embed (XYZZeroField.suffix (by omega : q.1 + 1 ≤ k + 2)) B1) := by
                  rw [Op.embed_embed]; congr 1; apply Function.Embedding.ext; intro i; apply Fin.ext
                  change i.val + (n + 3 - (q.1 + 1)) = i.val + (k + 2 - (q.1 + 1)) + (n + 3 - (k + 2))
                  omega
                have hl2 : Op.embed (XYZZeroField.suffix (by omega : p.2 + 1 ≤ n + 3)) B2 =
                    Op.embed (XYZZeroField.suffix (by omega : k + 2 ≤ n + 3))
                      (Op.embed (XYZZeroField.suffix (by omega : p.2 + 1 ≤ k + 2)) B2) := by
                  rw [Op.embed_embed]; congr 1; apply Function.Embedding.ext; intro i; apply Fin.ext
                  change i.val + (n + 3 - (p.2 + 1)) = i.val + (k + 2 - (p.2 + 1)) + (n + 3 - (k + 2))
                  omega
                let eA : Fin m ↪ Fin (k + 2) :=
                  { toFun := fun i => ⟨j.val - (n + 3 - (k + 2)) + i.val, by have := i.isLt; omega⟩
                    inj' := fun a b eq => Fin.ext (by
                      have := congrArg Fin.val eq; dsimp at this; omega) }
                have hlA : Op.embed e (Op.embed (Chain.shift j hmN) B) =
                    Op.embed (XYZZeroField.suffix (by omega : k + 2 ≤ n + 3)) (Op.embed eA B) := by
                  rw [Op.embed_embed, Op.embed_embed]; congr 1; apply Function.Embedding.ext; intro i
                  apply Fin.ext
                  change (j.val + i.val) % (n + 2) = (j.val - (n + 3 - (k + 2)) + i.val) + (n + 3 - (k + 2))
                  rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
                  omega
                rw [show coeff q.1 M = Op.embed (XYZZeroField.suffix (by omega : q.1 + 1 ≤ n + 3)) B1 from hB1,
                  show coeff p.2 Minv = Op.embed (XYZZeroField.suffix (by omega : p.2 + 1 ≤ n + 3)) B2 from hB2,
                  hl1, hl2, hlA, ← Op.embed_mul, ← Op.embed_mul]
                exact embed_suffix_mem_openRangeLE (by omega) le_rfl _
              · simp [coeff_C, hq2]
    -- Expand `coeff k (M * place e L * Minv)` as sum over `d ≤ k`
    let L := physicalDerivative F * Finv
    have hexp : coeff k (M * place e L * Minv) =
        ∑ d ∈ Finset.range (k + 1), coeff (k - d) (M * C (Op.embed e (coeff d L)) * Minv) := by
      have hterm (A B C' : OpSeries (n + 3)) (m : ℕ) :
          coeff m (A * B * C') =
            ∑ d ∈ Finset.range (m + 1), coeff (m - d) (A * C (coeff d B) * C') := by
        simp only [coeff_mul, coeff_C, mul_ite, mul_zero]
        calc ∑ p ∈ Finset.antidiagonal m,
              (∑ q ∈ Finset.antidiagonal p.1, coeff q.1 A * coeff q.2 B) * coeff p.2 C'
            = ∑ p ∈ Finset.antidiagonal m,
                ∑ q ∈ Finset.antidiagonal p.1, coeff q.1 A * coeff q.2 B * coeff p.2 C' := by
                simp only [Finset.sum_mul]
          _ = ∑ d ∈ Finset.range (m + 1),
                ∑ p ∈ Finset.antidiagonal (m - d),
                  coeff p.1 A * coeff d B * coeff p.2 C' := by
                rw [Finset.sum_sigma', Finset.sum_sigma']
                refine Finset.sum_nbij
                  (fun x => ⟨x.2.2, (x.2.1, x.1.2)⟩) ?_ ?_ ?_ ?_
                · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx
                  simp only [Finset.mem_sigma, Finset.mem_antidiagonal,
                    Finset.mem_range] at hx ⊢
                  omega
                · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx ⟨⟨p1', p2'⟩, ⟨q1', q2'⟩⟩ hy heq
                  simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
                  simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
                  obtain ⟨rfl, rfl, rfl⟩ := heq
                  have hp1 : p1 = p1' := by omega
                  subst hp1; rfl
                · rintro ⟨d, ⟨a, c⟩⟩ hy
                  simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal,
                    Finset.mem_range] at hy
                  refine ⟨⟨(a + d, c), (a, d)⟩, ?_, rfl⟩
                  simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal]
                  exact ⟨by omega, trivial⟩
                · rintro _ _; rfl
          _ = ∑ d ∈ Finset.range (m + 1),
                ∑ p ∈ Finset.antidiagonal (m - d),
                  (∑ q ∈ Finset.antidiagonal p.1,
                    if q.2 = 0 then coeff q.1 A * coeff d B else 0) * coeff p.2 C' := by
                refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_eq_single (p.1, 0)]
                · simp
                · intro q hq hne
                  have := Finset.mem_antidiagonal.mp hq
                  have hq2 : q.2 ≠ 0 := fun h0 => hne (Prod.ext (by omega) h0)
                  simp [hq2]
                · intro h; simp at h
      simpa only [coeff_place] using hterm M (place e L) Minv k
    rw [hexp]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdk : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    exact hconj_term d hdk (coeff d L) (hloc d hdk)

/-- Exact open-chain locality bound for `sweepLog`: at every order `k` and size `n + 1`,
`coeff k (sweepLog g z n)` lies in `Chain.rangeLE Spin .openFree (n + 1) (k + 2)`. -/
theorem sweepLog_mem_rangeLE (g z : ℂ) (n k : ℕ) :
    coeff k (sweepLog g z n) ∈ Chain.rangeLE Spin .openFree (n + 1) (k + 2) := by
  induction n generalizing k with
  | zero => exact mem_openRangeLE_of_le (by omega) _
  | succ n ih =>
    by_cases hsmall : n + 2 ≤ k + 2
    · exact mem_openRangeLE_of_le hsmall _
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hroom : k ≤ m := by omega
      have h := log_rightStep_mem_rangeLE g z (doubleSweep g z (m + 1)) (doubleSweepInv g z (m + 1))
        (doubleSweep_mul_inv g z (m + 1)) (doubleSweep_inv_mul g z (m + 1))
        (fun d _ => ih d) hroom
      have hinv : doubleSweepInv g z (m + 2) =
          place (Fin.castSuccEmb (n := m + 2)) (doubleSweepInv g z (m + 1)) * rightStepInv g z (m + 1) := by
        have hmul : doubleSweep g z (m + 2) *
            (place (Fin.castSuccEmb (n := m + 2)) (doubleSweepInv g z (m + 1)) * rightStepInv g z (m + 1)) = 1 := by
          rw [doubleSweep_right_step g z (m + 1), mul_assoc,
            ← mul_assoc (place _ _), ← map_mul, doubleSweep_mul_inv, map_one, one_mul,
            rightStep_mul_inv]
        calc doubleSweepInv g z (m + 2)
            = doubleSweepInv g z (m + 2) * (doubleSweep g z (m + 2) * _) := by rw [hmul, mul_one]
          _ = _ := by rw [← mul_assoc, doubleSweep_inv_mul, one_mul]
      simpa only [sweepLog, doubleSweep_right_step g z (m + 1), hinv] using h

/-- Exact open-chain locality bound for `openCharge`: at every order `k` and size `N`,
`openCharge g z N k` lies in `Chain.rangeLE Spin .openFree N (k + 2)`. -/
theorem openCharge_mem_rangeLE (g z : ℂ) (N k : ℕ) :
    openCharge g z N k ∈ Chain.rangeLE Spin .openFree N (k + 2) := by
  induction N generalizing k with
  | zero => exact mem_openRangeLE_of_le (by omega) _
  | succ N ih =>
    by_cases hsmall : N + 1 ≤ k + 2
    · exact mem_openRangeLE_of_le hsmall _
    · obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
      have hroom : k ≤ m := by omega
      let F := openTransferSeries g z (m + 2)
      let Finv := openTransferInv g z (m + 2)
      let M := rightStep g z (m + 1)
      let Minv := rightStepInv g z (m + 1)
      let e := Fin.castSuccEmb (n := m + 2)
      let P := M * place e F
      let Pinv := place e Finv * Minv
      have hP_coeff : ∀ r ≤ k + 1, coeff r (openTransferSeries g z (m + 3)) = coeff r P :=
        fun r hr => openTransfer_right_step_coeff g z (n := m + 1) (by omega)
      have hPinv_coeff : ∀ r ≤ k + 1, coeff r (openTransferInv g z (m + 3)) = coeff r Pinv := by
        intro r hr
        induction r using Nat.strong_induction_on with
        | ind r ihr =>
          have h1 := congrArg (coeff r) (openTransfer_mul_inv g z (m + 3))
          have h2 : P * Pinv = 1 := by
            simp only [P, Pinv, mul_assoc]
            rw [← mul_assoc (place e F), ← map_mul, openTransfer_mul_inv, map_one, one_mul,
              rightStep_mul_inv]
          have h2c := congrArg (coeff r) h2
          rw [coeff_mul] at h1 h2c
          have heq := h1.trans h2c.symm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal (a := (0, r)).mpr (zero_add r)),
            ← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal (a := (0, r)).mpr (zero_add r))] at heq
          have hrest :
              ∑ p ∈ (Finset.antidiagonal r).erase (0, r),
                coeff p.1 (openTransferSeries g z (m + 3)) * coeff p.2 (openTransferInv g z (m + 3)) =
              ∑ p ∈ (Finset.antidiagonal r).erase (0, r),
                coeff p.1 P * coeff p.2 Pinv := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hne : p ≠ (0, r) := (Finset.mem_erase.mp hp).1
            have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
            have hlt : p.2 < r := by
              by_contra hge
              exact hne (Prod.ext (by omega) (by omega))
            rw [hP_coeff p.1 (by omega), ihr p.2 hlt (by omega)]
          rw [hrest, add_right_cancel_iff, hP_coeff 0 (by omega)] at heq
          have hP0 : coeff 0 P = (2 : ℂ) • 1 := by
            rw [← hP_coeff 0 (by omega), coeff_zero_eq_constantCoeff_apply, openTransferSeries_zero]
          rw [hP0, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul] at heq
          have := congrArg ((1 / 2 : ℂ) • ·) heq
          simpa [smul_smul] using this
      have hsame : openCharge g z (m + 3) k = coeff k (physicalDerivative P * Pinv) := by
        rw [openCharge, openLogSeries, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hsum := Finset.mem_antidiagonal.mp hp
        rw [coeff_physicalDerivative, coeff_physicalDerivative,
          hP_coeff (p.1 + 1) (by omega), hPinv_coeff p.2 (by omega)]
      rw [hsame]
      exact log_rightStep_mem_rangeLE g z F Finv (openTransfer_mul_inv g z (m + 2))
        (openTransfer_inv_mul g z (m + 2)) (fun d _ => ih d) hroom

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin
