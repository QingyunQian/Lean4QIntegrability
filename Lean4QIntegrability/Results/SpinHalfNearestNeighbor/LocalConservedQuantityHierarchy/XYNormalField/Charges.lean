module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Frame
import Mathlib.Tactic.FinCases

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYNormalField

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
open IsingTransverse

private abbrev SpinMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- A quarter turn about X sends Z to Y and Y to −Z. Its scalar normalization cancels
between the matrix and its inverse. -/
private noncomputable def turn : SpinMatrix := !![1, Complex.I; Complex.I, 1]
private noncomputable def turnInv : SpinMatrix := (2 : ℂ)⁻¹ • !![1, -Complex.I; -Complex.I, 1]

private theorem turn_axes :
    turn * turnInv = 1 ∧ turn * Pauli.Z.matrix * turnInv = Pauli.Y.matrix ∧
    turn * Pauli.X.matrix * turnInv = Pauli.X.matrix ∧
    turn * Pauli.Y.matrix * turnInv = -Pauli.Z.matrix := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [turn, turnInv, Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num

private theorem tensor_neg_at {n : ℕ} (a : Fin n) (w : Fin n → SpinMatrix) :
    Op.tensor (fun i => if i = a then -(w i) else w i) = - Op.tensor w := by
  ext s t
  simp only [Op.tensor_apply, Matrix.neg_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ (fun i => w i (s i) (t i)) (Finset.mem_univ a)]
  simp only [ite_true, Matrix.neg_apply, neg_mul, neg_inj]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [ite_eq_right (Finset.mem_erase.mp hi).1]

private theorem turn_density {n : ℕ} (hn : 1 ≤ n) :
    frameDensity Pauli.Y.matrix Pauli.X.matrix (-Pauli.Z.matrix) n = chargeDensity n := by
  let word (L R : SpinMatrix) (i : Fin (n + 1)) :=
    if i.val = 0 then L else if i.val = n then R else Pauli.X.matrix
  have negLast : word Pauli.Y.matrix (-Pauli.Z.matrix) =
      fun i => if i = Fin.last n then -word Pauli.Y.matrix Pauli.Z.matrix i
        else word Pauli.Y.matrix Pauli.Z.matrix i := by
    funext i
    by_cases h : i = Fin.last n
    · subst i
      simp [word, Nat.ne_of_gt hn]
    · have h' : i.val ≠ n := fun he => h (Fin.ext he)
      simp [word, h, h']
  have negFirst : word (-Pauli.Z.matrix) Pauli.Y.matrix =
      fun i => if i = 0 then -word Pauli.Z.matrix Pauli.Y.matrix i else word Pauli.Z.matrix Pauli.Y.matrix i := by
    funext i
    by_cases h : i = 0
    · simp [word, h]
    · simp [word, h]
  rw [← frameDensity_pauli]
  change Op.tensor (word Pauli.Y.matrix (-Pauli.Z.matrix)) - Op.tensor (word (-Pauli.Z.matrix) Pauli.Y.matrix) =
    Op.tensor (word Pauli.Z.matrix Pauli.Y.matrix) - Op.tensor (word Pauli.Y.matrix Pauli.Z.matrix)
  rw [negLast, negFirst, tensor_neg_at, tensor_neg_at]
  abel

private theorem turn_charge {N n : ℕ} (h : n + 1 ≤ N) (hn : 1 ≤ n) :
    conj turn turnInv (axisCharge N n h) = axisCharge N n h := by
  obtain ⟨inv, z, x, y⟩ := turn_axes
  simp only [axisCharge, Chain.translationSum, conj_sum, conj_embed inv]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← frameDensity_pauli, conj_frameDensity, z, x, y, turn_density hn, frameDensity_pauli]

private theorem turn_bond {N : ℕ} (two : 2 ≤ N) :
    conj turn turnInv (Chain.productSum .periodic N ![Pauli.Z.matrix, Pauli.Z.matrix]) =
      Chain.productSum .periodic N ![Pauli.Y.matrix, Pauli.Y.matrix] := by
  simp only [Chain.productSum, conj_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← embed_pair two, conj_embed turn_axes.1, conj_tensor, ← embed_pair two]
  congr 2
  funext i
  fin_cases i <;> exact turn_axes.2.1

private theorem hamiltonian_diagonal (Jy Jz g : ℝ) {N : ℕ} (two : 2 ≤ N) :
    hamiltonian .periodic ⟨Matrix.diagonal ![0, Jy, Jz], ![g, 0, 0]⟩ N =
      axisHamiltonian .periodic ⟨-Jz, -g, 0⟩ N +
      (Jy : ℂ) • Chain.productSum .periodic N ![Pauli.Y.matrix, Pauli.Y.matrix] := by
  have pair (a : Pauli) :
      PauliString.toOp ![a, a] = Op.tensor ![a.matrix, a.matrix] := by
    apply congrArg Op.tensor
    funext i
    fin_cases i <;> rfl
  simp [hamiltonian, two, bondDensity, Fin.sum_univ_three, Matrix.diagonal, axis,
    axisHamiltonian, Chain.productSum, Chain.translationSum, Boundary.starts, productAt_one,
    pair, Op.embed_add, Op.embed_smul, embed_pair two, Finset.sum_add_distrib, Finset.smul_sum]
  abel

/-- In principal axes the same Pauli strings commute both with the ZZ and X terms of
the transverse Ising Hamiltonian and with the YY term obtained by a quarter turn. -/
public theorem axisCharge_commute_xy {N n : ℕ} [NeZero N] (hn : 2 ≤ n) (large : n + 2 ≤ N)
    (h : n + 1 ≤ N) (Jy Jz g : ℝ) :
    Commute (hamiltonian .periodic ⟨Matrix.diagonal ![0, Jy, Jz], ![g, 0, 0]⟩ N)
      (axisCharge N n h) := by
  rw [hamiltonian_diagonal Jy Jz g (by omega)]
  apply Commute.add_left (axisCharge_commute_hamiltonian hn large h _ rfl)
  apply Commute.smul_left
  have zz := axisCharge_commute_hamiltonian hn large h ⟨-1, 0, 0⟩ rfl
  simp only [axisHamiltonian, Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_smul,
    Complex.ofReal_zero, neg_zero, zero_smul, add_zero] at zz
  have yy := commute_conj turn_axes.1 zz
  rwa [turn_bond (by omega), turn_charge h (by omega)] at yy

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYNormalField
