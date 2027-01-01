import Lean4QIntegrability.Models.AlternatingPXP.SmallStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

import Lean4QIntegrability.Models.AlternatingPXP.Conditions

import Lean4QIntegrability.Core.Blockade.Symmetry
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Model-independent vocabulary shared by elaboration and the final kernel check. -/
open Lean4QIntegrability
open Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ReviewMatrix
variable {ι : Type} [Fintype ι]

/-- A candidate trajectory starts at X and has derivative A(u) V(u) on [0,t]. -/
def trajectory (A : ℝ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) (t : ℝ)
    (V : ℝ → Matrix ι ι ℂ) : Prop :=
  V 0 = X ∧ ∀ u ∈ Icc 0 t, HasDerivWithinAt V (A u * V u) (Icc 0 t) u

/-- Endpoint by choice. To use it, establish existence and uniqueness of the endpoint. -/
noncomputable def evolve (A : ℝ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ :=
  (Classical.epsilon (trajectory A X t)) t

lemma evolve_eq {A : ℝ → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {t : ℝ}
    {V : ℝ → Matrix ι ι ℂ} (hV : trajectory A X t V)
    (unique : ∀ W, trajectory A X t W → W t = V t) :
    evolve A X t = V t :=
  unique (Classical.epsilon (trajectory A X t))
    (Classical.epsilon_spec (show ∃ W, trajectory A X t W from ⟨V, hV⟩))

end ReviewMatrix

namespace ReviewMatrix
def row1 : Blockade.Basis .periodic 6 := (⟨(![0, 1, 0, 1, 0, 1] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6)
def col1 : Blockade.Basis .periodic 6 := (⟨(![0, 0, 0, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6)
def row2 : Blockade.Basis .periodic 6 := (⟨(![0, 0, 0, 0, 0, 1] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6)
def col2 : Blockade.Basis .periodic 6 := (⟨(![0, 0, 0, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6)
def row3 : Blockade.Basis .periodic 6 := (⟨(![0, 0, 0, 1, 0, 1] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6)
def col3 : Blockade.Basis .periodic 6 := (⟨(![0, 0, 0, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6)
end ReviewMatrix
open Lean4QIntegrability Lean4QIntegrability.AlternatingPXP

namespace ReviewChecks

noncomputable def refEntry1 : Parameters → ℂ :=
  fun (p : Parameters) => let t := Real.log (p.c + p.s); let A : Blockade.Phys .periodic 6 := Blockade.evenFlips 6; let B : Blockade.Phys .periodic 6 := Blockade.oddFlips 6; let D := fun (x : ℝ) => NormedSpace.exp ((x / 2) • A) * NormedSpace.exp ((x / 2) • B); let S := fun (x : ℝ) => D x * star (D x); let U := fun (x : ℝ) => (CFC.sqrt (S x))⁻¹ * D x; let K := fun (x : ℝ) => (1 / 2 : ℝ) • (deriv U x * star (U x)); let V := ReviewMatrix.evolve K (1 : Blockade.Phys .periodic 6) t; (star V * CFC.log (S t) * V) ReviewMatrix.row1 ReviewMatrix.col1 / (t : ℂ)

noncomputable def refEntry2 : Parameters → ℂ :=
  fun (p : Parameters) => let t := Real.log (p.c + p.s); let A : Blockade.Phys .periodic 6 := Blockade.evenFlips 6; let B : Blockade.Phys .periodic 6 := Blockade.oddFlips 6; let D := fun (x : ℝ) => NormedSpace.exp ((x / 2) • A) * NormedSpace.exp ((x / 2) • B); let S := fun (x : ℝ) => D x * star (D x); let U := fun (x : ℝ) => (CFC.sqrt (S x))⁻¹ * D x; let K := fun (x : ℝ) => (1 / 2 : ℝ) • (deriv U x * star (U x)); let V := ReviewMatrix.evolve K (1 : Blockade.Phys .periodic 6) t; (star V * CFC.log (S t) * V) ReviewMatrix.row2 ReviewMatrix.col2 / (t : ℂ)

noncomputable def refEntry3 : Parameters → ℂ :=
  fun (p : Parameters) => let t := Real.log (p.c + p.s); let A : Blockade.Phys .periodic 6 := Blockade.evenFlips 6; let B : Blockade.Phys .periodic 6 := Blockade.oddFlips 6; let D := fun (x : ℝ) => NormedSpace.exp ((x / 2) • A) * NormedSpace.exp ((x / 2) • B); let S := fun (x : ℝ) => D x * star (D x); let U := fun (x : ℝ) => (CFC.sqrt (S x))⁻¹ * D x; let K := fun (x : ℝ) => (1 / 2 : ℝ) • (deriv U x * star (U x)); let V := ReviewMatrix.evolve K (1 : Blockade.Phys .periodic 6) t; (star V * CFC.log (S t) * V) ReviewMatrix.row3 ReviewMatrix.col3 / (t : ℂ)

def refSizes : ℕ → Prop :=
  fun (N : ℕ) => Even N ∧ 6 ≤ N

macro "allowed_size" : tactic => `(tactic| (
  change 6 ≤ _ ∧ Even _
  rw [even_iff_two_dvd]
  decide))

open SmallStep

-- The wraparound probe elaborates the transported logarithm on all 47 legal words.
set_option maxRecDepth 2048

private lemma layer_test {L : ℕ} {A B : Blockade.Phys .periodic L} {p : Parameters}
    {i j : Blockade.Basis .periodic L} {q : ℝ} (dir : Bool)
    (h : p.c + p.s ≤ 1 + 1 / 1000000)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (ba : ‖A‖ ≤ 16) (bb : ‖B‖ ≤ 16)
    (sep : if dir then q + 1/4 ≤ ((A+B) i j).re else ((A+B) i j).re ≤ q - 1/4) :
    if dir then (MatrixPath.transportedLog A B (step p) (step_pos p).le i j).re > q
    else ¬ (MatrixPath.transportedLog A B (step p) (step_pos p).le i j).re > q := by
  let _ : Nonempty (Blockade.Basis .periodic L) := ⟨i⟩
  have small : step p ≤ 1 / 1000000 := by
    unfold step
    linarith [Real.log_le_sub_one_of_pos (add_pos p.c_pos p.s_pos)]
  have b := abs_lt.mp (entry_bound ha hb ba bb (step_pos p) small i j)
  cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at sep ⊢
  · intro hgt
    linarith
  · linarith

macro "layer_herm" : tactic => `(tactic|
  (with_reducible
   repeat' first
    | exact even_hermitian _
    | exact odd_hermitian _
    | exact (odd_hermitian _).smul (IsSelfAdjoint.all (1 / 2 : ℝ))
    | exact Blockade.flip_hermitian _
    | apply Matrix.IsHermitian.neg
    | apply Matrix.IsHermitian.add
    | apply Matrix.IsHermitian.sub))

macro "layer_norm_bound" : tactic => `(tactic| (
  try rw [norm_neg]
  first
  | grw [even_norm]
  | grw [odd_norm]
  | (rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
     grw [odd_norm])
  | (first | grw [norm_sub_le] | grw [norm_add_le]
     repeat' first | grw [even_norm] | grw [odd_norm] | grw [flip_norm])
  norm_num))

macro "layer_compare" : tactic => `(tactic| (
  dsimp only [periodic, family, BlockadeFamily.toPhysical, hamiltonian]
  try simp only [dite_eq_left (by decide : 0 < 6), dite_eq_left (by decide : 0 < 8)]
  first | refine layer_test true ?_ ?_ ?_ ?_ ?_ ?_ | refine layer_test false ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · layer_herm
  · layer_herm
  · layer_norm_bound
  · layer_norm_bound
  · simp +decide [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
      Complex.real_smul,
      Blockade.evenFlips, Blockade.oddFlips, Fin.sum_univ_succ, Blockade.flip_entry]
    all_goals norm_num))

macro "expand_entry" : tactic => `(tactic| (
  first
  | layer_compare
  | (simp (disch := decide) [periodic, family, BlockadeFamily.toPhysical, hamiltonian,
       Matrix.add_apply, Blockade.spinZ, Blockade.occupation,
       Blockade.totalOccupation_eq_diagonal, same_parity_entry]
     all_goals norm_num [Blockade.weight, Fin.sum_univ_succ])))

theorem sizes (p : Parameters) (N : ℕ) :
    N ∈ (periodic.family p).sizes ↔ refSizes N := by
  change (6 ≤ N ∧ Even N) ↔ Even N ∧ 6 ≤ N
  exact and_comm

open MatrixPath

/-- The transport of the registered model solves the public initial value problem.
Uniqueness on the closed interval identifies its endpoint. -/
theorem endpoint {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ReviewMatrix.evolve (generator (splitUnitary A B)) 1 t = splitTransport A B t ht := by
  apply ReviewMatrix.evolve_eq (V := transport (splitUnitary A B)
    (contDiff_splitUnitary A B) (splitUnitary_mem A B) ht)
  · exact transport_solves (contDiff_splitUnitary A B) (splitUnitary_mem A B) ht
  · intro W hW
    exact (transport_eqOn (contDiff_splitUnitary A B) (splitUnitary_mem A B) ht (V := W) hW
      (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)).symm

/-- Taking an entry after real scaling agrees with the author's complex quotient. -/
theorem entry (p : Parameters) {L : ℕ} (x y : Blockade.Basis .periodic L) :
    hamiltonian p L x y =
      let A := Blockade.evenFlips L
      let B := Blockade.oddFlips L
      let t := step p
      let V := ReviewMatrix.evolve (generator (splitUnitary A B)) 1 t
      (star V * CFC.log (splitPositive A B t) * V) x y / (t : ℂ) := by
  dsimp only
  rw [endpoint _ _ _ (step_pos p).le]
  unfold hamiltonian transportedLog
  rw [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

theorem referenceEntry (p : Parameters) :
    (periodic.family (p : Parameters)).hamiltonian 6 (by allowed_size)
    (⟨(![0, 1, 0, 1, 0, 1] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6) (⟨(![0, 0, 0, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6) = refEntry1 p ∧
    (periodic.family (p : Parameters)).hamiltonian 6 (by allowed_size)
    (⟨(![0, 0, 0, 0, 0, 1] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6) (⟨(![0, 0, 0, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6) = refEntry2 p ∧
    (periodic.family (p : Parameters)).hamiltonian 6 (by allowed_size)
    (⟨(![0, 0, 0, 1, 0, 1] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6) (⟨(![0, 0, 0, 0, 0, 0] : Fin 6 → Fin 2), by decide⟩ : Blockade.Basis .periodic 6) = refEntry3 p := by
  exact ⟨entry p ReviewMatrix.row1 ReviewMatrix.col1,
    entry p ReviewMatrix.row2 ReviewMatrix.col2, entry p ReviewMatrix.row3 ReviewMatrix.col3⟩

end ReviewChecks
