module

public import Lean4QIntegrability.Core.Matrix.LogBlocks

/-! # Trace identities for block logarithms -/

namespace Lean4QIntegrability.MatrixPath

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D U : Matrix ι ι ℂ}

/-- Negating both generators inverts the positive product, so its logarithm
changes sign at the same time. -/
public theorem log_splitPositive_neg (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    CFC.log (splitPositive (-A) (-B) t) = -CFC.log (splitPositive A B t) := by
  rw [splitPositive_neg ha hb]
  have e := CFC.log_exp _ (IsSelfAdjoint.log (a := splitPositive A B t)).neg
  rwa [Matrix.exp_neg, CFC.exp_log _ (splitPositive_posDef A B t).isStrictlyPositive] at e

/-- A map reversing both generators also reverses their block logarithm. -/
public theorem log_splitPositive_anticommute (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hA : A * U = U * (-A)) (hB : B * U = U * (-B)) (t : ℝ) :
    CFC.log (splitPositive A B t) * U = U * (-CFC.log (splitPositive A B t)) := by
  rw [intertwine_log_splitPositive ha hb ha.neg hb.neg hA hB, log_splitPositive_neg ha hb]

/-- A unitary symmetry changing the sign of a matrix forces its trace to vanish. -/
public theorem trace_eq_zero_of_unitary_neg (hu : U ∈ unitaryGroup ι ℂ)
    (hA : A * U = U * (-A)) : trace A = 0 := by
  apply neg_eq_self.mp
  calc
    -trace A = trace (-A) := (trace_neg _).symm
    _ = trace (star U * (U * (-A))) := by
      rw [← mul_assoc, mem_unitaryGroup_iff'.mp hu, one_mul]
    _ = trace A := by
      rw [← hA, trace_mul_comm, mul_assoc, mem_unitaryGroup_iff.mp hu, mul_one]

/-- Odd and even matrices for a common unitary symmetry are trace-orthogonal. -/
public theorem trace_mul_eq_zero_of_unitary_neg (hu : U ∈ unitaryGroup ι ℂ)
    (hA : A * U = U * (-A)) (hB : Commute B U) : trace (A * B) = 0 := by
  apply trace_eq_zero_of_unitary_neg hu
  rw [mul_assoc, hB.eq, ← mul_assoc, hA, mul_assoc, neg_mul]

public theorem trace_log_splitPositive_eq_zero (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hu : U ∈ unitaryGroup ι ℂ) (hA : A * U = U * (-A)) (hB : B * U = U * (-B))
    (t : ℝ) : trace (CFC.log (splitPositive A B t)) = 0 :=
  trace_eq_zero_of_unitary_neg hu (log_splitPositive_anticommute ha hb hA hB t)

/-- Mixed terms vanish whenever a unitary reverses only the first block.
This conclusion alone does not require commutation between the blocks. -/
public theorem trace_log_splitPositive_mul_eq_zero
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hc : C.IsHermitian) (hd : D.IsHermitian)
    (hu : U ∈ unitaryGroup ι ℂ) (hA : A * U = U * (-A)) (hB : B * U = U * (-B))
    (hC : Commute C U) (hD : Commute D U) (t u : ℝ) :
    trace (CFC.log (splitPositive A B t) * CFC.log (splitPositive C D u)) = 0 :=
  trace_mul_eq_zero_of_unitary_neg hu (log_splitPositive_anticommute ha hb hA hB t)
    (intertwine_log_splitPositive hc hd hc hd hC.eq hD.eq u)

variable {α : Type*}

/-- The trace of the square is additive for pairwise trace-orthogonal matrices. -/
public theorem trace_sq_sum_of_orthogonal (s : Finset α) (F : α → Matrix ι ι ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → trace (F i * F j) = 0) :
    trace ((∑ i ∈ s, F i) ^ 2) = ∑ i ∈ s, trace (F i ^ 2) := by
  rw [pow_two, Finset.sum_mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.trace_sum, Finset.sum_eq_single_of_mem i hi, pow_two]
  exact fun j hj ne => h i hi j hj ne.symm

/-- A separate symmetry may be chosen for each ordered pair of distinct blocks.
For example, parity on the first block reverses only that block. -/
public theorem trace_sq_log_splitPositive_sum (s : Finset α) (A B : α → Matrix ι ι ℂ)
    (hA : ∀ i ∈ s, (A i).IsHermitian) (hB : ∀ i ∈ s, (B i).IsHermitian)
    (hAA : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (A i) (A j))
    (hAB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (A i) (B j))
    (hBB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (B i) (B j))
    (symmetry : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ U ∈ unitaryGroup ι ℂ,
      A i * U = U * (-A i) ∧ B i * U = U * (-B i) ∧ Commute (A j) U ∧ Commute (B j) U)
    (t : ℝ) :
    trace (CFC.log (splitPositive (∑ i ∈ s, A i) (∑ i ∈ s, B i) t) ^ 2) =
      ∑ i ∈ s, trace (CFC.log (splitPositive (A i) (B i) t) ^ 2) := by
  rw [log_splitPositive_sum s A B hA hB hAA hAB hBB]
  apply trace_sq_sum_of_orthogonal
  intro i hi j hj ne
  obtain ⟨U, hu, ha, hb, hc, hd⟩ := symmetry i hi j hj ne
  exact trace_log_splitPositive_mul_eq_zero (hA i hi) (hB i hi) (hA j hj) (hB j hj)
    hu ha hb hc hd t t

private theorem trace_unitary_conjugate (hu : U ∈ unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    trace (star U * X * U) = trace X := by
  rw [trace_mul_comm, ← mul_assoc, mem_unitaryGroup_iff.mp hu, one_mul]

/-- Unitary transport preserves the trace before the final rescaling. -/
public theorem trace_transportedLog (A B : Matrix ι ι ℂ) (t : ℝ) (ht : 0 ≤ t) :
    trace (transportedLog A B t ht) = t⁻¹ • trace (CFC.log (splitPositive A B t)) := by
  rw [transportedLog, Matrix.trace_smul, trace_unitary_conjugate (splitTransport_mem A B t ht)]

/-- Trace of the square, with the full complex value and no normalization. -/
public theorem trace_transportedLog_sq (A B : Matrix ι ι ℂ) (t : ℝ) (ht : 0 ≤ t) :
    trace (transportedLog A B t ht ^ 2) =
      (t⁻¹) ^ 2 • trace (CFC.log (splitPositive A B t) ^ 2) := by
  let V := splitTransport A B t ht
  let X := CFC.log (splitPositive A B t)
  have hu := splitTransport_mem A B t ht
  have square : (star V * X * V) ^ 2 = star V * X ^ 2 * V := by
    rw [pow_two, pow_two, mul_assoc (star V * X) V, ← mul_assoc V,
      ← mul_assoc V, mem_unitaryGroup_iff.mp hu, one_mul]
    simp only [mul_assoc]
  change trace ((t⁻¹ • (star V * X * V)) ^ 2) = _
  rw [smul_pow, Matrix.trace_smul, square, trace_unitary_conjugate hu]

end Lean4QIntegrability.MatrixPath
