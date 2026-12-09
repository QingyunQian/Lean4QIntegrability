module

public import Lean4QIntegrability.Core.Spin.Pauli
public import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases

/-! Two anticommuting involutions of `ℂ²` are the Pauli matrices Z and X in a suitable basis.
The basis consists of an eigenvector of the first involution and its image under the second. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Matrix

private theorem single_mul_pauliZ (i : Fin 2) :
    single i 0 (1 : ℂ) * Pauli.Z.matrix = single i 0 1 ∧
      single i 1 (1 : ℂ) * Pauli.Z.matrix = -single i 1 1 := by
  constructor
  · ext a c
    fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Pauli.matrix, single_apply]
  · ext a c
    fin_cases c
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Pauli.matrix, single_apply]
    · by_cases h : i = a <;>
        simp [Matrix.mul_apply, Pauli.matrix, single_apply, h]

private theorem single_mul_pauliX (i : Fin 2) :
    single i 0 (1 : ℂ) * Pauli.X.matrix = single i 1 1 ∧
      single i 1 (1 : ℂ) * Pauli.X.matrix = single i 0 1 := by
  constructor <;> ext a c <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Pauli.matrix, single_apply]

/-- Simultaneous normal form of two anticommuting involutions. The matrix `S'` has the
columns `x` and `Q x`, where `x` is a nonzero column of `1 + P`, so `P x = x`. -/
theorem exists_frame {P Q : Matrix (Fin 2) (Fin 2) ℂ} (hP : P * P = 1) (hQ : Q * Q = 1)
    (anti : P * Q = -(Q * P)) :
    ∃ S S' : Matrix (Fin 2) (Fin 2) ℂ, S * S' = 1 ∧ S * P * S' = Pauli.Z.matrix ∧
      S * Q * S' = Pauli.X.matrix := by
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + P := ⟨_, rfl⟩
  have PT : P * T = T := by
    rw [hT, mul_add, mul_one, hP]
    exact add_comm _ _
  have TT : T * T = T + T := by
    calc T * T = (1 + P) * T := by rw [← hT]
      _ = T + T := by rw [add_mul, one_mul, PT]
  have TQT : T * (Q * T) = 0 := by
    calc T * (Q * T) = (1 + P) * (Q * T) := by rw [← hT]
      _ = Q * T + P * Q * T := by simp only [add_mul, one_mul, mul_assoc]
      _ = Q * T - Q * (P * T) := by rw [anti, neg_mul, mul_assoc, sub_eq_add_neg]
      _ = 0 := by rw [PT, sub_self]
  have PQT : P * (Q * T) = -(Q * T) := by rw [← mul_assoc, anti, neg_mul, mul_assoc, PT]
  have QQT : Q * (Q * T) = T := by rw [← mul_assoc, hQ, one_mul]
  obtain ⟨k, i, hki⟩ : ∃ k i, T k i ≠ 0 := by
    by_contra none
    push Not at none
    have T0 : T = 0 := Matrix.ext none
    rw [hT] at T0
    have P1 : P = -1 := eq_neg_of_add_eq_zero_right T0
    have Q0 : Q = 0 := by
      have e : -Q = Q := by simpa [P1] using anti
      have two : (2 : ℂ) • Q = 0 := by rw [two_smul]; nth_rw 1 [← e]; exact neg_add_cancel Q
      exact (smul_eq_zero.mp two).resolve_left two_ne_zero
    rw [Q0, mul_zero] at hQ
    exact zero_ne_one hQ
  let M : Matrix (Fin 2) (Fin 2) ℂ := T * single i 0 1 + Q * T * single i 1 1
  let L : Matrix (Fin 2) (Fin 2) ℂ := single 0 k 1 * T + single 1 k 1 * (T * Q)
  have pick (a c : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℂ) :
      single a k 1 * X * single i c 1 = single a c (X k i) := by
    rw [single_mul_mul_single, one_mul, mul_one]
  have LM : L * M = (2 * T k i) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have e₀₀ : single 0 k 1 * T * (T * single i 0 1) = single 0 0 (2 * T k i) := by
      rw [show single 0 k 1 * T * (T * single i 0 1) =
        single 0 k 1 * (T * T) * single i 0 1 by simp only [mul_assoc], pick, TT,
        Matrix.add_apply, two_mul]
    have e₀₁ : single 0 k 1 * T * (Q * T * single i 1 1) = 0 := by
      rw [show single 0 k 1 * T * (Q * T * single i 1 1) =
        single 0 k 1 * (T * (Q * T)) * single i 1 1 by simp only [mul_assoc], TQT]
      simp
    have e₁₀ : single 1 k 1 * (T * Q) * (T * single i 0 1) = 0 := by
      rw [show single 1 k 1 * (T * Q) * (T * single i 0 1) =
        single 1 k 1 * (T * (Q * T)) * single i 0 1 by simp only [mul_assoc], TQT]
      simp
    have e₁₁ : single 1 k 1 * (T * Q) * (Q * T * single i 1 1) = single 1 1 (2 * T k i) := by
      rw [show single 1 k 1 * (T * Q) * (Q * T * single i 1 1) =
        single 1 k 1 * (T * (Q * (Q * T))) * single i 1 1 by simp only [mul_assoc], QQT,
        pick, TT, Matrix.add_apply, two_mul]
    simp only [L, M, add_mul, mul_add, e₀₀, e₀₁, e₁₀, e₁₁, add_zero, zero_add]
    ext a c
    fin_cases a <;> fin_cases c <;> simp
  have PM : P * M = M * Pauli.Z.matrix := by
    simp only [M, mul_add, add_mul, mul_assoc, (single_mul_pauliZ i).1, (single_mul_pauliZ i).2,
      mul_neg]
    rw [← mul_assoc P T, PT, ← mul_assoc P Q, ← mul_assoc (P * Q), mul_assoc P Q T, PQT]
    simp only [neg_mul, mul_assoc]
  have QM : Q * M = M * Pauli.X.matrix := by
    simp only [M, mul_add, add_mul, mul_assoc, (single_mul_pauliX i).1, (single_mul_pauliX i).2]
    rw [← mul_assoc Q Q, ← mul_assoc (Q * Q), mul_assoc Q Q T, QQT, add_comm]
  have nz : 2 * T k i ≠ 0 := mul_ne_zero two_ne_zero hki
  have inv : ((2 * T k i)⁻¹ • L) * M = 1 := by
    rw [Matrix.smul_mul, LM, smul_smul, inv_mul_cancel₀ nz, one_smul]
  refine ⟨(2 * T k i)⁻¹ • L, M, inv, ?_, ?_⟩
  · rw [mul_assoc, PM, ← mul_assoc, inv, one_mul]
  · rw [mul_assoc, QM, ← mul_assoc, inv, one_mul]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
