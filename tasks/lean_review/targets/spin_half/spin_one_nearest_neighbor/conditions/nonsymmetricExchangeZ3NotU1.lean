import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Magnetization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => let X : Matrix (Fin 3) (Fin 3) ℂ := fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℂ) / (Real.sqrt 2 : ℂ) else 0; let Y : Matrix (Fin 3) (Fin 3) ℂ := fun i j => if i < j then -Complex.I * X i j else Complex.I * X i j; let Z : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 0, -1]; let T : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ := ![X, Y, Z, X^2 - Y^2, (3 : ℂ) • (Z^2) - (2 : ℂ) • 1, X * Y + Y * X, Y * Z + Z * Y, Z * X + X * Z]; let V : Matrix (Fin 3) (Fin 3) ℂ := ∑ a, (p.v a : ℂ) • (T a); let B := fun (i k j l : Fin 3) => ∑ a : Fin 8, ∑ b : Fin 8, (p.K a b : ℂ) * T a i j * T b k l; p.K ≠ p.K.transpose ∧ (∀ i j : Fin 3, i ≠ j → V i j = 0) ∧ (∀ i k j l : Fin 3, (i.val + k.val) % 3 ≠ (j.val + l.val) % 3 → B i k j l = 0) ∧ (∃ i k j l : Fin 3, i.val + k.val ≠ j.val + l.val ∧ B i k j l ≠ 0)

theorem equivalent (p : Parameters) :
    nonsymmetricExchangeZ3NotU1 p ↔ reference p := by
  unfold reference
  extract_lets X Y Z T V B
  have hx : X = Spin.sx 2 := by
    rw [spinX_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, div_eq_mul_inv, spinAmplitude_inv]
  have hy : Y = Spin.sy 2 := by
    rw [spinY_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Y, X, div_eq_mul_inv, spinAmplitude_inv]
  have hz : Z = Spin.sz 2 := by
    rw [spinZ_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Z, Matrix.diagonal_apply]
  have ht : T = generator := by
    unfold T
    rw [spinBasis, hx, hy, hz]
  have hv : V = potential p := by simp only [V, ht, potential]
  have hb : B = bondCoeff p.K := by unfold B; rw [ht]; rfl
  rw [nonsymmetricExchangeZ3NotU1, nonsymmetricExchange, hv, hb, third_not_all_iff]
  simp only [potential_eq_siteCoeff]

end ReviewChecks
