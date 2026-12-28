import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Magnetization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => let E : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun a b i j => if i = a ∧ j = b then 1 else 0; let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ); let X := s⁻¹ • (E 0 1 + E 1 0 + E 1 2 + E 2 1); let Y := (Complex.I / s) • (E 1 0 + E 2 1 - E 0 1 - E 1 2); let Z := E 0 0 - E 2 2; let T : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ := ![X, Y, Z, X^2 - Y^2, 3 • Z^2 - 2 • (1 : Matrix (Fin 3) (Fin 3) ℂ), X*Y + Y*X, Y*Z + Z*Y, Z*X + X*Z]; let V : Matrix (Fin 3) (Fin 3) ℂ := ∑ a, (p.v a : ℂ) • T a; let B := fun (i j k l : Fin 3) => ∑ a : Fin 8, ∑ b : Fin 8, (p.K a b : ℂ) * T a i k * T b j l; let changes := fun (q : ℕ) => (∃ i k : Fin 3, i.val % q ≠ k.val % q ∧ V i k ≠ 0) ∨ (∃ i j k l : Fin 3, (i.val + j.val) % q ≠ (k.val + l.val) % q ∧ B i j k l ≠ 0); (∀ a b : Fin 8, p.K a b = p.K b a) ∧ (∃ a b : Fin 8, (3 ≤ a.val ∨ 3 ≤ b.val) ∧ p.K a b ≠ 0) ∧ changes 2 ∧ changes 3

theorem equivalent (p : Parameters) :
    symmetricMultipolarOther p ↔ reference p := by
  unfold reference
  extract_lets E s X Y Z T V B changes
  have hx : X = Spin.sx 2 := by
    rw [spinX_entries]
    ext i j
    simp only [X, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> norm_num [s, E, spinAmplitude_inv]
  have hy : Y = Spin.sy 2 := by
    rw [spinY_entries]
    ext i j
    simp only [Y, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> norm_num [s, E, div_eq_mul_inv, spinAmplitude_inv]
  have hz : Z = Spin.sz 2 := by
    rw [spinZ_entries]
    ext i j
    simp only [Z, Matrix.sub_apply]
    fin_cases i <;> fin_cases j <;> norm_num [E]
  have ht : T = generator := by
    unfold T
    rw [spinBasis, hx, hy, hz, spinBasis_t5_nsmul]
  have hv : V = potential p := by simp only [V, ht, potential]
  have hb : B = bondCoeff p.K := by unfold B; rw [ht]; rfl
  rw [symmetricMultipolarOther, symmetricMultipolar_iff, and_assoc,
    breaksBoth_iff, not_preservesCharge_iff, not_preservesCharge_iff]
  simp only [changes, hv, hb, potential_eq_siteCoeff]

end ReviewChecks
