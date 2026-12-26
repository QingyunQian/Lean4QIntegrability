import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Magnetization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => let X : Matrix (Fin 3) (Fin 3) ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • !![0, 1, 0; 1, 0, 1; 0, 1, 0]; let Y : Matrix (Fin 3) (Fin 3) ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • !![0, -Complex.I, 0; Complex.I, 0, -Complex.I; 0, Complex.I, 0]; let Z : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]; let T : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ := ![X, Y, Z, X^2 - Y^2, 3 * Z^2 - 2, X * Y + Y * X, Y * Z + Z * Y, Z * X + X * Z]; let V : Matrix (Fin 3) (Fin 3) ℂ := ∑ a, (p.v a : ℂ) • T a; let B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := fun i j => ∑ a, ∑ b, (p.K a b : ℂ) * T a i.1 j.1 * T b i.2 j.2; let G : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := fun i j => Z i.1 j.1 * (1 : Matrix (Fin 3) (Fin 3) ℂ) i.2 j.2 + (1 : Matrix (Fin 3) (Fin 3) ℂ) i.1 j.1 * Z i.2 j.2; p.K = p.K.transpose ∧ (∃ a b : Fin 8, (3 ≤ a ∨ 3 ≤ b) ∧ p.K a b ≠ 0) ∧ Commute Z V ∧ Commute G B

theorem equivalent (p : Parameters) :
    symmetricMultipolarU1 p ↔ reference p := by
  unfold reference
  extract_lets X Y Z T V B G
  have hx : X = Spin.sx 2 := by
    rw [spinX_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, spinAmplitude_inv]
  have hy : Y = Spin.sy 2 := by
    rw [spinY_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Y, spinAmplitude_inv] <;> ring
  have hz : Z = Spin.sz 2 := spinZ_entries.symm
  have ht : T = generator := by
    unfold T
    rw [spinBasis, hx, hy, hz, spinBasis_t5_numeral]
  have hv : V = potential p := by simp only [V, ht, potential]
  have hb : B = bondMatrix p := by unfold B; rw [ht]; rfl
  have hg : G = pairZ := by
    ext i j
    simp only [G, hz, pairZ, Matrix.of_apply]
  rw [symmetricMultipolarU1, hv, hb, hg, hz, u1_iff_commute]
  rw [symmetricMultipolar_iff, and_assoc, ← Matrix.ext_iff]
  rfl

end ReviewChecks
