import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Magnetization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => let X : Matrix (Fin 3) (Fin 3) ℂ := (1 / (Real.sqrt 2 : ℂ)) • !![0,1,0;1,0,1;0,1,0]; let Y : Matrix (Fin 3) (Fin 3) ℂ := (1 / (Real.sqrt 2 : ℂ)) • !![0,-Complex.I,0;Complex.I,0,-Complex.I;0,Complex.I,0]; let Z : Matrix (Fin 3) (Fin 3) ℂ := !![1,0,0;0,0,0;0,0,-1]; let T : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ := ![X,Y,Z,X^2-Y^2,(3 : ℂ) • (Z^2) - (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ),X*Y+Y*X,Y*Z+Z*Y,Z*X+X*Z]; let V : Matrix (Fin 3) (Fin 3) ℂ := ∑ a, (p.v a : ℂ) • T a; let B := fun (i j k l : Fin 3) => ∑ a : Fin 8, ∑ b : Fin 8, (p.K a b : ℂ) * T a i k * T b j l; let s : Fin 3 → ℂ := ![-1,1,-1]; (∀ a b, p.K a b = p.K b a) ∧ (∃ a b : Fin 8, (3 ≤ a ∨ 3 ≤ b) ∧ p.K a b ≠ 0) ∧ (∀ i k, s i ≠ s k → V i k = 0) ∧ (∀ i j k l, s i * s j ≠ s k * s l → B i j k l = 0) ∧ ((∃ i k, Z i i ≠ Z k k ∧ V i k ≠ 0) ∨ (∃ i j k l, Z i i + Z j j ≠ Z k k + Z l l ∧ B i j k l ≠ 0))

theorem equivalent (p : Parameters) :
    symmetricMultipolarZ2NotU1 p ↔ reference p := by
  unfold reference
  extract_lets X Y Z T V B s
  have hx : X = Spin.sx 2 := by
    rw [spinX_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, div_eq_mul_inv, spinAmplitude_inv]
  have hy : Y = Spin.sy 2 := by
    rw [spinY_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Y, div_eq_mul_inv, spinAmplitude_inv] <;> ring
  have hz : Z = Spin.sz 2 := spinZ_entries.symm
  have ht : T = generator := by
    unfold T
    rw [spinBasis, hx, hy, hz]
  have hv : V = potential p := by simp only [V, ht, potential]
  have hb : B = bondCoeff p.K := by unfold B; rw [ht]; rfl
  rw [symmetricMultipolarZ2NotU1, symmetricMultipolar_iff, and_assoc, hv, hb,
    fixes_half_not_all_iff, not_preservesCharge_iff]
  simp only [preservesCharge, id_eq, and_assoc, s, ne_eq, spinParity, pairParity, hz,
    spinZ_injective, pairZ_injective, potential_eq_siteCoeff]
  rfl

end ReviewChecks
