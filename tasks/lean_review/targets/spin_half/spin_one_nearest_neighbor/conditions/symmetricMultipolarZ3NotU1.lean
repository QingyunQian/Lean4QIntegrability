import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Magnetization

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹; let X : Matrix (Fin 3) (Fin 3) ℂ := !![0, s, 0; s, 0, s; 0, s, 0]; let Y : Matrix (Fin 3) (Fin 3) ℂ := !![0, -Complex.I * s, 0; Complex.I * s, 0, -Complex.I * s; 0, Complex.I * s, 0]; let Z : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]; let T : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ := ![X, Y, Z, X^2 - Y^2, 3 • Z^2 - 2 • (1 : Matrix (Fin 3) (Fin 3) ℂ), X * Y + Y * X, Y * Z + Z * Y, Z * X + X * Z]; let V := fun (i j : Fin 3) => ∑ a : Fin 8, (p.v a : ℂ) * T a i j; let B := fun (i k j l : Fin 3) => ∑ a : Fin 8, ∑ b : Fin 8, (p.K a b : ℂ) * T a i j * T b k l; (∀ a b : Fin 8, p.K a b = p.K b a) ∧ (∃ a b : Fin 8, (3 ≤ a.val ∨ 3 ≤ b.val) ∧ p.K a b ≠ 0) ∧ (∀ i j : Fin 3, i ≠ j → V i j = 0) ∧ (∀ i k j l : Fin 3, (i.val + k.val) % 3 ≠ (j.val + l.val) % 3 → B i k j l = 0) ∧ (∃ i k j l : Fin 3, i.val + k.val ≠ j.val + l.val ∧ B i k j l ≠ 0)

theorem equivalent (p : Parameters) :
    symmetricMultipolarZ3NotU1 p ↔ reference p := by
  unfold reference
  extract_lets s X Y Z T V B
  have ha : s = spinAmplitude := by simp [s, spinAmplitude_inv]
  have hx : X = Spin.sx 2 := by rw [spinX_entries]; unfold X; rw [ha]
  have hy : Y = Spin.sy 2 := by rw [spinY_entries]; unfold Y; rw [ha]
  have hz : Z = Spin.sz 2 := spinZ_entries.symm
  have ht : T = generator := by
    unfold T
    rw [spinBasis, hx, hy, hz, spinBasis_t5_nsmul]
  have hv : V = siteCoeff p.v := by unfold V; rw [ht]; rfl
  have hb : B = bondCoeff p.K := by unfold B; rw [ht]; rfl
  rw [symmetricMultipolarZ3NotU1, symmetricMultipolar_iff, and_assoc, hv, hb, third_not_all_iff]

end ReviewChecks
