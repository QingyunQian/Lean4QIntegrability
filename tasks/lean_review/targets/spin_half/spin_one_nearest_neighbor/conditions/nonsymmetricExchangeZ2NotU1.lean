import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Magnetization

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ); let X : Matrix (Fin 3) (Fin 3) ℂ := !![0, c, 0; c, 0, c; 0, c, 0]; let Y : Matrix (Fin 3) (Fin 3) ℂ := !![0, -Complex.I * c, 0; Complex.I * c, 0, -Complex.I * c; 0, Complex.I * c, 0]; let Z : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]; let T : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ := ![X, Y, Z, X^2 - Y^2, 3 * Z^2 - 2 * 1, X * Y + Y * X, Y * Z + Z * Y, Z * X + X * Z]; let V (i j : Fin 3) : ℂ := ∑ a : Fin 8, (p.v a : ℂ) * T a i j; let B (i k j l : Fin 3) : ℂ := ∑ a : Fin 8, ∑ b : Fin 8, (p.K a b : ℂ) * T a i j * T b k l; (∃ a b : Fin 8, p.K a b ≠ p.K b a) ∧ (∀ i j : Fin 3, i.val % 2 ≠ j.val % 2 → V i j = 0) ∧ (∀ i k j l : Fin 3, (i.val + k.val) % 2 ≠ (j.val + l.val) % 2 → B i k j l = 0) ∧ ((∃ i j : Fin 3, i.val ≠ j.val ∧ V i j ≠ 0) ∨ (∃ i k j l : Fin 3, i.val + k.val ≠ j.val + l.val ∧ B i k j l ≠ 0))

theorem equivalent (p : Parameters) :
    nonsymmetricExchangeZ2NotU1 p ↔ reference p := by
  unfold reference
  extract_lets c X Y Z T V B
  have ha : c = spinAmplitude := by simp [c, spinAmplitude_inv]
  have hx : X = Spin.sx 2 := by rw [spinX_entries]; unfold X; rw [ha]
  have hy : Y = Spin.sy 2 := by rw [spinY_entries]; unfold Y; rw [ha]
  have hz : Z = Spin.sz 2 := spinZ_entries.symm
  have ht : T = generator := by
    unfold T
    rw [spinBasis, hx, hy, hz, mul_one, spinBasis_t5_numeral]
  have hv : V = siteCoeff p.v := by unfold V; rw [ht]; rfl
  have hb : B = bondCoeff p.K := by unfold B; rw [ht]; rfl
  rw [nonsymmetricExchangeZ2NotU1, nonsymmetricExchange_iff, hv, hb,
    fixes_half_not_all_iff, not_preservesCharge_iff]
  simp only [preservesCharge, id_eq, and_assoc]

end ReviewChecks
