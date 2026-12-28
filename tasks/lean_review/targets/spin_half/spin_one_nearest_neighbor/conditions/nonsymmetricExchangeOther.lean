import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Magnetization

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ); let X : Matrix (Fin 3) (Fin 3) ℂ := !![0, c, 0; c, 0, c; 0, c, 0]; let Y : Matrix (Fin 3) (Fin 3) ℂ := !![0, -Complex.I * c, 0; Complex.I * c, 0, -Complex.I * c; 0, Complex.I * c, 0]; let Z : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]; let T : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ := ![X, Y, Z, X^2 - Y^2, (3 : ℂ) • (Z^2) - (2 : ℂ) • 1, X*Y + Y*X, Y*Z + Z*Y, Z*X + X*Z]; let V : Matrix (Fin 3) (Fin 3) ℂ := ∑ a, (p.v a : ℂ) • T a; let bond := fun (i j k l : Fin 3) => ∑ a : Fin 8, ∑ b : Fin 8, (p.K a b : ℂ) * T a i k * T b j l; let changed := fun (d : ℕ) => (∃ i k : Fin 3, V i k ≠ 0 ∧ i.val % d ≠ k.val % d) ∨ (∃ i j k l : Fin 3, bond i j k l ≠ 0 ∧ (i.val + j.val) % d ≠ (k.val + l.val) % d); p.K ≠ p.K.transpose ∧ changed 2 ∧ changed 3

theorem equivalent (p : Parameters) :
    nonsymmetricExchangeOther p ↔ reference p := by
  unfold reference
  extract_lets c X Y Z T V bond changed
  have ha : c = spinAmplitude := by simp [c, spinAmplitude_inv]
  have hx : X = Spin.sx 2 := by rw [spinX_entries]; unfold X; rw [ha]
  have hy : Y = Spin.sy 2 := by rw [spinY_entries]; unfold Y; rw [ha]
  have hz : Z = Spin.sz 2 := spinZ_entries.symm
  have ht : T = generator := by
    unfold T
    rw [spinBasis, hx, hy, hz]
  have hv : V = potential p := by simp only [V, ht, potential]
  have hb : bond = bondCoeff p.K := by unfold bond; rw [ht]; rfl
  have change (n : ℕ) : ¬preservesCharge (fun j => j % n) p ↔ changed n := by
    rw [not_preservesCharge_iff]
    simp only [changed, hv, hb, potential_eq_siteCoeff]
    exact or_congr (exists_congr fun _ => exists_congr fun _ => and_comm)
      (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        exists_congr fun _ => and_comm)
  rw [nonsymmetricExchangeOther, nonsymmetricExchange, breaksBoth_iff, change, change]

end ReviewChecks
