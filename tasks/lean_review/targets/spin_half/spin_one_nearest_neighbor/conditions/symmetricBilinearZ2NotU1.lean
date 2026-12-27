import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Rotation
import Mathlib.Tactic.Tauto

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ i j : Fin 8, p.K i j = p.K j i) ∧ (∀ i j : Fin 8, (3 ≤ i ∨ 3 ≤ j) → p.K i j = 0) ∧ p.K 0 2 = 0 ∧ p.K 1 2 = 0 ∧ p.v 0 = 0 ∧ p.v 1 = 0 ∧ p.v 6 = 0 ∧ p.v 7 = 0 ∧ (p.K 0 0 ≠ p.K 1 1 ∨ p.K 0 1 ≠ 0 ∨ p.v 3 ≠ 0 ∨ p.v 5 ≠ 0)

theorem equivalent (p : Parameters) :
    symmetricBilinearZ2NotU1 p ↔ reference p := by
  rw [symmetricBilinearZ2NotU1, symmetricBilinear, ← Matrix.ext_iff, and_assoc, reference]
  refine and_congr_right fun hs => and_congr_right fun hb => ?_
  have h : symmetricBilinear p := ⟨Matrix.ext hs, hb⟩
  have eq : fixesAngleNotAll p halfTurn ↔ rotationFixes p Real.pi ∧ ¬u1 p := by
    simp only [fixesAngleNotAll, fixes_halfTurn_iff, u1, not_forall]
  rw [eq, bilinear_u1_iff h, bilinear_pi_iff h]
  simp only [ne_eq]
  tauto

end ReviewChecks
