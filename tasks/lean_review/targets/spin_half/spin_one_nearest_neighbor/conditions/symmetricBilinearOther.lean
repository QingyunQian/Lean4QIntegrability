import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Rotation
import Mathlib.Tactic.Tauto

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ a b : Fin 8, p.K a b = p.K b a) ∧ (∀ a b : Fin 8, 3 ≤ a ∨ 3 ≤ b → p.K a b = 0) ∧ (p.K 0 2 ≠ 0 ∨ p.K 1 2 ≠ 0 ∨ p.v 0 ≠ 0 ∨ p.v 1 ≠ 0 ∨ p.v 6 ≠ 0 ∨ p.v 7 ≠ 0)

theorem equivalent (p : Parameters) :
    symmetricBilinearOther p ↔ reference p := by
  rw [symmetricBilinearOther, symmetricBilinear, ← Matrix.ext_iff, and_assoc, reference]
  refine and_congr_right fun hs => and_congr_right fun hb => ?_
  have h : symmetricBilinear p := ⟨Matrix.ext hs, hb⟩
  have eq : breaksBoth p ↔ ¬ rotationFixes p Real.pi :=
    by
      rw [breaksBoth, fixes_halfTurn_iff, fixes_thirdTurn_iff]
      exact ⟨fun x => x.1, fun x => ⟨x, fun f => x (bilinear_third_implies_pi h f)⟩⟩
  rw [eq, bilinear_pi_iff h]
  push Not
  tauto

end ReviewChecks
