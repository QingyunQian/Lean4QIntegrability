import Lean4QIntegrability.Models.XXZ.Conditions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Lean4QIntegrability Lean4QIntegrability.XXZ

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ (N : ℕ) (j : Fin N), p.h N j = 0) ∧ -1 < p.Δ ∧ p.Δ < 1

/-- The values of the cosine on the open interval from `0` to `π` are the open interval
from `-1` to `1`. -/
theorem cos_range (x : ℝ) :
    (∃ γ : ℝ, 0 < γ ∧ γ < Real.pi ∧ x = Real.cos γ) ↔ -1 < x ∧ x < 1 := by
  constructor
  · rintro ⟨γ, pos, below, rfl⟩
    constructor
    · rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨pos.le, below.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ below
    · rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨pos.le, below.le⟩ pos
  · rintro ⟨above, below⟩
    exact ⟨Real.arccos x, Real.arccos_pos.mpr below, Real.arccos_lt_pi.mpr above,
      (Real.cos_arccos above.le below.le).symm⟩

theorem equivalent (p : Parameters) :
    zeroFieldEasyPlane p ↔ reference p :=
  and_congr Iff.rfl (cos_range p.Δ)

end ReviewChecks
