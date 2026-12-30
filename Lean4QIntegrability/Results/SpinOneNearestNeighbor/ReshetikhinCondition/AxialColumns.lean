module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Checking the axial identity by sparse columns

Each column stays in the sector of fixed total magnetization. The displayed
expansion is checked from the two-site actions in Lean, before any specialization
of the six coefficients.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial

open Lean4QIntegrability.ReshetikhinCondition (LocalIdentity)
open scoped Matrix

noncomputable section

namespace Weights

def expansion (w : Weights) : Fin 3 → Fin 3 → Fin 3 → State
  | 0, 0, 2 => -(w.p₁ • ket 1 0 1) - w.p₂ • ket 1 1 0
  | 0, 1, 1 => -(w.p₃ • ket 0 2 0) + w.p₄ • ket 1 0 1 + w.p₂ • ket 2 0 0
  | 0, 1, 2 => w.p₅ • (ket 1 0 2 - ket 0 2 1) + w.p₆ • (ket 2 0 1 - ket 1 2 0)
  | 0, 2, 0 => w.p₃ • (ket 1 1 0 - ket 0 1 1)
  | 0, 2, 1 => -(w.p₅ • ket 0 1 2) - (2 * w.p₇) • ket 0 2 1 + w.p₈ • ket 1 1 1 +
      w.p₉ • ket 2 0 1 + w.p₆ • ket 2 1 0
  | 0, 2, 2 => w.p₁ • ket 1 2 1 + w.p₂ • ket 2 1 1
  | 1, 0, 1 => w.p₁ • (ket 2 0 0 - ket 0 0 2) + w.p₄ • (ket 0 1 1 - ket 1 1 0)
  | 1, 0, 2 => w.p₅ • ket 0 1 2 + (2 * w.p₇) • ket 1 0 2 - w.p₈ • ket 1 1 1 -
      w.p₉ • ket 1 2 0 - w.p₆ • ket 2 1 0
  | 1, 1, 0 => -(w.p₂ • ket 0 0 2) + w.p₃ • ket 0 2 0 - w.p₄ • ket 1 0 1
  | 1, 1, 1 => w.p₈ • (ket 0 2 1 - ket 1 0 2 - ket 1 2 0 + ket 2 0 1)
  | 1, 1, 2 => -(w.p₄ • ket 1 2 1) + w.p₃ • ket 2 0 2 - w.p₂ • ket 2 2 0
  | 1, 2, 0 => -(w.p₆ • ket 0 1 2) - w.p₉ • ket 1 0 2 - w.p₈ • ket 1 1 1 +
      (2 * w.p₇) • ket 1 2 0 + w.p₅ • ket 2 1 0
  | 1, 2, 1 => w.p₁ • (ket 0 2 2 - ket 2 2 0) + w.p₄ • (ket 2 1 1 - ket 1 1 2)
  | 2, 0, 0 => w.p₂ • ket 0 1 1 + w.p₁ • ket 1 0 1
  | 2, 0, 1 => w.p₆ • ket 0 1 2 + w.p₉ • ket 0 2 1 + w.p₈ • ket 1 1 1 -
      (2 * w.p₇) • ket 2 0 1 - w.p₅ • ket 2 1 0
  | 2, 0, 2 => w.p₃ • (ket 1 1 2 - ket 2 1 1)
  | 2, 1, 0 => w.p₆ • (ket 0 2 1 - ket 1 0 2) + w.p₅ • (ket 1 2 0 - ket 2 0 1)
  | 2, 1, 1 => w.p₂ • ket 0 2 2 + w.p₄ • ket 1 2 1 - w.p₃ • ket 2 0 2
  | 2, 2, 0 => -(w.p₂ • ket 1 1 2) - w.p₁ • ket 1 2 1
  | _, _, _ => 0

theorem columns (w : Weights) (i j k : Fin 3) :
    w.residual *ᵥ ket i j k = w.expansion i j k := by
  revert i j k
  apply all_three <;> apply all_three <;> apply all_three <;>
    simp only [residual, Ring.lie_def, Matrix.add_mulVec, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      left_act, right_act, act, expansion, witness, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉] <;>
    module

theorem identity_of_vanish (w : Weights) (h : w.Vanish) :
    LocalIdentity w.bond w.witness.bond := by
  suffices w.residual = 0 from sub_eq_zero.mp this
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  apply Matrix.ext_of_mulVec_single
  intro s
  have hs : ![s 0, s 1, s 2] = s := by funext i; fin_cases i <;> rfl
  have hz (i j k : Fin 3) : w.expansion i j k = 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [expansion, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
  simpa only [ket, hs, hz, Matrix.zero_mulVec] using w.columns (s 0) (s 1) (s 2)

end Weights

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
