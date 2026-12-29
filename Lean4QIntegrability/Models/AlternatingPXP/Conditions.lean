module

public import Lean4QIntegrability.Models.AlternatingPXP.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Lean4QIntegrability.AlternatingPXP

def all (_ : Parameters) : Prop := True

def goldenRatio (p : Parameters) : Prop := (p.s : ℝ) ^ 2 = p.c

def nonGolden (p : Parameters) : Prop := (p.s : ℝ) ^ 2 ≠ p.c

theorem partition (p : Parameters) :
    (goldenRatio p ∨ nonGolden p) ∧ ¬ (goldenRatio p ∧ nonGolden p) := by
  unfold goldenRatio nonGolden
  exact ⟨em _, fun h => h.2 h.1⟩

theorem goldenRatio_iff (p : Parameters) : goldenRatio p ↔ p.c ^ 2 - p.c - 1 = 0 := by
  unfold goldenRatio
  constructor <;> intro h <;> linarith [p.hyperbola]

theorem exists_goldenRatio : ∃ p, goldenRatio p := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hp : 0 < φ := by unfold φ; positivity
  have hs := Real.sq_sqrt hp.le
  have hc : φ ^ 2 - φ = 1 := by
    unfold φ
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  exact ⟨⟨φ, ⟨Real.sqrt φ, hp, Real.sqrt_pos.mpr hp, by rw [hs, hc]⟩⟩, hs⟩

theorem exists_nonGolden : ∃ p, nonGolden p := by
  refine ⟨⟨5 / 4, ⟨3 / 4, by norm_num, by norm_num, by norm_num⟩⟩, ?_⟩
  norm_num [nonGolden]

end Lean4QIntegrability.AlternatingPXP
