module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Frames
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Probes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Recovering the two frames from an axial density

The sum and difference of the one-step transitions select the two
types of spin operators. The second diagonal difference also contains
a scalar, which has no effect on the commutator equation.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial

open Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial (Weights)
open scoped Matrix

noncomputable section

def axial (w : Weights) (s : ℂ) : Bond := w.bond + s • (1 : Bond)

theorem mirror_axial (w : Weights) (s : ℂ) : mirror (axial w s) = axial w s := by
  have eq : mirror (1 : Bond) = 1 := by
    ext u v
    have e : ![u 1,u 0] = ![v 1,v 0] ↔ u = v := by
      constructor
      · intro h
        funext i
        fin_cases i
        · exact congrFun h 1
        · exact congrFun h 0
      · rintro rfl
        rfl
    simp only [mirror, Matrix.of_apply, Matrix.one_apply, e]
  have ex : mirror w.bond = w.bond := by
    ext u v
    simp only [mirror, Weights.bond, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    generalize u 0 = i, u 1 = j, v 0 = k, v 1 = l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [Weights.act]
  exact congrArg₂ (· + ·) ex (congrArg (s • ·) eq)

theorem cut_axial (w : Weights) (s : ℂ) (i j : Fin 3) :
    cut (axial w s) i j = cut w.bond i j := by
  have rep (a b c d : Fin 3) : ![a,b] = ![c,d] ↔ a = c ∧ b = d := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  ext x y
  rw [cut_apply, cut_apply]
  by_cases e : i = j <;> simp [axial, Matrix.one_apply, rep, e]

theorem dipole_span (w : Weights) (s : ℂ) (h₁ : w.r + w.q ≠ 0) (h₂ : w.a - w.b ≠ 0) :
    Spanning (axial w s) dipole := by
  have h := cut_access (axial w s)
  refine ⟨dipole_rigid, ?_⟩
  intro i
  fin_cases i
  · apply ((h 1 0).add (h 2 1)).normalize h₁
    simp only [cut_axial]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cut_apply, Weights.bond, Weights.act, dipole]
    ring
  · apply ((h 0 1).add (h 1 2)).normalize h₁
    simp only [cut_axial]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cut_apply, Weights.bond, Weights.act, dipole]
    ring
  · apply (h 0 0).normalize h₂
    simp only [cut_axial]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cut_apply, Weights.bond, Weights.act, dipole]
  · exact scalar_access _ ⟨0, by simp [dipole]⟩
  · exact scalar_access _ ⟨0, by simp [dipole]⟩

theorem quadrupole_span (w : Weights) (s : ℂ) (h₁ : w.r - w.q ≠ 0)
    (h₂ : w.a + w.b + 2 * w.d ≠ 0) (h₃ : w.e ≠ 0) :
    Spanning (axial w s) quadrupole := by
  have h := cut_access (axial w s)
  refine ⟨quadrupole_rigid, ?_⟩
  intro i
  fin_cases i
  · apply ((h 1 0).sub (h 2 1)).normalize h₁
    simp only [cut_axial]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cut_apply, Weights.bond, Weights.act, quadrupole]
  · apply ((h 0 1).sub (h 1 2)).normalize h₁
    simp only [cut_axial]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cut_apply, Weights.bond, Weights.act, quadrupole]
  · let t := 2 * (w.a + w.b - w.d) / 3
    have unit : Access (axial w s) (t • (1 : Site)) := scalar_access _ ⟨_, rfl⟩
    apply (((h 0 0).sub ((h 1 1).smul 2)).sub unit).normalize
      (div_ne_zero h₂ (by norm_num : (3 : ℂ) ≠ 0))
    simp only [cut_axial]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cut_apply, Weights.bond, Weights.act, quadrupole, t] <;> ring
  · apply (h 2 0).normalize h₃
    simp only [cut_axial]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cut_apply, Weights.bond, Weights.act, quadrupole]
  · apply (h 0 2).normalize h₃
    simp only [cut_axial]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cut_apply, Weights.bond, Weights.act, quadrupole]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
