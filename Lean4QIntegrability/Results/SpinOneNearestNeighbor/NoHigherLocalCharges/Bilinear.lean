module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.FourEntries
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Reduction
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialDensity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Absence of higher local charges for BLBQ with a single-ion field

Write x and y for the two registered exchange weights. Outside x = y,
the four outer entries force 12 y h = (x+y)(x+3y) and
y(x+y)(x+3y) = 0. The zero-y case would also force x = 0.
The dipole frame applies if x is nonzero, the quadrupole frame otherwise.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.NoHigherLocalCharges (Satisfies)
open Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond splitBond_generates)
open Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
  (Weights weights standard)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

def bl (x y h : ℂ) : Weights :=
  ⟨x + y + 3 * h / 2, -x + y + 3 * h / 2, 2 * y - 3 * h / 2, x + y, x - y, 2 * y⟩

theorem bl_test (x y h : ℂ) (ne : x ≠ y)
    (z : (bl x y h).p₂ = 0 ∧ (bl x y h).e * (bl x y h).p₁ + (bl x y h).q * (bl x y h).p₆ = 0) :
    h = 0 ∧ (x = -y ∨ x = -3 * y) := by
  simp only [bl, Weights.p₁, Weights.p₂, Weights.p₆] at z
  have diff : x - y ≠ 0 := sub_ne_zero.mpr ne
  have eq : 12 * h * y = (x + y) * (x + 3 * y) := by
    apply mul_right_cancel₀ diff
    linear_combination z.1
  have e : y * ((x + y) * (x + 3 * y)) = 0 := by
    apply mul_right_cancel₀ diff
    linear_combination (z.2 - (x + y) * z.1) / 4
  have hy : y ≠ 0 := by
    rintro rfl
    simp [ne] at eq
  have g := (mul_eq_zero.mp e).resolve_left hy
  rw [g] at eq
  refine ⟨by simpa [hy] using eq, ?_⟩
  simpa only [mul_eq_zero, add_eq_zero_iff_eq_neg, neg_mul] using g

theorem bl_span (x y h s : ℂ) (ne : x ≠ y) :
    ∃ G, Spanning (axial (bl x y h) s) G := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun eq => ne (hx.trans eq.symm)
    refine ⟨_, quadrupole_span _ _ ?_ ?_ ?_⟩
    · change x + y - (x - y) ≠ 0
      rw [show x + y - (x - y) = 2 * y by ring]
      exact mul_ne_zero two_ne_zero hy
    · change (x + y + 3 * h / 2) + (-x + y + 3 * h / 2) + 2 * (2 * y - 3 * h / 2) ≠ 0
      convert mul_ne_zero (by norm_num : (6 : ℂ) ≠ 0) hy using 1
      ring
    · exact mul_ne_zero two_ne_zero hy
  · refine ⟨_, dipole_span _ _ ?_ ?_⟩
    · change x + y + (x - y) ≠ 0
      rw [show x + y + (x - y) = 2 * x by ring]
      exact mul_ne_zero two_ne_zero hx
    · change x + y + 3 * h / 2 - (-x + y + 3 * h / 2) ≠ 0
      convert mul_ne_zero two_ne_zero hx using 1
      ring

theorem bl_split (p : Parameters) {x y : ℝ} (hk : p.K = blbqExchange x y) (hv : onlyV5 p) :
    ∃ s : ℂ, splitBond p = axial (bl x y (p.v 4)) s := by
  have ax : scaledAxial p 1 x x (y / 3) y (2 * y) (p.v 4) := by
    refine ⟨?_, by simp, hv⟩
    rw [hk]
    simp [axialExchange, blbqExchange]
  have eq : weights x x (y / 3) y (2 * y) (p.v 4) = bl x y (p.v 4) := by
    unfold weights bl
    push_cast
    congr 1 <;> ring
  rw [standard p ax, eq, Complex.ofReal_one, one_smul]
  exact ⟨_, rfl⟩

theorem bl_negative (p : Parameters) (hp : blbqDNegative p) :
    Satisfies (periodic.family p) := by
  obtain ⟨x,y,hk,hv,ne,exclude⟩ := hp
  have diff : (x : ℂ) ≠ y := by exact_mod_cast ne
  obtain ⟨s,eq⟩ := bl_split p hk hv
  obtain ⟨G,span⟩ := bl_span x y (p.v 4) s diff
  have gen := splitBond_generates p
  rw [eq] at gen
  apply no_higher p gen (mirror_axial _ _) span
  apply obstructed
  intro z
  have f : p.v 4 = 0 ∧ (x = -y ∨ x = -3 * y) := by
    exact_mod_cast bl_test x y (p.v 4) diff z
  obtain ⟨h₁,h₂⟩ := exclude.resolve_left (not_not.mpr f.1)
  exact f.2.elim h₁ h₂

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
