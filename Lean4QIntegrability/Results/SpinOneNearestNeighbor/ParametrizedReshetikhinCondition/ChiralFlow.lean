module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# A local real flow on the chiral integrability curve
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral.Parametric

open scoped ContDiff
open Set

noncomputable section

def flow (t l : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (3*t*l*Real.sin p.2,3*t*Real.sin p.1)

def level (l : ℝ) (p : ℝ × ℝ) := Real.cos p.1 - l*Real.cos p.2

theorem velocity (t l : ℝ) (n : ℕ) : ContDiff ℝ n (flow t l) := by
  unfold flow
  fun_prop

variable {t l : ℝ} {p : ℝ → ℝ × ℝ} {s : Set ℝ}

theorem smooth (h : ∀ u ∈ s, HasDerivAt p (flow t l (p u)) u) (op : IsOpen s) :
    ContDiffOn ℝ ∞ p s := by
  have diff : DifferentiableOn ℝ p s := fun u hu => (h u hu).differentiableAt.differentiableWithinAt
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr diff.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen op]
    refine ⟨diff,by simp,?_⟩
    exact ((velocity t l n).comp_contDiffOn ih).congr fun u hu => (h u hu).deriv

theorem coords {u : ℝ} (h : HasDerivAt p (flow t l (p u)) u) :
    HasDerivAt (fun x => (p x).1) (3*t*l*Real.sin (p u).2) u ∧
    HasDerivAt (fun x => (p x).2) (3*t*Real.sin (p u).1) u := by
  constructor
  · exact (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt u h
  · exact (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt u h

theorem stays {u : ℝ} (h : HasDerivAt p (flow t l (p u)) u) :
    HasDerivAt (fun x => level l (p x)) 0 u := by
  obtain ⟨a,b⟩ := coords h
  convert a.cos.sub (b.cos.const_mul l) using 1
  · rfl
  · ring

theorem integral_curve (t l a b : ℝ) (e : Real.cos a = l * Real.cos b) :
    ∃ p : ℝ → ℝ × ℝ, p 0 = (a,b) ∧ ∃ ε : ℝ, 0 < ε ∧
      ContDiffOn ℝ ∞ p (Ioo (-ε) ε) ∧
      ∀ u ∈ Ioo (-ε) ε, HasDerivAt p (flow t l (p u)) u ∧
        Real.cos (p u).1 = l * Real.cos (p u).2 := by
  have hd : ContDiffAt ℝ 1 (flow t l) (a,b) := (velocity t l 1).contDiffAt
  obtain ⟨p,pp,ε,pos,h⟩ := hd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  rw [zero_sub, zero_add] at h
  refine ⟨p,pp,ε,pos,smooth h isOpen_Ioo,fun u hu => ⟨h u hu,?_⟩⟩
  have eq : level l (p u) = level l (p 0) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun x => level l (p x)) isPreconnected_Ioo
      (fun x hx => (stays (h x hx)).differentiableAt.differentiableWithinAt)
      (fun {_} hx => (stays (h _ hx)).deriv) hu ⟨neg_lt_zero.mpr pos,pos⟩
  rw [pp, level, level] at eq
  exact sub_eq_zero.mp (eq.trans (sub_eq_zero.mpr e))

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral.Parametric
