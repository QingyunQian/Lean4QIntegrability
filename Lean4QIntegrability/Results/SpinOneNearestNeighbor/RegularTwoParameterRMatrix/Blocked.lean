module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Temperley
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Block
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Blocking alternating site and bond gates

The two overlapping blocks use five gates in order, a field at each site
and the same interaction on each bond. Only the two adjacent Temperley–Lieb
relations and commutation of overlapping interactions are hypotheses.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.TL

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
  (embed_site commute_site_embed)
open scoped Matrix.Norms.Operator

noncomputable section

abbrev Local := Matrix (Fin 3) (Fin 3) ℂ
abbrev Triple := Op (Fin 3) (Fin 3)

theorem Neighbors.embed {A B : Bond} {d m : ℂ} (h : Neighbors A B d m)
    (e : Fin 2 ↪ Fin 3) : Neighbors (Op.embed e A) (Op.embed e B) d m := by
  constructor
  all_goals simp only [← Op.embed_mul, h.aa, h.bb, h.aba, h.bab, Op.embed_smul]

theorem sites (V : Local) (i j : Fin 3) : Commute (Op.site V i) (Op.site V j) := by
  rw [Commute, SemiconjBy, Op.site, Op.site, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext k
  simp only [Function.update_apply]
  split_ifs <;> simp

def blocked (V : Local) (A : Bond) (k d : ℂ) : ℂ → Bond :=
  block (gate k d (Op.site V 0)) (gate k d A) (gate k d (Op.site V 1))

theorem blocked_braid {V : Local} {A : Bond} {k d m : ℂ}
    (left : Neighbors (Op.site V 0) A d m) (right : Neighbors (Op.site V 1) A d m)
    (comm : Commute (leftBond A) (rightBond A)) (hk : k ^ 2 = (d / 2) ^ 2 - m) :
    AdditiveBraid (blocked V A k d) := by
  let e := Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3)
  let f := Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)
  have gap₁ : Commute (Op.site V (0 : Fin 3)) (rightBond A) :=
    commute_site_embed f V A (by decide)
  have gap₂ : Commute (leftBond A) (Op.site V (2 : Fin 3)) :=
    (commute_site_embed e V A (i := 2) (by decide)).symm
  have h₁ := left.embed e
  have h₂ := right.embed e
  have h₃ := left.embed f
  have h₄ := right.embed f
  simp only [embed_site] at h₁ h₂ h₃ h₄
  intro x y
  have h := block_braid (gate k d (Op.site V (0 : Fin 3))) (gate k d (leftBond A))
    (gate k d (Op.site V (1 : Fin 3))) (gate k d (rightBond A))
    (gate k d (Op.site V (2 : Fin 3))) x y
    (commute (sites _ _ _) _ _) (commute gap₁ _ _) (commute (sites _ _ _) _ _)
    (commute comm _ _) (commute gap₂ _ _) (commute (sites _ _ _) _ _)
    (braid h₁.swap hk _ _) (braid h₂ hk _ _) (braid h₃.swap hk _ _) (braid h₄ hk _ _)
  simp only [blocked, block, gate, leftBond, rightBond, Op.embed_mul, Op.embed_add,
    Op.embed_smul, Op.embed_one, embed_site]
  exact h

def derivative (V : Local) (A : Bond) (d : ℂ) : Bond :=
  A + A + Op.site V 0 + Op.site V 1 + (-2 * d) • (1 : Bond)

theorem solution {V : Local} {A : Bond} {k d m : ℂ}
    (left : Neighbors (Op.site V 0) A d m) (right : Neighbors (Op.site V 1) A d m)
    (comm : Commute (leftBond A) (rightBond A)) (hk : k ^ 2 = (d / 2) ^ 2 - m) :
    Solution (blocked V A k d) (derivative V A d) where
  analytic z := (((analytic k d A z).mul (analytic k d _ z)).mul
    (analytic k d _ z)).mul (analytic k d A z)
  regular := by simp [blocked, block]
  braid := blocked_braid left right comm hk
  tangent := by
    have h := tangent k d A
    have hh := ((h.mul (tangent k d (Op.site V 0))).mul (tangent k d (Op.site V 1))).mul h
    convert hh using 1
    · rfl
    · rfl
    simp only [derivative, Pi.mul_apply, gate_zero, one_mul, mul_one]
    module

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.TL
