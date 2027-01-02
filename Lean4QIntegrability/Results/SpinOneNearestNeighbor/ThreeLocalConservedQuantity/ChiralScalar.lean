module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperCubic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-!
# The scalar correction shared by dual clock interactions
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Train (Site Endo Config front tail emb)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Clock (cycle act up down)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix
open Super (x xsq fp fm middle mark apply_cycle ud du uu dd cycle_comm)

def p : ℂ := 3 * (1 + x) / 2
def q : ℂ := 3 * (1 - x) / 2

theorem pq : p * q = 3 := by unfold p q; linear_combination -9 / 4 * xsq
theorem pp : p ^ 2 = 3 * x * q := by unfold p q; linear_combination 27 / 4 * xsq
theorem qq : q ^ 2 = -3 * x * p := by unfold p q; linear_combination 27 / 4 * xsq
theorem pm : 2 - p = -x * p := by unfold p; linear_combination 3 / 2 * xsq
theorem qm : 2 - q = x * q := by unfold q; linear_combination 3 / 2 * xsq

structure Dual (b c a k : ℂ) : Prop where
  first : k * b = -3 * x * (c ^ 2 + a * b)
  second : k * c = 3 * x * (b ^ 2 + a * c)

theorem dual {b c a : ℂ} (e : b ^ 3 + c ^ 3 + 2 * a * b * c = 0) (nb : b ≠ 0) :
    ∃ k, Dual b c a k := by
  refine ⟨-3 * x * (c ^ 2 + a * b) / b, div_mul_cancel₀ _ nb, ?_⟩
  field_simp
  linear_combination -x * e

def K (b c : ℂ) := cycle 0 b c

theorem square {b c a k u v : ℂ}
    (r : v ^ 2 = k * u - 3 * a * (2 * b - u)) (s : u ^ 2 = k * v - 3 * a * (2 * c - v)) (e : u * v = 3 * b * c) :
    K u v * K u v = (6 * b * c) • (1 : Bond) + k • K u v -
      (3 * a) • ((2 : ℂ) • K b c - K u v) := by
  apply Columns.pair_ext
  intro i j
  simp only [K, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, apply_cycle, zero_smul, zero_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    ud, du, uu, dd]
  simp only [smul_add, smul_smul, smul_sub, ← sq, r, s, mul_comm v u, e]
  module

theorem cube {b c k u v : ℂ}
    (r : u ^ 3 + v ^ 3 = 6 * b * c * k) (e : u * v = 3 * b * c) :
    K u v * (K u v * K u v) = (9 * b * c) • K u v + (6 * b * c * k) • (1 : Bond) := by
  apply Columns.pair_ext
  intro i j
  simp only [K, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    apply_cycle, zero_smul, zero_add, Matrix.mulVec_add, Matrix.mulVec_smul, ud, du, uu, dd]
  rw [← r, show 9 * b * c = 3 * (u * v) by rw [e]; ring]
  simp only [smul_add, smul_smul]
  module

structure Gap {n : ℕ} (b c a k : ℂ) (L E : Endo n) : Prop where
  square : E * E = (6 * b * c) • (1 : Endo n) + k • E - (3 * a) • ((2 : ℂ) • L - E)
  cube : E * (E * E) = (9 * b * c) • E + (6 * b * c * k) • (1 : Endo n)

theorem pos {b c a k : ℂ} (h : Dual b c a k) :
    Gap b c a k (K b c) (K (b * p) (c * q)) := by
  have e : b * p * (c * q) = 3 * b * c := by linear_combination b * c * pq
  constructor
  · apply square _ _ e
    · rw [mul_pow, qq, ← mul_assoc k, h.first,
        show 2 * b - b * p = b * (2 - p) by ring, pm]
      ring
    · rw [mul_pow, pp, ← mul_assoc k, h.second,
        show 2 * c - c * q = c * (2 - q) by ring, qm]
      ring
  · apply cube _ e
    rw [mul_pow, mul_pow, pow_succ p, pow_succ q, pp, qq]
    linear_combination (3 * x * b ^ 3 - 3 * x * c ^ 3) * pq - 3 * c * h.first - 3 * b * h.second

theorem neg {b c a k : ℂ} (h : Dual b c a k) :
    Gap b c a (-k) (K b c) (K (b * q) (c * p)) := by
  have e : b * q * (c * p) = 3 * b * c := by linear_combination b * c * pq
  constructor
  · apply square _ _ e
    · rw [mul_pow, pp, ← mul_assoc (-k), neg_mul, h.first,
        show 2 * b - b * q = b * (2 - q) by ring, qm]
      ring
    · rw [mul_pow, qq, ← mul_assoc (-k), neg_mul k c, h.second,
        show 2 * c - c * p = c * (2 - p) by ring, pm]
      ring
  · apply cube _ e
    rw [mul_pow, mul_pow, pow_succ p, pow_succ q, pp, qq]
    linear_combination (3 * x * c ^ 3 - 3 * x * b ^ 3) * pq + 3 * c * h.first + 3 * b * h.second

theorem Gap.embed {b c a k : ℂ} {X Y : Bond} (h : Gap b c a k X Y)
    (e : Fin 2 ↪ Fin 3) : Gap b c a k (Op.embed e X) (Op.embed e Y) := by
  constructor
  · rw [← Op.embed_mul, h.square, Op.embed_sub, Op.embed_add, Op.embed_smul, Op.embed_one,
      Op.embed_smul, Op.embed_smul, Op.embed_sub, Op.embed_smul]
  · rw [← Op.embed_mul, ← Op.embed_mul, h.cube, Op.embed_add, Op.embed_smul,
      Op.embed_smul, Op.embed_one]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
