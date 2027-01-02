module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainRealization
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.StationarySolution
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial rows from multiplicative nineteen-vertex solutions

Use the Cayley coordinate near zero and clear the denominators of all
seven entries by a common polynomial factor.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix (Vertex)
open Polynomial Filter Topology

def ratio (z : ℂ) := (1 + z) / (1 - z)

theorem ratio_join (x y : ℂ) (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0)
    (hm : 1 - join 1 x y ≠ 0) (hd : 1 + 1 * x * y ≠ 0) :
    ratio (join 1 x y) = ratio x * ratio y := by
  have e : join 1 x y * (1 + 1 * x * y) = x + y := div_mul_cancel₀ _ hd
  unfold ratio
  rw [div_mul_div_comm, div_eq_div_iff hm (mul_ne_zero hx hy)]
  linear_combination 2 * e

theorem multiplicative (w : Pack) (n : ℕ) (v : ℂ → Vertex)
    (scale : ∀ z, 1 - z ≠ 0 → w.read (eval z) = dilation (v (ratio z)) ((1 - z) ^ n))
    (real : ∀ z, reflectV (v z) = v (star z))
    (init : v 1 = initial)
    (braid : ∀ x y, Vertex.Checks (v x) (v (x * y)) (v y))
    (D : Vertex) (a : ℂ) (ha : a ≠ 0)
    (d : w.read (fun p => p.coeff 1) = firstOrder D a (-(n : ℂ))) : Realization D := by
  have at_z (z : ℂ) (h : 1 - z ≠ 0) :
      specialize w.gate z = (1 - z) ^ n • (v (ratio z)).matrix := by
    rw [Pack.evaluation, scale z h, dilation_eq]
  have at₀ : specialize w.gate 0 = 1 := by
    rw [at_z 0 (by simp)]
    simp [ratio, init, initial_eq]
  have law : Law w.gate 1 (fun z => 1 - z ≠ 0) := by
    intro x y hx hy hm hd
    rw [at_z _ hx, at_z _ hy, at_z _ hm, ratio_join x y hx hy hm hd]
    apply Braid.scale
    rw [Braid, ← mul_assoc, mul_comm (ratio x)]
    symm
    apply Vertex.braid _ _ _ (braid _ _)
    rw [mul_comm]
    exact braid _ _
  have g : ∀ᶠ z in 𝓝 (0 : ℂ), 1 - z ≠ 0 :=
    (show ContinuousAt (fun z : ℂ => 1 - z) 0 by fun_prop).eventually_ne (by simp)
  have g' : ∀ᶠ z in 𝓝 (0 : ℂ), 1 - -z ≠ 0 :=
    (show ContinuousAt (fun z : ℂ => 1 - -z) 0 by fun_prop).eventually_ne (by simp)
  refine ⟨w.gate, a, -(n : ℂ), regular_of_value at₀, law.compatible at₀ g ?_, ha, ?_⟩
  · filter_upwards [g'] with z hz
    have hz' : 1 - -star z ≠ 0 := by simpa using star_ne_zero.mpr hz
    rw [at_z _ hz', at_z _ hz, Matrix.conjTranspose_smul, adjoint_eq, real]
    simp [ratio]
  · rw [Pack.coefficient, d, firstOrder_eq]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
