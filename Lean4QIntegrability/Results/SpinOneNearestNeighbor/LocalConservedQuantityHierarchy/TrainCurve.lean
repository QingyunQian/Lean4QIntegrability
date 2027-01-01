module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainCayley
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Rational coordinates on a conic

The addition identities are polynomial after clearing one common
denominator. They include the additive degeneration at k = 0.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Filter Topology

namespace Curve

def ok (k z : ℂ) := 1 - k * z ^ 2 ≠ 0
def c (k z : ℂ) := (1 + k * z ^ 2) / (1 - k * z ^ 2)
def s (k z : ℂ) := (2 * z) / (1 - k * z ^ 2)

theorem local_ok (k : ℂ) : ∀ᶠ z in 𝓝 (0 : ℂ), ok k z :=
  (show ContinuousAt (fun z : ℂ => 1 - k * z ^ 2) 0 by fun_prop).eventually_ne (by simp)

theorem norm {k z : ℂ} (h : ok k z) : c k z ^ 2 - k * s k z ^ 2 = 1 := by
  unfold c s
  rw [div_pow, div_pow, ← mul_div_assoc, ← sub_div, div_eq_iff (pow_ne_zero 2 h)]
  ring

theorem addition {k x y : ℂ} (hx : ok k x) (hy : ok k y) (hm : ok k (join k x y))
    (hd : 1 + k * x * y ≠ 0) :
    c k (join k x y) = c k x * c k y + k * s k x * s k y ∧
    s k (join k x y) = c k x * s k y + s k x * c k y := by
  let z := join k x y
  let d := 1 + k * x * y
  have e : z * d = x + y := div_mul_cancel₀ _ hd
  have t : (1 - k * z ^ 2) * d ^ 2 = (1 - k * x ^ 2) * (1 - k * y ^ 2) := by
    dsimp only [d] at *
    linear_combination -k * (z * (1 + k * x * y) + (x + y)) * e
  have A : (1 + k * z ^ 2) * d ^ 2 =
      (1 + k * x ^ 2) * (1 + k * y ^ 2) + k * (2 * x) * (2 * y) := by
    dsimp only [d] at *
    linear_combination k * (z * (1 + k * x * y) + (x + y)) * e
  have B : 2 * z * d ^ 2 =
      (1 + k * x ^ 2) * (2 * y) + (2 * x) * (1 + k * y ^ 2) := by
    dsimp only [d] at *
    linear_combination 2 * (1 + k * x * y) * e
  constructor
  · unfold c s
    rw [← mul_div_assoc k, div_mul_div_comm, div_mul_div_comm, ← add_div,
      div_eq_div_iff hm (mul_ne_zero hx hy), ← t, ← A]
    ring
  · unfold c s
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div,
      div_eq_div_iff hm (mul_ne_zero hx hy), ← t, ← B]
    ring

end Curve
end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
