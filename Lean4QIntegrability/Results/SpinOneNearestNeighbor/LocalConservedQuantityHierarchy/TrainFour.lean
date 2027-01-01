module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainMultiplicative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A polynomial row for HYC4
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Polynomial
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix (Vertex)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Stationary

def poly₄ (s : ℂ) : Pack :=
  let u := (1 + X : Poly)
  let v := (1 - X : Poly)
  let diff := u ^ 4 - v ^ 4
  let f := v ^ 4 - C s ^ 2 * diff
  ⟨f * v ^ 4, u ^ 4 * v ^ 4, u ^ 2 * v ^ 2 * (v ^ 4 + C s ^ 4 * diff), 0,
    C s * u ^ 3 * diff * v, C s ^ 2 * u ^ 4 * diff, u * f * v ^ 3⟩

theorem realize₄ (s : ℂ) (hs : s ^ 4 = 1 - s ^ 2) (real : star s = s) (h : ℂ) (hh : h ≠ 0) :
    Realization (start₄ s h) := by
  refine multiplicative (poly₄ s) 8 (four s) ?_ ?_ ?_ (fun x y => four_checks s x y hs)
    _ (8 / h) (by exact div_ne_zero (by norm_num) hh) ?_
  · intro z hz
    simp only [Pack.read, poly₄, ratio, dilation, four]
    congr 1 <;> norm_num <;> field_simp
  · intro z
    simp [reflectV, four, real, mul_assoc]
  · norm_num [four, initial]
  · simp only [Pack.read, poly₄, firstOrder, start₄]
    congr 1 <;>
      norm_num [first_coeff, derivative_mul, derivative_pow] <;> field_simp <;> ring

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
