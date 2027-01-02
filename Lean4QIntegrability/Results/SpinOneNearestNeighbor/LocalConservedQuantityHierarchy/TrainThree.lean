module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainMultiplicative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A polynomial row for HYC3
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Polynomial
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix (Vertex)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Stationary

def poly₃ (s : ℂ) : Pack :=
  let u := (1 + X : Poly)
  let v := (1 - X : Poly)
  ⟨(2 * v - u) * v, u * v, u * v, 0, C s * u * (u - v), u * (u - v), (2 * v - u) * v⟩

theorem realize₃ (s : ℂ) (hs : s ^ 2 = 1) (real : star s = s) :
    Realization (start₃ s) := by
  refine multiplicative (poly₃ s) 2 (three s) ?_ ?_ ?_ (fun x y => three_checks s x y hs)
    _ (2) (by norm_num) ?_
  · intro z hz
    simp only [Pack.read, poly₃, ratio, dilation, three]
    congr 1 <;> norm_num <;> field_simp <;> ring
  · intro z
    simp [reflectV, three, real, mul_assoc]
  · norm_num [three, initial]
  · simp only [Pack.read, poly₃, firstOrder, start₃]
    congr 1 <;>
      norm_num [first_coeff, derivative_mul, derivative_pow]
    ring

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
