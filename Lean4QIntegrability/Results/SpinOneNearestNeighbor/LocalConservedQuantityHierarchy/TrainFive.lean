module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainMultiplicative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A polynomial row for HYC5
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Polynomial
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix (Vertex)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Stationary

def poly₅ (s : ℂ) : Pack :=
  let u := (1 + X : Poly)
  let v := (1 - X : Poly)
  let diff := u ^ 4 - v ^ 4
  let f := 4 * v ^ 4 - u ^ 4
  ⟨C (1/3) * u * f * v, C (1/3) * u * (2 * v ^ 4 + u ^ 4) * v, u ^ 3 * v ^ 3, 0,
    C (s/3) * u ^ 2 * diff, C (2/3) * u * diff * v, C (1/3) * f * v ^ 2⟩

theorem realize₅ (s : ℂ) (hs : s ^ 2 = 2) (real : star s = s) :
    Realization (start₅ s) := by
  refine multiplicative (poly₅ s) 6 (five s) ?_ ?_ ?_ (fun x y => five_checks s x y hs)
    _ (16 / 3) (by norm_num) ?_
  · intro z hz
    simp only [Pack.read, poly₅, ratio, dilation, five]
    congr 1 <;> norm_num <;> field_simp
  · intro z
    simp [reflectV, five, real, mul_comm, mul_left_comm, mul_assoc]
  · norm_num [five, initial]
  · simp only [Pack.read, poly₅, firstOrder, start₅]
    congr 1 <;>
      norm_num [first_coeff, derivative_mul, derivative_pow]
    ring

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
