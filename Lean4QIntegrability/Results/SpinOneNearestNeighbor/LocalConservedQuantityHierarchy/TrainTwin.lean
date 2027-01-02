module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainRealization
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainCurve
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.TwoColor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two-color row with two independent diagonal energies

The two energies need equal squares only. In particular the middle
energy may have the opposite sign. The additive degeneration at
unit modulus for a real energy uses the same polynomial.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Polynomial
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix (Vertex)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.XXC (raw R braid)

namespace Twin

def start (x : Bool → ℂ) : Vertex := ⟨x false, x false, x true, 1, 0, 0, 0⟩

theorem start_eq (x : Bool → ℂ) : (start x).matrix = raw (x false) (x true) 1 := by
  simp [start, raw, Vertex.matrix]

def colors (k : ℂ) (x : Bool → ℂ) (z : ℂ) (i : Bool) := Curve.c k z + x i * Curve.s k z

theorem relations (k : ℂ) (x : Bool → ℂ) (hx : ∀ i, k = x i ^ 2 - 1) (y z : ℂ)
    (hy : Curve.ok k y) (hz : Curve.ok k z) (hm : Curve.ok k (join k y z))
    (hd : 1 + k * y * z ≠ 0) :
    Braid (R (colors k x y) (Curve.s k y))
      (R (colors k x (join k y z)) (Curve.s k (join k y z)))
      (R (colors k x z) (Curve.s k z)) := by
  rw [Braid, ← mul_assoc]
  symm
  obtain ⟨a,b⟩ := Curve.addition hy hz hm hd
  apply braid
  · intro i
    unfold colors
    rw [a, b]
    linear_combination -(Curve.s k y * Curve.s k z) * hx i
  · intro i
    unfold colors
    rw [a, b]
    linear_combination Curve.s k y * Curve.norm hz
  · intro i
    unfold colors
    rw [a, b]
    linear_combination Curve.s k z * Curve.norm hy

def pack (k : ℂ) (x : Bool → ℂ) : Pack :=
  let f := fun i => 1 + C k * X ^ 2 + C (x i) * (2 * X)
  ⟨f false, f false, f true, 2 * X, 0, 0, 1 - C k * X ^ 2⟩

theorem scale (k : ℂ) (x : Bool → ℂ) (z : ℂ) (ok : Curve.ok k z) :
    specialize (pack k x).gate z = (1 - k * z ^ 2) • R (colors k x z) (Curve.s k z) := by
  let A : Vertex := ⟨colors k x z false, colors k x z false, colors k x z true,
    Curve.s k z, 0, 0, 1⟩
  have e : R (colors k x z) (Curve.s k z) = A.matrix := by
    simp [A, Vertex.matrix, R, raw]
  rw [Pack.evaluation, e, ← dilation_eq]
  congr 1
  have e : 1 + k * z ^ 2 = (1 - k * z ^ 2) * Curve.c k z :=
    (mul_div_cancel₀ _ ok).symm
  have f : 2 * z = (1 - k * z ^ 2) * Curve.s k z := (mul_div_cancel₀ _ ok).symm
  simp only [pack, Pack.read, A, colors, dilation]
  congr 1 <;> norm_num <;> simp only [e, f] <;> ring

theorem law (k : ℂ) (x : Bool → ℂ) (hx : ∀ i, k = x i ^ 2 - 1) :
    Law (pack k x).gate k (Curve.ok k) := by
  intro y z hy hz hm hd
  rw [scale k x _ hy, scale k x _ hz, scale k x _ hm]
  exact (relations k x hx y z hy hz hm hd).scale _ _ _

theorem realization (k : ℂ) (x : Bool → ℂ) (hx : ∀ i, k = x i ^ 2 - 1)
    (real : ∀ i, star (x i) = x i) : Realization (start x) := by
  have at₀ : specialize (pack k x).gate 0 = 1 := by
    rw [Pack.evaluation, ← initial_eq]
    congr 1
    simp [pack, Pack.read, initial]
  have hr : star k = k := by rw [hx false]; simp [real]
  refine ⟨(pack k x).gate, 2, 0, regular_of_value at₀,
    (law k x hx).compatible at₀ (Curve.local_ok _) ?_, by norm_num, ?_⟩
  · apply Filter.Eventually.of_forall
    intro z
    rw [Pack.evaluation, Pack.evaluation, adjoint_eq]
    congr 1
    simp [reflectV, Pack.read, pack, real, hr]
  · rw [Pack.coefficient, ← firstOrder_eq]
    congr 1
    simp only [Pack.read, pack, firstOrder, start]
    congr 1 <;> norm_num [first_coeff, derivative_mul, derivative_pow] <;> ring

end Twin
end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
