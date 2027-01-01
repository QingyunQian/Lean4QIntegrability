module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainRealization
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainCurve
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.FusionSolution
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Polynomial realization of the fusion conic

The common denominator is squared in the seven entries. The first
derivative has twice the chosen spectral speed independently of q.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Polynomial
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix (Vertex)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Fusion (checks start)

namespace Fused

def curvature (q : ℂ) := (q ^ 2 / 2) ^ 2 - q ^ 2

def Xc (q z : ℂ) := Curve.c (curvature q) z - q ^ 2 / 2 * Curve.s (curvature q) z

def v (q t z : ℂ) := Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Fusion.row q t (Xc q z) (Curve.s (curvature q) z)

theorem conic (q z : ℂ) (hz : Curve.ok (curvature q) z) :
    Xc q z ^ 2 + q ^ 2 * Curve.s (curvature q) z * (Xc q z + Curve.s (curvature q) z) = 1 := by
  unfold Xc
  have h := Curve.norm hz
  unfold curvature at *
  linear_combination h

theorem relations (q t x y : ℂ) (hs : t ^ 2 = 1)
    (hx : Curve.ok (curvature q) x) (hy : Curve.ok (curvature q) y)
    (hm : Curve.ok (curvature q) (join (curvature q) x y)) (hd : 1 + curvature q * x * y ≠ 0) :
    Vertex.Checks (v q t x) (v q t (join (curvature q) x y)) (v q t y) := by
  obtain ⟨h₁,h₂⟩ := Curve.addition hx hy hm hd
  let k := curvature q
  have e : Xc q (join k x y) = Xc q x * Xc q y - q ^ 2 * Curve.s k x * Curve.s k y := by
    unfold Xc k
    rw [h₁, h₂]
    unfold curvature
    ring
  have f : Curve.s k (join k x y) = Xc q x * Curve.s k y + Curve.s k x * Xc q y +
      q ^ 2 * Curve.s k x * Curve.s k y := by
    unfold Xc k
    rw [h₂]
    ring
  unfold v
  rw [e, f]
  exact checks _ _ _ _ _ _ hs (conic q x hx) (conic q y hy)

def pack (q t : ℂ) : Pack :=
  let k := C (curvature q)
  let d := 1 - k * X ^ 2
  let u := 2 * X
  let x := 1 + k * X ^ 2 - C (q ^ 2 / 2) * u
  ⟨x * (x + u), d ^ 2, d ^ 2 - u * x, C t * u * x, C q * u * d,
    u * (x + C q ^ 2 * u), x * d⟩

theorem scale (q t z : ℂ) (ok : Curve.ok (curvature q) z) :
    specialize (pack q t).gate z = (1 - curvature q * z ^ 2) ^ 2 • (v q t z).matrix := by
  rw [Pack.evaluation, ← dilation_eq]
  congr 1
  let k := curvature q
  have e : 1 + k * z ^ 2 = (1 - k * z ^ 2) * Curve.c k z :=
    (mul_div_cancel₀ _ ok).symm
  have f : 2 * z = (1 - k * z ^ 2) * Curve.s k z := (mul_div_cancel₀ _ ok).symm
  simp only [pack, Pack.read, v, Xc, Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Fusion.row, dilation]
  dsimp only [k] at e f
  congr 1 <;> norm_num <;> simp only [e, f] <;> ring

theorem law (q t : ℂ) (ht : t ^ 2 = 1) :
    Law (pack q t).gate (curvature q) (Curve.ok (curvature q)) := by
  intro x y hx hy hm hd
  rw [scale q t _ hx, scale q t _ hy, scale q t _ hm]
  apply Braid.scale
  rw [Braid, ← mul_assoc]
  symm
  apply Vertex.braid
  · have e : join (curvature q) y x = join (curvature q) x y := by unfold join; ring
    rw [← e]
    exact relations _ _ _ _ ht hy hx (by rwa [e])
      (by simpa [mul_comm, mul_assoc, mul_left_comm] using hd)
  · exact relations _ _ _ _ ht hx hy hm hd

theorem realization (q t : ℂ) (ht : t ^ 2 = 1) (hr : star q = q) (hr' : star t = t) :
    Realization (start q t) := by
  have at₀ : specialize (pack q t).gate 0 = 1 := by
    rw [Pack.evaluation, ← initial_eq]
    congr 1
    simp [pack, Pack.read, initial]
  have real : star (curvature q) = curvature q := by simp [curvature, hr]
  refine ⟨(pack q t).gate, 2, 0, regular_of_value at₀,
    (law q t ht).compatible at₀ (Curve.local_ok _) ?_, by norm_num, ?_⟩
  · apply Filter.Eventually.of_forall
    intro z
    rw [Pack.evaluation, Pack.evaluation, adjoint_eq]
    congr 1
    simp [reflectV, Pack.read, pack, real, hr, hr', mul_assoc]
  · rw [Pack.coefficient, ← firstOrder_eq]
    congr 1
    simp only [Pack.read, pack, firstOrder, start]
    congr 1 <;> norm_num [first_coeff, derivative_mul, derivative_pow] <;> ring

end Fused
end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
