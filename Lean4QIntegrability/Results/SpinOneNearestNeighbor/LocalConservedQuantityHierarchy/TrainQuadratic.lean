module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainCompatible
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainUnitary
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# A polynomial gate for quadratic braid generators

Centering a quadratic generator removes its linear term. The resulting
linear gate has a scalar unitarity product. A single extra braid coefficient
covers both Hecke and Temperley–Lieb representations.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Polynomial

def centered (A : Bond) (d : ℂ) : Bond := A + (-(d / 2)) • (1 : Bond)

structure Quadratic (A : Bond) (l d m : ℂ) : Prop where
  square : A * A = l • (1 : Bond) + d • A
  triple : leftBond A * rightBond A * leftBond A = rightBond A * leftBond A * rightBond A +
    m • (leftBond A - rightBond A)

variable {A : Bond} {l d m : ℂ}

private theorem square_ext {x y : Endo 3} (l d m : ℂ)
    (hx : x * x = l • (1 : Endo 3) + d • x) (hy : y * y = l • (1 : Endo 3) + d • y)
    (t : x * y * x = y * x * y + m • (x - y)) :
    let X := x + (-(d / 2)) • (1 : Endo 3)
    let Y := y + (-(d / 2)) • (1 : Endo 3)
    X * Y * X = Y * X * Y + (m - d ^ 2 / 4) • (X - Y) := by
  dsimp only
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, t, hx, hy]
  module

theorem Quadratic.center (h : Quadratic A l d m) :
    Quadratic (centered A d) (l + d ^ 2 / 4) 0 (m - d ^ 2 / 4) := by
  constructor
  · simp only [centered, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      h.square]
    module
  · have e (f : Fin 2 ↪ Fin 3) :
        Op.embed f A * Op.embed f A = l • (1 : Endo 3) + d • Op.embed f A := by
      rw [← Op.embed_mul, h.square, Op.embed_add, Op.embed_smul, Op.embed_one, Op.embed_smul]
    simp only [centered, leftBond, rightBond, Op.embed_add, Op.embed_smul, Op.embed_one]
    exact square_ext l d m (e _) (e _) h.triple

private theorem quadratic_exchange {x y : Endo 3} (l m : ℂ)
    (hx : x * x = l • (1 : Endo 3)) (hy : y * y = l • (1 : Endo 3))
    (t : x * y * x = y * x * y + m • (x - y)) (a b : ℂ) :
    ((1 + m * a * b) • (1 : Endo 3) + (a - b) • x) * ((1 + a • y) * (1 + b • x)) =
      (1 + b • y) * (1 + a • x) * ((1 + m * a * b) • (1 : Endo 3) + (a - b) • y) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← mul_assoc,
    t, hx, hy]
  module

def pencil (A : Bond) (a b : Poly) : Gate := Matrix.of fun s t =>
  a * C ((1 : Bond) s t) + b * C (A s t)

def linearGate (A : Bond) : Gate := pencil A 1 X

theorem pencil_eval (A : Bond) (a b : Poly) (z : ℂ) :
    specialize (pencil A a b) z = eval z a • (1 : Bond) + eval z b • A := by
  ext s t
  simp [specialize, pencil]

theorem linear_eval (A : Bond) (z : ℂ) : specialize (linearGate A) z = 1 + z • A := by
  simp [linearGate, pencil_eval]

theorem linear_regular (A : Bond) : regular (linearGate A) := by
  unfold regular
  ext s t
  simp [series, linearGate, pencil]

theorem linear_tangent (A : Bond) : PowerSeries.coeff 1 (series (linearGate A)) = A := by
  ext s t
  simp [series, linearGate, pencil]

theorem Quadratic.spectral (h : Quadratic A l 0 m) : Spectral (linearGate A) := by
  have e (f : Fin 2 ↪ Fin 3) : Op.embed f A * Op.embed f A = l • (1 : Endo 3) := by
    rw [← Op.embed_mul, h.square, zero_smul, add_zero, Op.embed_smul, Op.embed_one]
  intro u v
  refine ⟨pencil A (1 + C m * (X * C u) * (X * C v)) (X * C u - X * C v), ?_, fun z => ?_⟩
  · simp [pencil_eval]
  · simp only [pencil_eval, linear_eval, eval_add, eval_one, eval_C, eval_X, eval_mul,
      eval_sub, Braid, leftBond, rightBond, Op.embed_add, Op.embed_smul, Op.embed_one]
    exact quadratic_exchange l m (e _) (e _) h.triple (z * u) (z * v)

theorem Quadratic.compatible (h : Quadratic A l 0 m) (herm : A.IsHermitian) :
    Compatible (linearGate A) := by
  apply compatibility (linear_regular A) h.spectral
  apply unit_of_eval
  intro z
  refine ⟨1 - z ^ 2 * l, ?_⟩
  simp only [linear_eval, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, star_neg, star_star, herm.eq, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h.square]
  module

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
