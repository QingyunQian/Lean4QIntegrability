module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Spectral
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Difference
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Temperley–Lieb gates with a free normalization

Allow the sandwich rule ABA = m A as well as the square rule A² = d A.
The same gate handles a rank-one spin contraction and the alternating
clock and field operators in the three-state Potts chain.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.TL

open Spectral
open scoped Matrix.Norms.Operator

noncomputable section

variable {M : Type} [Ring M] [Algebra ℂ M]

structure Neighbors (A B : M) (d m : ℂ) : Prop where
  aa : A * A = d • A
  bb : B * B = d • B
  aba : A * B * A = m • A
  bab : B * A * B = m • B

theorem Neighbors.swap {A B : M} {d m : ℂ} (h : Neighbors A B d m) : Neighbors B A d m :=
  ⟨h.bb, h.aa, h.bab, h.aba⟩

def gate (k d : ℂ) (A : M) (z : ℂ) : M :=
  F k (-(d / 2)) z • (1 : M) + S k z • A

@[simp] theorem gate_zero (k d : ℂ) (A : M) : gate k d A 0 = 1 := by simp [gate]

theorem commute {A B : M} (h : Commute A B) (k d x y : ℂ) :
    Commute (gate k d A x) (gate k d B y) := by
  unfold gate
  exact ((Commute.one_left _).smul_left _).add_left
    (((Commute.one_right _).smul_right _).add_right (h.smul_right _) |>.smul_left _)

theorem braid {A B : M} {k d m : ℂ} (h : Neighbors A B d m) (hk : k ^ 2 = (d / 2) ^ 2 - m)
    (z w : ℂ) :
    gate k d A z * gate k d B (z + w) * gate k d A w =
    gate k d B w * gate k d A (z + w) * gate k d B z := by
  let b := -(d / 2)
  have h₁ : F k b (z + w) = F k b z * F k b w - m * S k z * S k w := by
    simp only [b, F, C_add, S_add, hk]
    ring
  have h₂ : S k (z + w) =
      F k b z * S k w + S k z * F k b w + d * S k z * S k w := by
    simp only [b, F, S_add]
    ring
  unfold gate
  rw [h₁, h₂]
  simp only [b, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    h.aa, h.bb, h.aba, h.bab]
  module

theorem analytic (k d : ℂ) (A : Bond) (z : ℂ) : AnalyticAt ℂ (gate k d A) z :=
  ((F_analytic _ _ z).smul analyticAt_const).add ((S_analytic _ z).smul analyticAt_const)

theorem tangent (k d : ℂ) (A : Bond) :
    HasDerivAt (gate k d A) (A + (-(d / 2)) • (1 : Bond)) 0 := by
  have h := ((F_tangent k (-(d / 2))).smul_const (1 : Bond)).add ((S_tangent k).smul_const A)
  rw [one_smul, add_comm _ A] at h
  exact h

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.TL
