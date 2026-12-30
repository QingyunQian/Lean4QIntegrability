import Lean4QIntegrability.Core.Blockade.Symmetry
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Model-independent vocabulary shared by elaboration and the final kernel check. -/
open Lean4QIntegrability
open Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ReviewMatrix
variable {ι : Type} [Fintype ι]

/-- A candidate trajectory starts at X and has derivative A(u) V(u) on [0,t]. -/
def trajectory (A : ℝ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) (t : ℝ)
    (V : ℝ → Matrix ι ι ℂ) : Prop :=
  V 0 = X ∧ ∀ u ∈ Icc 0 t, HasDerivWithinAt V (A u * V u) (Icc 0 t) u

/-- Endpoint by choice. To use it, establish existence and uniqueness of the endpoint. -/
noncomputable def evolve (A : ℝ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ :=
  (Classical.epsilon (trajectory A X t)) t

lemma evolve_eq {A : ℝ → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {t : ℝ}
    {V : ℝ → Matrix ι ι ℂ} (hV : trajectory A X t V)
    (unique : ∀ W, trajectory A X t W → W t = V t) :
    evolve A X t = V t :=
  unique (Classical.epsilon (trajectory A X t))
    (Classical.epsilon_spec (show ∃ W, trajectory A X t W from ⟨V, hV⟩))

end ReviewMatrix
