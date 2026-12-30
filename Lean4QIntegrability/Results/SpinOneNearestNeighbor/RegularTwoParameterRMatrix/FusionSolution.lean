module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Fusion
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.VertexAnalysis
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Spectral
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# An entire nineteen-vertex solution for HYC6 and ZF

Use the complex frequency k with k² = q⁴/4 - q². The variables of the
conic are x = C - q² S/2 and u = S. The sign s of the single exchange
is independent of the conversion amplitude q.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Fusion

open Spectral
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix.Norms.Operator

noncomputable section

def L (k q : ℂ) := F k (-(q ^ 2 / 2))

def curve (k q s z : ℂ) := row q s (L k q z) (S k z)

def start (q s : ℂ) : Vertex :=
  ⟨1 - q ^ 2, 0, -1, s, q, 1, -(q ^ 2 / 2)⟩

theorem start_eq (q s : ℂ) :
    (start q s).matrix = (-(q ^ 2 / 2)) • (1 : Bond) +
      (Weights.mk (1 - q ^ 2 / 2) (q ^ 2 / 2) (q ^ 2 / 2 - 1) s q 1).bond := by
  unfold Vertex.matrix start
  congr 3 <;> ring

theorem on_conic (k q z : ℂ) (hk : k ^ 2 = (q ^ 2 / 2) ^ 2 - q ^ 2) :
    L k q z ^ 2 + q ^ 2 * S k z * (L k q z + S k z) = 1 := by
  unfold L F
  linear_combination Spectral.norm k z + S k z ^ 2 * hk

theorem along (k q s : ℂ) (hk : k ^ 2 = (q ^ 2 / 2) ^ 2 - q ^ 2)
    (hs : s ^ 2 = 1) (z w : ℂ) :
    Vertex.Checks (curve k q s z) (curve k q s (z + w)) (curve k q s w) := by
  have h₁ : L k q (z + w) = L k q z * L k q w - q ^ 2 * S k z * S k w := by
    simp only [L, F, C_add, S_add, hk]
    ring
  have h₂ : S k (z + w) = L k q z * S k w + S k z * L k q w + q ^ 2 * S k z * S k w := by
    simp only [L, F, S_add]
    ring
  unfold curve
  rw [h₁, h₂]
  exact checks _ _ _ _ _ _ hs (on_conic _ _ _ hk) (on_conic _ _ _ hk)

theorem solution (k q s : ℂ) (hk : k ^ 2 = (q ^ 2 / 2) ^ 2 - q ^ 2) (hs : s ^ 2 = 1) :
    Solution (fun z => (curve k q s z).matrix) (start q s).matrix where
  analytic z := by
    have x := F_analytic k (-(q ^ 2 / 2)) z
    have u := S_analytic k z
    exact Vertex.analytic (curve k q s) z (x.mul (x.add u)) analyticAt_const
      (analyticAt_const.sub (u.mul x)) ((analyticAt_const.mul u).mul x)
      (analyticAt_const.mul u) (u.mul (x.add (analyticAt_const.mul u))) x
  regular := by
    simpa [curve, row, L] using Vertex.regular
  braid z w := by
    apply Vertex.braid _ _ _ (along k q s hk hs z w)
    rw [add_comm z w]
    exact along k q s hk hs w z
  tangent := by
    have x := F_tangent k (-(q ^ 2 / 2))
    have u := S_tangent k
    apply Vertex.tangent (curve k q s) (start q s)
    · convert x.mul (x.add u) using 1 <;> first | rfl | (simp [start]; ring)
    · exact hasDerivAt_const _ _
    · convert (u.mul x).const_sub (1 : ℂ) using 1 <;> first | rfl | simp [start]
    · convert (u.const_mul s).mul x using 1 <;> first | rfl | simp [start]
    · convert u.const_mul q using 1 <;> first | rfl | simp [start]
    · convert u.mul (x.add (u.const_mul (q ^ 2))) using 1 <;> first | rfl | simp [start]
    · exact x

theorem exists_solution (q s : ℂ) (hs : s ^ 2 = 1) :
    ∃ M : ℂ → Bond, Solution M (start q s).matrix := by
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq ((q ^ 2 / 2) ^ 2 - q ^ 2)
    (by decide : 0 < 2)
  exact ⟨_, solution k q s hk hs⟩

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Fusion
