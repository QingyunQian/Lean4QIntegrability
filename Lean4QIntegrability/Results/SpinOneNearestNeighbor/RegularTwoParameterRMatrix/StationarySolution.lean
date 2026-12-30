module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.StationaryRows
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.VertexAnalysis
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponential parametrizations for three spin-one solutions

Substitute x = exp(kz) in the multiplicative braid identities and evaluate
all seven independent derivatives. In the fourth family the rate h/4 is
left free for the later specialization to the golden ratio.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Stationary

open scoped Matrix.Norms.Operator

noncomputable section

def arg (k z : ℂ) := Complex.exp (k * z)

def curve (v : ℂ → Vertex) (k z : ℂ) := v (arg k z)

def bare (v : ℂ → Vertex) (k z : ℂ) : Bond := (curve v k z).matrix

@[simp] theorem arg_zero (k : ℂ) : arg k 0 = 1 := by simp [arg]

private theorem constant (z v : ℂ) : AnalyticAt ℂ (fun _ => v) z := analyticAt_const

theorem analytic (k z : ℂ) : AnalyticAt ℂ (arg k) z :=
  (analyticAt_const.mul analyticAt_id).cexp

theorem derivative (k : ℂ) : HasDerivAt (arg k) k 0 := by
  convert ((hasDerivAt_id' (0 : ℂ)).const_mul k).cexp using 1 <;> first | rfl | simp

theorem braid (v : ℂ → Vertex) (k : ℂ)
    (h : ∀ x y, Vertex.Checks (v x) (v (x * y)) (v y)) : AdditiveBraid (bare v k) := by
  intro z w
  have eq : arg k (z + w) = arg k z * arg k w := by rw [arg, mul_add, Complex.exp_add]; rfl
  unfold bare curve
  rw [eq]
  apply Vertex.braid _ _ _ (h _ _)
  rw [mul_comm]
  exact h _ _

def start₃ (s : ℂ) : Vertex := ⟨-1, 1, 1, 0, s, 1, -1⟩

theorem solution₃ (s : ℂ) (hs : s ^ 2 = 1) :
    Solution (bare (three s) 1) (start₃ s).matrix where
  analytic z := by
    have x := analytic 1 z
    have u := x.sub (constant z 1)
    exact Vertex.analytic (curve (three s) 1) z (analyticAt_const.sub x) x x analyticAt_const
      ((analyticAt_const.mul x).mul u) (x.mul u) (analyticAt_const.sub x)
  regular := by
    norm_num [bare, curve, three]
    exact Vertex.regular
  braid := braid _ _ (fun x y => three_checks s x y hs)
  tangent := by
    have x := derivative 1
    apply Vertex.tangent (curve (three s) 1) (start₃ s)
    · exact x.const_sub 2
    · exact x
    · exact x
    · exact hasDerivAt_const _ _
    · convert (x.const_mul s).mul (x.sub_const 1) using 1 <;> first | rfl | simp [start₃]
    · convert x.mul (x.sub_const 1) using 1 <;> first | rfl | simp [start₃]
    · exact x.const_sub 2

def start₄ (s h : ℂ) : Vertex :=
  ⟨-s ^ 2 * h, h, h / 2 + s ^ 4 * h, 0, s * h, s ^ 2 * h, h / 4 - s ^ 2 * h⟩

theorem solution₄ (s h : ℂ) (hs : s ^ 4 = 1 - s ^ 2) :
    Solution (bare (four s) (h / 4)) (start₄ s h).matrix where
  analytic z := by
    have x := analytic (h / 4) z
    have u := (x.pow 4).sub (constant z 1)
    have a := (constant z 1).sub ((constant z (s ^ 2)).mul u)
    exact Vertex.analytic (curve (four s) (h / 4)) z a (x.pow 4)
      ((x.pow 2).mul (analyticAt_const.add (analyticAt_const.mul u))) analyticAt_const
      ((analyticAt_const.mul (x.pow 3)).mul u) ((analyticAt_const.mul (x.pow 4)).mul u)
      (x.mul a)
  regular := by
    simpa [bare, curve, four] using Vertex.regular
  braid := braid _ _ (fun x y => four_checks s x y hs)
  tangent := by
    have x := derivative (h / 4)
    have u := (x.pow 4).sub_const 1
    have a := (u.const_mul (s ^ 2)).const_sub 1
    apply Vertex.tangent (curve (four s) (h / 4)) (start₄ s h)
    · convert a using 1 <;> first | rfl | (norm_num [start₄]; left; ring)
    · convert x.pow 4 using 1 <;> first | rfl | (norm_num [start₄]; ring)
    · convert (x.pow 2).mul ((u.const_mul (s ^ 4)).const_add 1) using 1 <;>
        first | rfl | (norm_num [start₄]; ring)
    · exact hasDerivAt_const _ _
    · convert ((x.pow 3).const_mul s).mul u using 1 <;>
        first | rfl | (norm_num [start₄]; left; ring)
    · convert ((x.pow 4).const_mul (s ^ 2)).mul u using 1 <;>
        first | rfl | (norm_num [start₄]; left; ring)
    · convert x.mul a using 1 <;> first | rfl | (norm_num [start₄]; ring)

def start₅ (s : ℂ) : Vertex := ⟨-1 / 8, 7 / 8, 9 / 8, 0, s / 2, 1, -1 / 2⟩

theorem solution₅ (s : ℂ) (hs : s ^ 2 = 2) :
    Solution (bare (five s) (3 / 8)) (start₅ s).matrix where
  analytic z := by
    have x := analytic (3 / 8) z
    have u := (x.pow 4).sub (constant z 1)
    have a := (constant z 4).sub (x.pow 4)
    exact Vertex.analytic (curve (five s) (3 / 8)) z (x.mul a).div_const
      (x.mul (analyticAt_const.add (x.pow 4))).div_const (x.pow 3) analyticAt_const
      ((analyticAt_const.mul (x.pow 2)).mul u).div_const
      ((analyticAt_const.mul x).mul u).div_const a.div_const
  regular := by
    norm_num [bare, curve, five]
    exact Vertex.regular
  braid := braid _ _ (fun x y => five_checks s x y hs)
  tangent := by
    have x := derivative (3 / 8)
    have u := (x.pow 4).sub_const 1
    have a := (x.pow 4).const_sub 4
    apply Vertex.tangent (curve (five s) (3 / 8)) (start₅ s)
    · convert (x.mul a).div_const 3 using 1 <;> first | rfl | norm_num [start₅]
    · convert (x.mul ((x.pow 4).const_add 2)).div_const 3 using 1 <;>
        first | rfl | norm_num [start₅]
    · convert x.pow 3 using 1 <;> first | rfl | norm_num [start₅]
    · exact hasDerivAt_const _ _
    · convert (((x.pow 2).const_mul s).mul u).div_const 3 using 1 <;>
        first | rfl | (norm_num [start₅]; ring)
    · convert ((x.const_mul 2).mul u).div_const 3 using 1 <;> first | rfl | norm_num [start₅]
    · convert a.div_const 3 using 1 <;> first | rfl | norm_num [start₅]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Stationary
