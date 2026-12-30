module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.VertexColumns
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Three polynomial solutions without single exchange

The composition law is multiplication of spectral arguments. All three
are normalized at x = 1. Clearing the spectral denominators makes the
exponential parametrizations entire.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Stationary

noncomputable section

def three (s x : ℂ) : Vertex :=
  ⟨2 - x, x, x, 0, s * x * (x - 1), x * (x - 1), 2 - x⟩

def four (s x : ℂ) : Vertex :=
  ⟨1 - s ^ 2 * (x ^ 4 - 1), x ^ 4, x ^ 2 * (1 + s ^ 4 * (x ^ 4 - 1)), 0,
    s * x ^ 3 * (x ^ 4 - 1), s ^ 2 * x ^ 4 * (x ^ 4 - 1), x * (1 - s ^ 2 * (x ^ 4 - 1))⟩

def five (s x : ℂ) : Vertex :=
  ⟨x * (4 - x ^ 4) / 3, x * (2 + x ^ 4) / 3, x ^ 3, 0,
    s * x ^ 2 * (x ^ 4 - 1) / 3, 2 * x * (x ^ 4 - 1) / 3, (4 - x ^ 4) / 3⟩

theorem three_checks (s x y : ℂ) (hs : s ^ 2 = 1) :
    Vertex.Checks (three s x) (three s (x * y)) (three s y) := by
  constructor <;>
    simp only [Vertex.f01, Vertex.f02, Vertex.f03, Vertex.f04, Vertex.f05, Vertex.f06, Vertex.f07,
      Vertex.f08, Vertex.f09, Vertex.f10, Vertex.f11, Vertex.f12, Vertex.f13, Vertex.f14, Vertex.f15,
      Vertex.f16, Vertex.f17, three] <;> ring_nf
  all_goals (simp only [hs]; ring)

theorem four_checks (s x y : ℂ) (hs : s ^ 4 = 1 - s ^ 2) :
    Vertex.Checks (four s x) (four s (x * y)) (four s y) := by
  have h₅ : s ^ 5 = s - s ^ 3 := by rw [pow_succ, hs]; ring
  have h₇ : s ^ 7 = 2 * s ^ 3 - s := by
    rw [show (7 : ℕ) = 4 + 3 from rfl, pow_add, hs]
    linear_combination -h₅
  have h₈ : s ^ 8 = 2 - 3 * s ^ 2 := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, hs]
    linear_combination hs
  have h₉ : s ^ 9 = 2 * s - 3 * s ^ 3 := by rw [pow_succ, h₈]; ring
  have h₁₀ : s ^ 10 = 5 * s ^ 2 - 3 := by
    rw [pow_succ, h₉]
    linear_combination -3 * hs
  constructor <;>
    simp only [Vertex.f01, Vertex.f02, Vertex.f03, Vertex.f04, Vertex.f05, Vertex.f06, Vertex.f07,
      Vertex.f08, Vertex.f09, Vertex.f10, Vertex.f11, Vertex.f12, Vertex.f13, Vertex.f14, Vertex.f15,
      Vertex.f16, Vertex.f17, four] <;> ring_nf
  all_goals (simp only [h₁₀, h₉, h₈, h₇, h₅, hs]; ring)

theorem five_checks (s x y : ℂ) (hs : s ^ 2 = 2) :
    Vertex.Checks (five s x) (five s (x * y)) (five s y) := by
  constructor <;>
    simp only [Vertex.f01, Vertex.f02, Vertex.f03, Vertex.f04, Vertex.f05, Vertex.f06, Vertex.f07,
      Vertex.f08, Vertex.f09, Vertex.f10, Vertex.f11, Vertex.f12, Vertex.f13, Vertex.f14, Vertex.f15,
      Vertex.f16, Vertex.f17, five] <;> ring_nf
  all_goals (simp only [hs]; ring)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Stationary
