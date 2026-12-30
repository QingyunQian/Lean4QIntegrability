module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.VertexColumns
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A nineteen-vertex solution in conic coordinates

The pair (x,u) satisfies x² + q² u(x+u) = 1. Composition with (y,v)
gives (xy-q²uv, xv+uy+q²uv). The two norm relations and s² = 1
annihilate each braid polynomial. The formulas use no divisions, even at
q = 0 or q² = 4.

To recover the certificates, expand each of `Vertex.f01` through `Vertex.f17`
on the three rows in the theorem. Reduce first by `s² = 1`, then by
`x² = 1 - q²u(x+u)` and `y² = 1 - q²v(y+v)`. The successive quotients
multiply `hs`, `hx` and `hy` in the corresponding `linear_combination` below.
Each remainder is zero.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Fusion

noncomputable section

def row (q s x u : ℂ) : Vertex :=
  ⟨x * (x + u), 1, 1 - u * x, s * u * x, q * u, u * (x + q ^ 2 * u), x⟩

theorem checks (q s x u y v : ℂ) (hs : s ^ 2 = 1)
    (hx : x ^ 2 + q ^ 2 * u * (x + u) = 1) (hy : y ^ 2 + q ^ 2 * v * (y + v) = 1) :
    Vertex.Checks (row q s x u) (row q s (x * y - q ^ 2 * u * v) (x * v + u * y + q ^ 2 * u * v))
      (row q s y v) := by
  constructor
  · simp only [Vertex.f01, row]
    linear_combination (x ^ 2 * u * y ^ 2 * v - q ^ 2 * x * u ^ 2 * y * v ^ 2) * hs
  · simp only [Vertex.f02, row]
    linear_combination (-s * x ^ 2 * y ^ 2 * v + q ^ 2 * s * x * u * y * v ^ 2) * hx
  · simp only [Vertex.f03, row]
    ring
  · simp only [Vertex.f04, row]
    linear_combination (-q * u * y * v - q * x * y * v) * hx
  · simp only [Vertex.f05, row]
    linear_combination (-y * v - q ^ 2 * v ^ 2 - x ^ 2 * y * v - q ^ 2 * u ^ 2 * y * v - 2 * q ^
      2 * x * u * y * v - q ^ 2 * x ^ 2 * v ^ 2 - q ^ 4 * x * u * v ^ 2) * hx
  · simp only [Vertex.f06, row]
    ring
  · simp only [Vertex.f07, row]
    linear_combination (q * x ^ 2 * u ^ 2 * y ^ 2 * v + q * x ^ 3 * u * y * v ^ 2 - q ^ 3 * x *
      u ^ 3 * y * v ^ 2 - q ^ 3 * x ^ 2 * u ^ 2 * v ^ 3 + q ^ 3 * x ^ 2 * u ^ 2 * y * v ^ 2 - q
      ^ 5 * x * u ^ 3 * v ^ 3) * hs + (-q * x * u * y ^ 2 * v - q * x ^ 2 * y * v ^ 2 - 2 * q ^
      3 * x * u * y * v ^ 2 - q ^ 3 * x ^ 2 * v ^ 3 - q ^ 5 * x * u * v ^ 3) * hx
  · simp only [Vertex.f08, row]
    linear_combination (-x ^ 2 * u * y ^ 2 * v + q ^ 2 * x * u ^ 2 * y * v ^ 2) * hs + (-u * y +
      u * y ^ 3 + x * y ^ 2 * v + q ^ 2 * u * y ^ 2 * v) * hx + (u * y - q ^ 2 * u ^ 3 * y - q ^
      2 * x * u ^ 2 * v - q ^ 2 * x * u ^ 2 * y) * hy
  · simp only [Vertex.f09, row]
    linear_combination (-q * x ^ 2 * u ^ 2 * y ^ 2 * v - q * x ^ 3 * u * y * v ^ 2 + q ^ 3 * x *
      u ^ 3 * y * v ^ 2 + q ^ 3 * x ^ 2 * u ^ 2 * v ^ 3 - q ^ 3 * x ^ 2 * u ^ 2 * y * v ^ 2 + q
      ^ 5 * x * u ^ 3 * v ^ 3) * hs + (-q * v + q * x * u * y ^ 2 * v - q ^ 3 * u ^ 2 * y * v ^
      2) * hx
  · simp only [Vertex.f10, row]
    linear_combination (s * x * y * v) * hx
  · simp only [Vertex.f11, row]
    linear_combination (-s * x * y * v) * hx
  · simp only [Vertex.f12, row]
    linear_combination (-q * s * u * v - q * s * x * y * v ^ 2 + q ^ 3 * s * u * v ^ 3) * hx +
      (q * s * u * v + q * s * x * u ^ 2 * y - q ^ 3 * s * u ^ 3 * v) * hy
  · simp only [Vertex.f13, row]
    linear_combination (-q ^ 2 * s * u ^ 2 * y ^ 2 * v - q ^ 2 * s * x * u * y * v ^ 2 - q ^ 4 *
      s * u ^ 2 * y * v ^ 2) * hx
  · simp only [Vertex.f14, row]
    linear_combination (q * s * u * v + q * s * x * y * v ^ 2 - q ^ 3 * s * u * v ^ 3) * hx +
      (-q * s * u * v - q * s * x * u ^ 2 * y + q ^ 3 * s * u ^ 3 * v) * hy
  · simp only [Vertex.f15, row]
    linear_combination (x ^ 2 * u * y ^ 2 * v - q ^ 2 * x * u ^ 2 * y * v ^ 2) * hs
  · simp only [Vertex.f16, row]
    linear_combination (q * x * u ^ 2 * y ^ 3 * v + q * x ^ 2 * u * y ^ 2 * v ^ 2 - q ^ 3 * u ^
      3 * y ^ 2 * v ^ 2 - q ^ 3 * x * u ^ 2 * y * v ^ 3 + q ^ 3 * x * u ^ 2 * y ^ 2 * v ^ 2 - q
      ^ 5 * u ^ 3 * y * v ^ 3) * hs + (-q * u * y * v) * hx + (q * u) * hy
  · simp only [Vertex.f17, row]
    linear_combination (-u * y + u * y ^ 3 + x * y ^ 2 * v + 2 * q ^ 2 * u * y ^ 2 * v + q ^ 2 *
      x * y * v ^ 2 + q ^ 4 * u * y * v ^ 2) * hx + (u * y + q ^ 2 * u * v - q ^ 2 * u ^ 3 * y -
      q ^ 2 * x * u ^ 2 * v - q ^ 4 * u ^ 3 * v) * hy

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Fusion
