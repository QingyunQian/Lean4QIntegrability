module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Polynomial form of the zero-field eight-vertex exchange relation.
Fixing the product ratio d/(ab) and the second Baxter invariant gives a single
spectral curve. All four entries of the auxiliary intertwiner are polynomials
on two copies of that curve, including at the regular point. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open scoped Kronecker
open Matrix
variable {K : Type*} [CommRing K]

structure Weights (K : Type*) where
  parallel : K
  straight : K
  exchange : K
  pairFlip : K

abbrev Spin := Fin 2
abbrev Pair := Spin × Spin

/-- Spin-preserving and pair-reversing entries of the eight-vertex matrix. -/
def Weights.matrix (w : Weights K) : Matrix Pair Pair K := fun i j =>
  if i.1 = j.1 then
    if i.2 = j.2 then (if i.1 = i.2 then w.parallel else w.straight) else 0
  else if i.2 = j.2 then 0 else if i.1 = i.2 then w.pairFlip else w.exchange

def weights (g A B : K) : Weights K := ⟨A, B, 1, g * A * B⟩

def vertex (g A B : K) (s t : Spin) : Matrix Spin Spin K :=
  fun i j => (weights g A B).matrix (i,s) (j,t)

/-- Zero locus of the second invariant for the normalization c=1 and d=gab. -/
def OnCurve (g z A B : K) : Prop :=
  A ^ 2 + B ^ 2 - 1 - g ^ 2 * A ^ 2 * B ^ 2 = 2 * z * A * B

/-- Two-row vertex after contraction of the shared physical index. -/
def doubleVertex (g A B a b : K) (s t : Spin) : Matrix Pair Pair K :=
  ∑ m, (vertex g A B s m) ⊗ₖ (vertex g a b m t)

/-- Checked auxiliary intertwiner, scaled so that it is the identity when
both spectral points are the regular point (1,0). -/
def intertwiner (g A B a b : K) : Weights K :=
  let u := B * a - A * b
  let t := 1 - g ^ 2 * A * B * a * b
  let v := g * (A * B - a * b)
  let s := A * a - B * b
  let l := a * s + A * a * b * g * v
  let r := A * t + b * u
  ⟨r * s, l * t, l * u, r * v⟩

set_option linter.flexible false in
set_option maxHeartbeats 2400000 in
-- Expand the six polynomial identities on all 64 choices of external spins.
private theorem exchange_of_entries (g A B a b : K) (w : Weights K)
    (h₁ : -A * B * w.straight * a * g + A * w.parallel * a * b * g - B * w.exchange * a * b * g + w.pairFlip * a = 0)
    (h₂ : -A * B * w.exchange * a * b * g ^ 2 + A * w.straight * b - B * w.straight * a + w.exchange = 0)
    (h₃ : -A * B * w.pairFlip * b * g + A * w.exchange - B * w.parallel + w.straight * b = 0)
    (h₄ : A * B * w.parallel * b * g - A * B * w.exchange * a * g - B * w.straight * a * b * g + B * w.pairFlip = 0)
    (h₅ : A * B * w.parallel * g - A * w.pairFlip * a + B * w.pairFlip * b - w.parallel * a * b * g = 0)
    (h₆ : A * w.straight - A * w.pairFlip * a * b * g - w.parallel * a + w.exchange * b = 0)
    (s t : Spin) :
    (w.matrix : Matrix Pair Pair K) * doubleVertex g A B a b s t =
      doubleVertex g a b A B s t * w.matrix := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [doubleVertex, vertex, weights, Weights.matrix, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply] <;>
    first | ring1 | linear_combination h₁ | linear_combination -h₁ |
      linear_combination h₂ | linear_combination -h₂ |
      linear_combination h₃ | linear_combination -h₃ |
      linear_combination h₄ | linear_combination -h₄ |
      linear_combination h₅ | linear_combination -h₅ |
      linear_combination h₆ | linear_combination -h₆

/-- The local eight-vertex exchange identity, with no division by a spectral
weight or by the separation of the two spectral points. -/
theorem local_exchange {g z A B a b : K} (left : OnCurve g z A B)
    (right : OnCurve g z a b) (s t : Spin) :
    ((intertwiner g A B a b).matrix : Matrix Pair Pair K) * doubleVertex g A B a b s t =
      doubleVertex g a b A B s t * (intertwiner g A B a b).matrix := by
  have invariant : a * b * (A ^ 2 + B ^ 2 - 1 - g ^ 2 * A ^ 2 * B ^ 2) -
      A * B * (a ^ 2 + b ^ 2 - 1 - g ^ 2 * a ^ 2 * b ^ 2) = 0 := by
    dsimp [OnCurve] at left right
    linear_combination a * b * left - A * B * right
  apply exchange_of_entries
  all_goals dsimp [intertwiner]
  · linear_combination -a * g * (A ^ 2 * B * a * b * g ^ 2 + A * b ^ 2 - A - B * a * b) * invariant
  · ring
  · linear_combination (-A ^ 2 * B * b * g ^ 2 + A * a * b ^ 2 * g ^ 2 - A * a + B * b) * invariant
  · linear_combination -A * B * g * (a ^ 2 * b ^ 2 * g ^ 2 - a ^ 2 + b ^ 2 - 1) * invariant
  · ring
  · ring

theorem intertwiner_regular (g : K) :
    ((intertwiner g 1 0 1 0).matrix : Matrix Pair Pair K) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [intertwiner, Weights.matrix]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
