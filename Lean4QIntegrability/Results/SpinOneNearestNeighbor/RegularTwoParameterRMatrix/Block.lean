module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Difference

/-!
# A two-strand block braid

Five successive one-strand crossings give two overlapping four-factor
block crossings. There are eight adjacent braid moves and twenty-four
distant interchanges. The relation holds in a monoid, with no cancellation
and no assumptions on invertibility.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.TL

variable {M : Type} [Monoid M]

def block (a b c : ℂ → M) (t : ℂ) : M := b t * a t * c t * b t

private theorem step {a b c d e f : M} (h : a * b * c = d * e * f) (z : M) :
    a * (b * (c * z)) = d * (e * (f * z)) := by
  simpa only [mul_assoc] using congrArg (fun u => u * z) h

theorem block_braid (a b c d e : ℂ → M) (x y : ℂ)
    (h₁₃ : ∀ u v, Commute (a u) (c v)) (h₁₄ : ∀ u v, Commute (a u) (d v))
    (h₁₅ : ∀ u v, Commute (a u) (e v)) (h₂₄ : ∀ u v, Commute (b u) (d v))
    (h₂₅ : ∀ u v, Commute (b u) (e v)) (h₃₅ : ∀ u v, Commute (c u) (e v))
    (h₂₁ : b x * a (x + y) * b y = a y * b (x + y) * a x)
    (h₃₂ : c x * b (x + y) * c y = b y * c (x + y) * b x)
    (h₄₃ : d x * c (x + y) * d y = c y * d (x + y) * c x)
    (h₅₄ : e x * d (x + y) * e y = d y * e (x + y) * d x) :
    block c d e x * block a b c (x + y) * block c d e y =
    block a b c y * block c d e (x + y) * block a b c x := by
  let m := x + y
  apply (show ∀ a b : M, a * 1 = b * 1 → a = b by simp)
  simp only [block, mul_assoc]
  rw [(h₂₄ m x).symm.left_comm, (h₂₅ m x).symm.left_comm,
    (h₁₄ m x).symm.left_comm, (h₁₅ m x).symm.left_comm,
    (h₂₄ m y).left_comm, step h₄₃]
  rw [(h₃₅ y x).symm.left_comm, (h₁₃ m y).left_comm, step h₃₂,
    (h₂₄ y x).symm.left_comm, step h₃₂]
  rw [(h₂₄ y m).symm.left_comm, (h₂₅ y x).symm.left_comm,
    (h₂₅ x y).left_comm, (h₃₅ m y).left_comm, (h₂₄ x y).left_comm, step h₂₁]
  rw [(h₁₃ y m).symm.left_comm, (h₁₄ y x).symm.left_comm, step h₅₄,
    (h₁₄ x y).left_comm, (h₂₄ m y).left_comm, (h₁₅ x m).left_comm]
  rw [step h₄₃, step h₄₃, (h₁₃ x y).left_comm, (h₃₅ y m).symm.left_comm,
    (h₁₄ x m).left_comm, step h₃₂]
  rw [(h₂₄ y m).symm.left_comm, (h₂₅ x m).left_comm, (h₂₄ x m).left_comm]

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.TL
