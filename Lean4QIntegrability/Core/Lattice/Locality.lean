module

public import Lean4QIntegrability.Core.Lattice.Chain
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace Lean4QIntegrability.Chain

variable {B : Type*} [DecidableEq B] {b : Boundary} {m N k : ℕ}

/-- Operators of range at most `k`: the span of the identity and of every operator acting
on a block of at most `k` consecutive sites at a position the boundary allows. The matrix
on the block is arbitrary and the coefficients may depend on the position. -/
def rangeLE (B : Type*) [DecidableEq B] (b : Boundary) (N k : ℕ) : Submodule ℂ (Op B (Fin N)) :=
  Submodule.span ℂ ({1} ∪ {Q | ∃ m, ∃ h : m ≤ N, m ≤ k ∧ ∃ j ∈ b.starts N m,
    ∃ A : Op B (Fin m), Op.embed (shift j h) A = Q})

theorem one_mem_rangeLE : (1 : Op B (Fin N)) ∈ rangeLE B b N k :=
  Submodule.subset_span (Or.inl rfl)

theorem embed_shift_mem_rangeLE (h : m ≤ N) (hk : m ≤ k) {j : Fin N} (hj : j ∈ b.starts N m)
    (A : Op B (Fin m)) : Op.embed (shift j h) A ∈ rangeLE B b N k :=
  Submodule.subset_span (Or.inr ⟨m, h, hk, j, hj, A, rfl⟩)

theorem rangeLE_mono {l : ℕ} (hkl : k ≤ l) : rangeLE B b N k ≤ rangeLE B b N l := by
  apply Submodule.span_mono
  rintro Q (hQ | ⟨m, h, hk, j, hj, A, rfl⟩)
  · exact Or.inl hQ
  · exact Or.inr ⟨m, h, hk.trans hkl, j, hj, A, rfl⟩

theorem translationSum_mem_rangeLE (h : m ≤ N) (hk : m ≤ k) (A : Op B (Fin m)) :
    translationSum b h A ∈ rangeLE B b N k :=
  Submodule.sum_mem _ fun _ hj => embed_shift_mem_rangeLE h hk hj A

variable [Fintype B]

/-- `Q` has range at most `k` and commutes with `H`. -/
def IsLocalCharge (b : Boundary) (k : ℕ) (H Q : Op B (Fin N)) : Prop :=
  Q ∈ rangeLE B b N k ∧ Commute H Q

/-- `Q` is a combination of the identity and `H`, which commutes with `H` for every `H`. -/
def IsTrivialCharge (H Q : Op B (Fin N)) : Prop :=
  ∃ x y : ℂ, Q = x • (1 : Op B (Fin N)) + y • H

end Lean4QIntegrability.Chain
