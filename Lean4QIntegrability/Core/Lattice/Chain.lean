module

public import Lean4QIntegrability.Core.Lattice.Operator
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace Lean4QIntegrability

/-- How the two ends of a chain are treated. -/
inductive Boundary where
  | periodic | openFree
  deriving DecidableEq

/-- Positions `j` at which a local term on the sites `j, …, j + m - 1` is summed.
On a ring every `j` is taken once and the sites are counted modulo the size.
With free ends the term is kept only when all of its sites lie on the chain. -/
def Boundary.starts (b : Boundary) (N m : ℕ) : Finset (Fin N) :=
  match b with
  | .periodic => Finset.univ
  | .openFree => Finset.univ.filter fun j => j.val + m ≤ N

namespace Chain

/-- The site `j + a`, counted around the ring. -/
def offset {N : ℕ} (j : Fin N) (a : ℕ) : Fin N :=
  ⟨(j.val + a) % N, Nat.mod_lt _ j.pos⟩

@[simp] theorem offset_val {N : ℕ} (j : Fin N) (a : ℕ) :
    (offset j a).val = (j.val + a) % N := rfl

private theorem mod_of_lt_two_mul {N x : ℕ} (h : x < 2 * N) :
    x % N = if x < N then x else x - N := by
  split_ifs with hx
  · exact Nat.mod_eq_of_lt hx
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The block of `m` consecutive sites starting at `j`, as distinct sites: position `a`
of the block is the site `offset j a`. The block has to fit on the chain. -/
def shift {m N : ℕ} (j : Fin N) (h : m ≤ N) : Fin m ↪ Fin N where
  toFun a := offset j a
  inj' a c hac := by
    have ha := a.isLt
    have hc := c.isLt
    have hj := j.isLt
    have e : (j.val + a.val) % N = (j.val + c.val) % N := congrArg Fin.val hac
    rw [mod_of_lt_two_mul (by omega), mod_of_lt_two_mul (by omega)] at e
    apply Fin.ext
    split_ifs at e <;> omega

@[simp] theorem shift_apply {m N : ℕ} (j : Fin N) (h : m ≤ N) (a : Fin m) :
    shift j h a = offset j a := rfl

variable {B : Type*} [DecidableEq B] {m N : ℕ}

section ProductForm

variable [Fintype B]

/-- The local term `A⁰_j A¹_{j+1} ⋯ Aᵐ⁻¹_{j+m-1}` in product form: the on-site matrices are
placed at consecutive sites counted around the ring and multiplied in the written order.
Factors that land on the same site of a short ring are thereby multiplied as matrices. -/
def productAt (w : Fin m → Matrix B B ℂ) (j : Fin N) : Op B (Fin N) :=
  (List.ofFn fun a : Fin m => Op.site (w a) (offset j a)).prod

/-- The sum of a product-form local term over the positions the boundary allows.
It is defined at every size. -/
def productSum (b : Boundary) (N : ℕ) (w : Fin m → Matrix B B ℂ) : Op B (Fin N) :=
  ∑ j ∈ b.starts N m, productAt w j

end ProductForm

/-- The sum of one `m`-site operator over the positions the boundary allows. The `m` sites
of each term are distinct, so the operator has to fit on the chain. -/
def translationSum (b : Boundary) (h : m ≤ N) (A : Op B (Fin m)) : Op B (Fin N) :=
  ∑ j ∈ b.starts N m, Op.embed (shift j h) A

theorem translationSum_isHermitian (b : Boundary) (h : m ≤ N) {A : Op B (Fin m)}
    (hA : A.IsHermitian) : (translationSum b h A).IsHermitian := by
  simp only [Matrix.IsHermitian, translationSum, Matrix.conjTranspose_sum,
    Op.embed_conjTranspose, hA.eq]

end Chain

end Lean4QIntegrability
