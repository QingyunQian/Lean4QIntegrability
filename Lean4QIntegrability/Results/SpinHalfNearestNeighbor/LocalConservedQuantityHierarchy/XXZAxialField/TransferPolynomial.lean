module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.TransferField
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.OneMagnon

/-! Polynomial Taylor coefficients at the regular spectral point of the physical
six-vertex row. The variable is the displacement from one. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open Polynomial Matrix
open XXX (Spin PolyAux sitePermutation oneFlip)

noncomputable section

/-- Parallel, antiparallel and exchange weights at z = 1 + X. -/
def parallelPoly (q : ℂ) : Polynomial ℂ := C (q ^ 2) * (1 + X) ^ 2 - 1
def antiparallelPoly (q : ℂ) : Polynomial ℂ := X * (C q * (2 + X))
def exchangePoly (q : ℂ) : Polynomial ℂ := C (q ^ 2 - 1) * (1 + X)

def polyVertex (q : ℂ) (s t : Spin) : PolyAux := fun a b =>
  (if a = b ∧ s = t then if a = s then parallelPoly q else antiparallelPoly q else 0) +
    (if a = t ∧ b = s ∧ a ≠ s then exchangePoly q else 0)

def polyRow (q : ℂ) : (N : ℕ) → (Fin N → Spin) → (Fin N → Spin) → PolyAux
  | 0, _, _ => 1
  | N + 1, s, t => polyVertex q (s 0) (t 0) * polyRow q N (Fin.tail s) (Fin.tail t)

private theorem polyRow_eval (q u : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    (polyRow q N s t).map (Polynomial.evalRingHom u) = rowMonodromy q (1 + u) N s t := by
  induction N with
  | zero => simp [polyRow, rowMonodromy, Matrix.map_one]
  | succ N ih =>
    rw [polyRow, Matrix.map_mul, rowMonodromy, ih]
    congr 1
    ext a b
    simp only [Matrix.map_apply, polyVertex, vertex, map_add]
    split_ifs <;> simp [parallelPoly, antiparallelPoly, exchangePoly] <;> ring

/-- Matrix polynomial obtained by tracing the actual row and normalizing on
the right by the inverse of the transfer at its regular point. -/
def normalizedPolynomial (q : ℂ) (N : ℕ) :
    Matrix (Fin N → Spin) (Fin N → Spin) (Polynomial ℂ) :=
  (Matrix.of fun s t : Fin N → Spin => (polyRow q N s t).trace) *
    ((transfer q N 1)⁻¹).map Polynomial.C

theorem normalizedPolynomial_eval (q u : ℂ) (N : ℕ) :
    (normalizedPolynomial q N).map (Polynomial.evalRingHom u) =
      transfer q N (1 + u) * (transfer q N 1)⁻¹ := by
  unfold normalizedPolynomial
  rw [Matrix.map_mul]
  congr 1
  · ext s t
    change (Polynomial.evalRingHom u) (polyRow q N s t).trace = _
    rw [AddMonoidHom.map_trace, polyRow_eval]
    rfl
  · ext s t
    simp

/-- The order-k coefficient of the regular-point normalized six-vertex transfer. -/
def transferCoeff (q : ℂ) (N k : ℕ) : Op Spin (Fin N) :=
  (normalizedPolynomial q N).map (fun p => p.coeff k)

private theorem regular_inverse_product (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (N : ℕ) (pos : 0 < N) :
    transfer q N 1 * (((q ^ 2 - 1) ^ N)⁻¹ • sitePermutation (finRotate N)) = 1 := by
  rw [transfer_one q N pos, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hq),
    one_smul, ← XXX.sitePermutation_mul]
  change sitePermutation (B := Spin) ((finRotate N)⁻¹ * finRotate N) = 1
  rw [inv_mul_cancel]
  exact Matrix.permMatrix_one (n := Fin N → Spin) (R := ℂ)

theorem transfer_one_inv (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (N : ℕ) (pos : 0 < N) :
    (transfer q N 1)⁻¹ = ((q ^ 2 - 1) ^ N)⁻¹ • sitePermutation (finRotate N) :=
  Matrix.inv_eq_right_inv (regular_inverse_product q hq N pos)

theorem transferCoeff_zero (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (N : ℕ) (pos : 0 < N) :
    transferCoeff q N 0 = 1 := by
  have eq := normalizedPolynomial_eval q 0 N
  rw [add_zero, transfer_one_inv q hq N pos, regular_inverse_product q hq N pos] at eq
  ext s t
  simpa [transferCoeff, Polynomial.coeff_zero_eq_eval_zero] using congrFun (congrFun eq s) t

/-- In the single-flip sector the inverse regular shift moves the incoming
flip forward by one and divides the row by the regular weight of all N sites. -/
theorem normalized_oneFlip_eval {N : ℕ} (q u : ℂ) (hq : q ^ 2 - 1 ≠ 0) (i j : Fin N) :
    (normalizedPolynomial q N (oneFlip i) (oneFlip j)).eval u =
      ((q ^ 2 - 1) ^ N)⁻¹ * transfer q N (1 + u) (oneFlip i) (oneFlip (finRotate N j)) := by
  have eq := congrFun (congrFun (normalizedPolynomial_eval q u N) (oneFlip i)) (oneFlip j)
  rw [transfer_one_inv q hq N j.pos, Matrix.mul_smul] at eq
  unfold sitePermutation Equiv.Perm.permMatrix at eq
  rw [PEquiv.mul_toMatrix_toPEquiv] at eq
  change _ = _ * transfer q N (1 + u) (oneFlip i) (oneFlip j ∘ (finRotate N).symm) at eq
  rw [show oneFlip j ∘ (finRotate N).symm = oneFlip (finRotate N j) by
    funext k; simp only [oneFlip, Function.comp_apply, Equiv.symm_apply_eq]] at eq
  exact eq

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
