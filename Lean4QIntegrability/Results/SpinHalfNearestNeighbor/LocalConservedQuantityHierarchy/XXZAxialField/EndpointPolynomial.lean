module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.EndpointHamiltonian
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.WeightedLogFront

/-! The normalized polynomial of the additive endpoint and its finite logarithmic
coefficients. The variable is the displacement from the regular point zero. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint

open XXX (Spin Aux PolyAux sitePermutation oneFlip)
open Polynomial Matrix
noncomputable section

/-- Local additive weights over the spectral polynomial ring. -/
def polyVertex (s t : Spin) : PolyAux := fun a b =>
  (if a = b ∧ s = t then if a = s then 1 - X else X else 0) +
    (if a = t ∧ b = s ∧ a ≠ s then 1 else 0)

/-- Product of the ordered endpoint vertices over the polynomial ring. -/
def polyRow : (N : ℕ) → (Fin N → Spin) → (Fin N → Spin) → PolyAux
  | 0, _, _ => 1
  | N + 1, s, t => polyVertex (s 0) (t 0) * polyRow N (Fin.tail s) (Fin.tail t)

private theorem row_eval (z : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    (polyRow N s t).map (Polynomial.evalRingHom z) =
      (List.ofFn fun i => vertex z (s i) (t i)).prod := by
  induction N with
  | zero => simp [polyRow, Matrix.map_one]
  | succ N ih =>
    rw [polyRow, Matrix.map_mul, List.ofFn_succ, List.prod_cons, ih]
    congr 1
    ext a b
    simp only [Matrix.map_apply, polyVertex, vertex, weights, map_add]
    split_ifs <;> simp

/-- Auxiliary trace polynomial, right normalized by the inverse regular translation. -/
def normalizedPolynomial (N : ℕ) : Matrix (Fin N → Spin) (Fin N → Spin) (Polynomial ℂ) :=
  (Matrix.of fun s t : Fin N → Spin => (polyRow N s t).trace) * ((transfer N 0)⁻¹).map Polynomial.C

theorem normalizedPolynomial_eval (u : ℂ) (N : ℕ) :
    (normalizedPolynomial N).map (Polynomial.evalRingHom u) = transfer N u * (transfer N 0)⁻¹ := by
  unfold normalizedPolynomial
  rw [Matrix.map_mul]
  congr 1
  · ext s t
    change (Polynomial.evalRingHom u) (polyRow N s t).trace = _
    rw [AddMonoidHom.map_trace, row_eval]
    rfl
  · ext s t
    simp

theorem transfer_zero_mul_inv {N : ℕ} (pos : 0 < N) : transfer N 0 * (transfer N 0)⁻¹ = 1 := by
  rw [transfer_zero, XXX.transfer_zero_inv N pos, XXX.transfer_zero N pos, ← XXX.sitePermutation_mul]
  change sitePermutation (B := Spin) ((finRotate N)⁻¹ * finRotate N) = 1
  rw [inv_mul_cancel]
  exact Matrix.permMatrix_one (n := Fin N → Spin) (R := ℂ)

/-- The regular inverse shifts the input spin configuration backwards. -/
theorem normalized_entry_eval {N : ℕ} (u : ℂ) (pos : 0 < N) (s t : Fin N → Spin) :
    (normalizedPolynomial N s t).eval u = transfer N u s (t ∘ (finRotate N).symm) := by
  have eq := congrFun (congrFun (normalizedPolynomial_eval u N) s) t
  rw [transfer_zero, XXX.transfer_zero_inv N pos] at eq
  unfold sitePermutation Equiv.Perm.permMatrix at eq
  rw [PEquiv.mul_toMatrix_toPEquiv] at eq
  exact eq

/-- Taylor coefficient of the regular-point normalized physical endpoint transfer. -/
def transferCoeff (N k : ℕ) : Op Spin (Fin N) := (normalizedPolynomial N).map (fun p => p.coeff k)

theorem transferCoeff_zero (N : ℕ) (pos : 0 < N) : transferCoeff N 0 = 1 := by
  have eq := normalizedPolynomial_eval 0 N
  rw [transfer_zero_mul_inv pos] at eq
  ext s t
  simpa only [transferCoeff, Matrix.map_apply, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coe_evalRingHom] using
    congrFun (congrFun eq s) t

/-- Taylor series of the regular-point normalized endpoint transfer. -/
def transferSeries (N : ℕ) : PowerSeries (Op Spin (Fin N)) := PowerSeries.mk (transferCoeff N)

/-- Finite order-k coefficient of the ordered matrix logarithm. -/
def logCoeff (N k : ℕ) : Op Spin (Fin N) := XXX.finiteLogCoeff (transferSeries N) k

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint
