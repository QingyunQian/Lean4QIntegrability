module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.PeriodicCut
public import Mathlib.RingTheory.PowerSeries.Derivative

/-! The derivative of the homogeneous row is the sum of its marked rows
for formal, possibly nonpolynomial, spectral gates. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open Matrix PowerSeries
noncomputable section

/-- Formal derivative of a series of physical operators. -/
def physicalDerivative {N : ℕ} (T : OpSeries N) : OpSeries N :=
  mk (fun k => (k+1) • coeff (k+1) T)

@[simp] theorem coeff_physicalDerivative {N : ℕ} (T : OpSeries N) (k : ℕ) :
    coeff k (physicalDerivative T) = (k+1) • coeff (k+1) T := by
  exact coeff_mk _ (fun j => (j+1) • coeff (j+1) T)

theorem entry_derivative {N : ℕ} (T : OpSeries N) (s t : Fin N → Spin) :
    entry (physicalDerivative T) s t = derivative (R := ℂ) (entry T s t) := by
  ext k
  simp [coeff_derivative, Matrix.smul_apply, nsmul_eq_mul, mul_comm]

private def dmat (M : Matrix Spin Spin Series) : Matrix Spin Spin Series := M.map (derivative (R := ℂ))

private theorem dmat_mul (A B : Matrix Spin Spin Series) : dmat (A*B) = dmat A * B + A * dmat B := by
  apply Matrix.ext
  intro i j
  simp only [dmat, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring1

private theorem dmat_prod {N : ℕ} (f : Fin N → Matrix Spin Spin Series) :
    dmat (List.ofFn f).prod = ∑ i : Fin N, (List.ofFn (fun j => if i = j then dmat (f j) else f j)).prod := by
  induction N with
  | zero =>
    apply Matrix.ext
    intro i j
    simp [dmat, Matrix.one_apply, apply_ite (derivative (R := ℂ))]
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, dmat_mul, Fin.sum_univ_succ, ih, Finset.mul_sum]
    congr 1
    · simp [List.ofFn_succ, Ne.symm (Fin.succ_ne_zero _)]
    · apply Finset.sum_congr rfl
      intro i _
      simp [List.ofFn_succ]

private theorem dmat_gate (G : OpSeries 2) (s t : Spin) :
    dmat (gateVertex G s t) = gateVertex (physicalDerivative G) s t := by
  apply Matrix.ext
  intro i j
  exact (entry_derivative _ _ _).symm

theorem uniformRow_derivative (G : OpSeries 2) (N : ℕ) :
    physicalDerivative (uniformRow G N) = ∑ i : Fin N, markedRow G (physicalDerivative G) i := by
  apply PowerSeries.ext
  intro k
  ext s t
  have eq := congrArg Matrix.trace (dmat_prod (fun j : Fin N => gateVertex G (s j) (t j)))
  have left : (dmat (seriesRow (fun _ : Fin N => G) s t)).trace =
      entry (physicalDerivative (uniformRow G N)) s t := by
    rw [entry_derivative, uniformRow, close_cut]
    simp [dmat, Matrix.trace, Matrix.diag]
  change (dmat (seriesRow (fun _ => G) s t)).trace = _ at eq
  rw [left, Matrix.trace_sum] at eq
  have marked (i : Fin N) : (List.ofFn (fun j : Fin N =>
      if i = j then dmat (gateVertex G (s j) (t j)) else gateVertex G (s j) (t j))).prod.trace =
      entry (markedRow G (physicalDerivative G) i) s t := by
    rw [markedRow, close_cut]
    unfold seriesRow oneMark
    congr 3
    funext j
    by_cases h : i = j <;> simp [h, dmat_gate]
  simp_rw [marked] at eq
  simpa only [coeff_entry, map_sum, Matrix.sum_apply] using congrArg (coeff k) eq

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
