module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.SeriesRow

/-! Closing a differentiated bond insertion yields a local density times
the ordinary periodic transfer, up to the exact order at which the signal
reaches the auxiliary seam. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open Matrix PowerSeries
noncomputable section

def uniformRow (G : OpSeries 2) (N : ℕ) : OpSeries N := close (cutProduct N fun _ => G)

def oneMark {N : ℕ} (G U : OpSeries 2) (i : Fin N) : Fin N → OpSeries 2 :=
  fun j => if i = j then U else G

def markedRow {N : ℕ} (G U : OpSeries 2) (i : Fin N) : OpSeries N := close (cutProduct N (oneMark G U i))

private theorem first_zero (S : OpSeries 2) : first 0 S = S := by
  apply PowerSeries.ext
  intro k
  rw [coeff_place]
  have identical (i : Fin 2) : XXZAxialField.cutBond (0 : Fin 1) i = i := by fin_cases i <;> rfl
  ext s t
  simp [Op.embed_apply, identical, Function.comp_def]

private theorem markedCut (G U B : OpSeries 2) (inv : B * G = 1) (n : ℕ) :
    cutProduct (n + 1) (oneMark G U (Fin.last n)) =
      markedCurrent G B (U * B) n * cutProduct (n + 1) (fun _ => G) := by
  induction n with
  | zero =>
    simp [cutProduct, markedCurrent, oneMark, first_zero, mul_assoc, inv]
  | succ n ih =>
    have head : oneMark G U (Fin.last (n + 1)) 0 = G := by
      simp [oneMark, Fin.ext_iff]
    have rest : Fin.tail (oneMark G U (Fin.last (n + 1))) = oneMark G U (Fin.last n) := by
      funext i
      simp [Fin.tail, oneMark, ← Fin.succ_last]
    rw [cutProduct, head, rest, ih, markedCurrent, map_mul]
    have cancel : first (n + 1) B * first (n + 1) G = 1 := by rw [← map_mul, inv, map_one]
    rw [show cutProduct (n + 2) (fun _ => G) = first (n + 1) G * tail (cutProduct (n + 1) fun _ => G) from rfl,
      mul_assoc (first (n + 1) G * _), ← mul_assoc (first (n + 1) B), cancel, one_mul, mul_assoc]

private theorem close_add {n : ℕ} (P Q : OpSeries (n + 1)) : close (P + Q) = close P + close Q := by
  ext k s t
  simp [coeff_close, Matrix.add_apply, Finset.sum_add_distrib]

private theorem close_X_pow {n : ℕ} (k : ℕ) (P : OpSeries (n + 1)) : close (X ^ k * P) = X ^ k * close P := by
  ext d s t
  by_cases h : k ≤ d <;> simp [coeff_close, coeff_X_pow_mul', h]

/-- On a ring of n + 2 sites the differentiated row at the final position
factors into the open current times the transfer through degree n. -/
theorem markedRow_factor (G U B : OpSeries 2) (reg : constantCoeff G = 1)
    (inv : G * B = 1) (rinv : B * G = 1) (n : ℕ) :
    ∃ remainder : OpSeries (n + 2), markedRow G U (Fin.last (n + 1)) =
      markedCurrent G B (U * B) n * uniformRow G (n + 2) + X ^ (n + 1) * remainder := by
  let P := cutProduct (n + 2) (fun _ => G)
  refine ⟨close (connected (gateTail G) B (U * B) (n + 1) * P), ?_⟩
  rw [markedRow, markedCut G U B rinv, markedCurrent_step G B (U * B) reg inv, add_mul, close_add,
    close_tail_mul, mul_assoc (X ^ (n + 1)), close_X_pow]
  rfl

/-- After division by the homogeneous transfer, a marked coefficient of
order k is the same two-ended density on the last k + 2 sites at all N≥k + 2. -/
theorem markedRow_local (G U B : OpSeries 2) (reg : constantCoeff G = 1)
    (inv : G * B = 1) (rinv : B * G = 1) (n k : ℕ) (room : k ≤ n)
    (normalizer : OpSeries (n + 2)) (norm : uniformRow G (n + 2) * normalizer = 1) :
    coeff k (markedRow G U (Fin.last (n + 1)) * normalizer) =
      Op.embed (suffix (by omega : k + 2 ≤ n + 2)) (coeff k (markedCurrent G B (U * B) k)) := by
  obtain ⟨R, eq⟩ := markedRow_factor G U B reg inv rinv n
  rw [eq, add_mul, mul_assoc, norm, mul_one, mul_assoc, map_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]
  exact markedCurrent_local G B (U * B) reg inv room

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
