module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lean4QIntegrability.Spin

/-- Basis of the spin-`twoS / 2` multiplet. Level `k` has magnetic quantum number
`twoS / 2 - k`, so level `0` is the highest weight. -/
abbrev Level (twoS : ℕ) := Fin (twoS + 1)

/-- Matrices on one spin-`twoS / 2` site. -/
abbrev Mat (twoS : ℕ) := Matrix (Level twoS) (Level twoS) ℂ

noncomputable def sz (twoS : ℕ) : Mat twoS :=
  Matrix.diagonal fun k => (twoS : ℂ) / 2 - k.val

/-- The raising matrix has a positive entry from column `k + 1` to row `k`. -/
noncomputable def raising (twoS : ℕ) : Mat twoS :=
  Matrix.of fun a b => if a.val + 1 = b.val then
    (Real.sqrt ((a.val + 1) * (twoS - a.val) : ℕ) : ℂ) else 0

noncomputable def lowering (twoS : ℕ) : Mat twoS := (raising twoS).conjTranspose

noncomputable def sx (twoS : ℕ) : Mat twoS :=
  (1 / 2 : ℂ) • (raising twoS + lowering twoS)

noncomputable def sy (twoS : ℕ) : Mat twoS :=
  (-Complex.I / 2) • (raising twoS - lowering twoS)

theorem lowering_apply (n : ℕ) (i j : Level n) :
    lowering n i j = raising n j i := by
  simp only [lowering, raising, Matrix.conjTranspose_apply, Matrix.of_apply]
  split <;> simp

/-- Raising increases the magnetic quantum number by one. -/
theorem sz_raising_comm (n : ℕ) : sz n * raising n - raising n * sz n = raising n := by
  ext i j
  simp only [sz, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, raising,
    Matrix.of_apply]
  split_ifs with h
  · rw [← h, Nat.cast_add, Nat.cast_one]
    ring
  · simp

private theorem coeff_sq (k : ℕ) :
    (Real.sqrt k : ℂ) * (Real.sqrt k : ℂ) = k := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

private theorem raising_mul_lowering (n : ℕ) : raising n * lowering n =
    Matrix.diagonal (fun i : Level n => ((i.val : ℂ) + 1) * (n - (i.val : ℂ))) := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [lowering_apply]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    by_cases hi : i.val < n
    · let k : Level n := ⟨i.val + 1, by omega⟩
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · simp only [raising, Matrix.of_apply, k, ite_true]
        rw [coeff_sq, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi.le]
      · intro l _ hl
        have hne : i.val + 1 ≠ l.val := fun e => hl (Fin.ext e.symm)
        simp [raising, hne]
    · have hlast : i.val = n := by omega
      have hzero (l : Level n) : raising n i l = 0 := by
        have hne : i.val + 1 ≠ l.val := by omega
        simp [raising, hne]
      simp [hzero, hlast]
  · rw [Matrix.diagonal_apply_ne _ hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : i.val + 1 = k.val
    · have hne : j.val + 1 ≠ k.val := fun e => hij (Fin.ext (by omega))
      simp [raising, hne]
    · simp [raising, hk]

private theorem lowering_mul_raising (n : ℕ) : lowering n * raising n =
    Matrix.diagonal (fun i : Level n => (i.val : ℂ) * (n - (i.val : ℂ) + 1)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [lowering_apply]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    by_cases hi : 0 < i.val
    · let k : Level n := ⟨i.val - 1, by omega⟩
      have hsucc : k.val + 1 = i.val := by dsimp [k]; omega
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · simp only [raising, Matrix.of_apply, hsucc, ite_true]
        rw [coeff_sq, Nat.cast_mul, Nat.cast_sub (show k.val ≤ n by omega)]
        have hk : (k.val : ℂ) + 1 = i.val := by exact_mod_cast hsucc
        rw [← hk]
        ring
      · intro l _ hl
        have hne : l.val + 1 ≠ i.val := fun e => hl (Fin.ext (by omega))
        simp [raising, hne]
    · have hz : i.val = 0 := by omega
      simp [raising, hz]
  · rw [Matrix.diagonal_apply_ne _ hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val + 1 = i.val
    · have hne : k.val + 1 ≠ j.val := fun e => hij (Fin.ext (hk.symm.trans e))
      simp [raising, hne]
    · simp [raising, hk]

/-- The ladder commutator is twice the z component for every spin. -/
theorem raising_lowering_comm (n : ℕ) :
    raising n * lowering n - lowering n * raising n = (2 : ℂ) • sz n := by
  rw [raising_mul_lowering, lowering_mul_raising, Matrix.diagonal_sub, sz, ← Matrix.diagonal_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The quadratic Casimir in the ladder basis, with eigenvalue s(s+1). -/
theorem casimir (n : ℕ) :
    sz n * sz n + (1 / 2 : ℂ) • (raising n * lowering n + lowering n * raising n) =
      ((n : ℂ) / 2 * (n / 2 + 1)) • (1 : Mat n) := by
  rw [raising_mul_lowering, lowering_mul_raising, sz, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_add, ← Matrix.diagonal_smul, Matrix.diagonal_add,
    ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Together with the adjoint, these two matrices determine all three spin-one components. -/
theorem raising_one : raising 2 =
    !![0, (Real.sqrt 2 : ℂ), 0; 0, 0, (Real.sqrt 2 : ℂ); 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [raising]

theorem sz_one : sz 2 = !![1, 0, 0; 0, 0, 0; 0, 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sz, Matrix.diagonal]

end Lean4QIntegrability.Spin
