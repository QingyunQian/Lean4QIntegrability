module

public import Lean4QIntegrability.Core.Spin.Pauli
public import Lean4QIntegrability.Core.Lattice.Locality
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Lean4QIntegrability

/-- A Pauli string on an ordered chain of N sites. -/
abbrev PauliWord (N : ℕ) := PauliString (Fin N)

abbrev PauliWord.matrix {N} (w : PauliWord N) := w.toOp

@[simp] theorem Chain.offset_zero {N} (j : Fin N) : Chain.offset j 0 = j := by
  apply Fin.ext
  simp [Nat.mod_eq_of_lt j.isLt]

instance : Fintype Pauli where
  elems := {.I, .X, .Y, .Z}
  complete p := by cases p <;> simp

namespace Pauli

/-- Single-site multiplication, with the complex phase recorded separately. -/
def combine : Pauli → Pauli → Pauli
  | .I, q => q
  | q, .I => q
  | .X, .Y | .Y, .X => .Z
  | .Y, .Z | .Z, .Y => .X
  | .Z, .X | .X, .Z => .Y
  | _, _ => .I

def phase : Pauli → Pauli → ℂ
  | .X, .Y | .Y, .Z | .Z, .X => Complex.I
  | .Y, .X | .Z, .Y | .X, .Z => -Complex.I
  | _, _ => 1

theorem entry_mul (p q : Pauli) (s t : Fin 2) :
    (∑ u : Fin 2, p.matrix s u * q.matrix u t) =
      phase p q * (combine p q).matrix s t := by
  cases p <;> cases q <;> fin_cases s <;> fin_cases t <;>
    norm_num [matrix, phase, combine, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, Complex.I_mul_I]

@[simp] theorem combine_eq_I (p q : Pauli) : combine p q = .I ↔ p = q := by
  cases p <;> cases q <;> decide

end Pauli

namespace PauliWord

def combine {N} (w v : PauliWord N) : PauliWord N :=
  fun i => (w i).combine (v i)

def phase {N} (w v : PauliWord N) : ℂ := ∏ i, (w i).phase (v i)

theorem matrix_mul {N} (w v : PauliWord N) :
    w.matrix * v.matrix = w.phase v • (w.combine v).matrix := by
  ext s t
  simp only [Matrix.mul_apply, PauliWord.matrix, PauliString.toOp, Op.tensor_apply, Matrix.smul_apply, smul_eq_mul,
    phase, combine, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin N) (u : Fin 2) => (w i).matrix (s i) u * (v i).matrix u (t i))]
  exact Finset.prod_congr rfl fun i _ => Pauli.entry_mul _ _ _ _

theorem trace_matrix {N} (w : PauliWord N) :
    w.matrix.trace = if ∀ i, w i = .I then (2 : ℂ) ^ N else 0 := by
  classical
  have ht (p : Pauli) : (∑ a : Fin 2, p.matrix a a) = if p = .I then 2 else 0 := by
    cases p <;> norm_num [Pauli.matrix, Fin.sum_univ_two]
  simp only [Matrix.trace, Matrix.diag_apply, PauliWord.matrix, PauliString.toOp, Op.tensor_apply]
  rw [← Fintype.prod_sum (fun (i : Fin N) (u : Fin 2) => (w i).matrix u u)]
  simp only [ht]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Normalized Hilbert–Schmidt coordinate in the Hermitian Pauli basis. -/
noncomputable def coeff {N} (w : PauliWord N) (Q : Op (Fin 2) (Fin N)) : ℂ :=
  (w.matrix * Q).trace / (2 : ℂ)^N

@[simp] theorem coeff_matrix {N} (w v : PauliWord N) :
    w.coeff v.matrix = if w = v then 1 else 0 := by
  classical
  have h : (∀ i, (w.combine v) i = .I) ↔ w = v := by
    simp [combine, funext_iff]
  simp only [coeff, matrix_mul, Matrix.trace_smul, trace_matrix, h, smul_eq_mul]
  split_ifs with he
  · subst v
    have same (p : Pauli) : p.phase p = 1 := by cases p <;> rfl
    simp [phase, same]
  · simp

@[simp] theorem coeff_zero {N} (w : PauliWord N) : w.coeff 0 = 0 := by simp [coeff]

@[simp] theorem coeff_add {N} (w : PauliWord N) (A B : Op (Fin 2) (Fin N)) :
    w.coeff (A+B) = w.coeff A + w.coeff B := by simp [coeff, mul_add, add_div]

@[simp] theorem coeff_smul {N} (w : PauliWord N) (a : ℂ) (A : Op (Fin 2) (Fin N)) :
    w.coeff (a • A) = a * w.coeff A := by
  simp [coeff, smul_eq_mul, mul_div_assoc]

end PauliWord
end Lean4QIntegrability
