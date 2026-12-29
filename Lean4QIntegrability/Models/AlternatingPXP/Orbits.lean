module

public import Lean4QIntegrability.Models.AlternatingPXP.Parity
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Lean4QIntegrability.AlternatingPXP.Examples

open Blockade MatrixPath
noncomputable section

abbrev Six := Basis .periodic 6

def vacuum : Six := ⟨![0, 0, 0, 0, 0, 0], by decide⟩
def singleOdd : Six := ⟨![0, 0, 0, 0, 0, 1], by decide⟩
def doubleOdd : Six := ⟨![0, 0, 0, 1, 0, 1], by decide⟩
def allOdd : Six := ⟨![0, 1, 0, 1, 0, 1], by decide⟩

/-- On a legal six-site ring the even and odd occupation counts distinguish
the orbits of translation by two sites. -/
def orbit (x : Bits 6) : Fin 8 :=
  match (x 0).val + (x 2).val + (x 4).val, (x 1).val + (x 3).val + (x 5).val with
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 2
  | 0, 2 => 3
  | 1, 1 => 4
  | 2, 0 => 5
  | 0, 3 => 6
  | 3, 0 => 7
  | _, _ => 0

theorem orbit_zero : ∀ x : Six, orbit x.val = 0 ↔ x = vacuum := by decide +kernel

def isSingleton (i : Fin 8) : Bool := i == 0 || i == 6 || i == 7

def factor (i : Fin 8) : ℂ := if isSingleton i then 1 else (Real.sqrt 3 : ℂ)⁻¹

def embedding : Matrix Six (Fin 8) ℂ :=
  Matrix.of fun x i => if orbit x.val = i then factor i else 0

private theorem sqrt_three_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- The three singleton columns and five length-three orbit sums are orthonormal. -/
theorem embedding_isometry : embedding.conjTranspose * embedding = 1 := by
  have sizes : ∀ i : Fin 8,
      (∑ x : Six, if orbit x.val = i then 1 else 0 : ℕ) =
        if isSingleton i then 1 else 3 := by decide +kernel
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h : i = k
  · subst k
    rw [ite_eq_left rfl]
    calc
      _ = (↑(∑ x : Six, if orbit x.val = i then 1 else 0 : ℕ) : ℂ) * factor i ^ 2 := by
        rw [Nat.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        by_cases e : orbit x.val = i <;> cases m : isSingleton i <;>
          simp [embedding, e, factor, m, sq]
      _ = 1 := by
        rw [sizes i]
        cases m : isSingleton i
        · simp [factor, m, inv_pow, sqrt_three_sq]
        · simp [factor, m]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x _
    by_cases e : orbit x.val = i
    · simp [embedding, e, h]
    · simp [embedding, e]

/-- The tag 3 encodes the entry √3. All other tags encode their own values. -/
def evenTag (i k : Fin 8) : ℕ :=
  match i.val, k.val with
  | 0, 2 | 2, 0 | 5, 7 | 7, 5 => 3
  | 1, 4 | 4, 1 => 1
  | 2, 5 | 5, 2 => 2
  | _, _ => 0

def swapLayers : Fin 8 → Fin 8 := ![0, 2, 1, 5, 4, 3, 7, 6]

def tag (even : Bool) (i k : Fin 8) : ℕ :=
  if even then evenTag i k else evenTag (swapLayers i) (swapLayers k)

def reduced (even : Bool) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i k => if tag even i k = 3 then Real.sqrt 3 else (tag even i k : ℂ)

theorem reduced_hermitian (even : Bool) : (reduced even).IsHermitian := by
  have h : ∀ b i k, tag b i k = tag b k i := by decide +kernel
  ext i k
  simp [reduced, h even k i, apply_ite (starRingEnd ℂ)]

private def count (even : Bool) (i k : Fin 8) : ℕ :=
  if tag even i k = 3 then (if isSingleton i then 3 else 1) else tag even i k

private theorem normalized (even : Bool) (i k : Fin 8) :
    (count even i k : ℂ) * factor k = factor i * reduced even i k := by
  have pat : ∀ b i k, if tag b i k = 3 then isSingleton i ≠ isSingleton k
      else tag b i k = 0 ∨ isSingleton i = isSingleton k := by decide +kernel
  specialize pat even i k
  by_cases h : tag even i k = 3
  · rw [ite_eq_left h] at pat
    have sq3 := sqrt_three_sq
    have nz : (Real.sqrt 3 : ℂ) ≠ 0 := by
      intro he
      rw [he] at sq3
      norm_num at sq3
    have mul3 : (3 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ = Real.sqrt 3 := by
      rw [← sq3, sq, mul_assoc, mul_inv_cancel₀ nz, mul_one]
    cases hi : isSingleton i <;> cases hk : isSingleton k <;>
      simp [hi, hk] at pat <;> simp [count, reduced, factor, h, hi, hk, nz, mul3]
  · rw [ite_eq_right h] at pat
    rcases pat with hh | hh <;> simp [count, reduced, factor, h, hh, mul_comm]

private def toggle (j : Fin 6) (x : Bits 6) : Bits 6 :=
  fun i => if j = i then 1 - x i else x i

private theorem changes_iff (j : Fin 6) (x y : Six) :
    ChangesAt j x y ↔ toggle j x.val = y.val := by
  have bits : ∀ a b : Fin 2, a ≠ b ↔ 1 - a = b := by decide
  constructor
  · intro h
    funext i
    by_cases e : j = i
    · subst i
      simpa [toggle] using (bits _ _).mp h.2
    · simpa [toggle, e] using h.1 i e
  · intro h
    rw [ChangesAt, ← h]
    exact ⟨fun i he => by simp [toggle, he], (bits _ _).mpr (by simp [toggle])⟩

private def jump (j : Fin 6) (x : Bits 6) (k : Fin 8) : ℕ :=
  if Legal .periodic (toggle j x) ∧ orbit (toggle j x) = k then 1 else 0

private theorem count_flips : ∀ (x : Six) (b : Bool) (k : Fin 8),
    (∑ j : Fin 6, if decide (Even j.val) = b then jump j x.val k else 0) =
      count b (orbit x.val) k := by decide +kernel

private theorem flip_embedding (j : Fin 6) (x : Six) (k : Fin 8) :
    (flip .periodic j * embedding) x k = (jump j x.val k : ℂ) * factor k := by
  rw [Matrix.mul_apply]
  by_cases h : Legal .periodic (toggle j x.val)
  · let y : Six := ⟨_, h⟩
    rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
    · by_cases e : orbit (toggle j x.val) = k <;>
        simp [flip_entry, changes_iff, embedding, jump, h, e, y]
    · intro z _ hz
      have ne : toggle j x.val ≠ z.val := fun e => hz (Subtype.ext e.symm)
      simp [flip_entry, changes_iff, ne]
  · rw [Finset.sum_eq_zero]
    · simp [jump, h]
    · intro z _
      have ne : toggle j x.val ≠ z.val := fun e => h (e.symm ▸ z.property)
      simp [flip_entry, changes_iff, ne]

theorem intertwine_layer (even : Bool) : layer 6 even * embedding = embedding * reduced even := by
  ext x k
  rw [layer, Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem (orbit x.val) (Finset.mem_univ _)]
  · have diag : embedding x (orbit x.val) = factor (orbit x.val) := by simp [embedding]
    rw [diag, ← normalized, ← count_flips, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : decide (Even j.val) = even <;> simp [h, flip_embedding]
  · intro i _ hi
    simp [embedding, Ne.symm hi]

/-- The reduced matrix h, with both layers normalized in the orbit basis. -/
def reducedLog (t : ℝ) (ht : 0 ≤ t) : Matrix (Fin 8) (Fin 8) ℂ :=
  transportedLog (reduced true) (reduced false) t ht

theorem intertwine_log (t : ℝ) (ht : 0 ≤ t) :
    transportedLog (evenFlips 6) (oddFlips 6) t ht * embedding = embedding * reducedLog t ht := by
  rw [← layer_even, ← layer_odd]
  exact intertwine_transportedLog (layer_hermitian 6 true) (layer_hermitian 6 false)
    (reduced_hermitian true) (reduced_hermitian false) (intertwine_layer true)
    (intertwine_layer false) t ht

theorem log_from_vacuum (t : ℝ) (ht : 0 ≤ t) (x : Six) :
    transportedLog (evenFlips 6) (oddFlips 6) t ht x vacuum = factor (orbit x.val) * reducedLog t ht (orbit x.val) 0 := by
  have h := congrArg (fun M => M x 0) (intertwine_log t ht)
  change (transportedLog (evenFlips 6) (oddFlips 6) t ht * embedding) x 0 = (embedding * reducedLog t ht) x 0 at h
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single_of_mem vacuum
    (Finset.mem_univ _), Finset.sum_eq_single_of_mem (orbit x.val) (Finset.mem_univ _)] at h
  · have h0 : embedding vacuum 0 = 1 := by simp [embedding, orbit_zero, factor, isSingleton]
    have hx : embedding x (orbit x.val) = factor (orbit x.val) := by simp [embedding]
    rwa [h0, mul_one, hx] at h
  · intro i _ hi
    simp [embedding, Ne.symm hi]
  · intro y _ hy
    simp [embedding, orbit_zero, hy]

end
end Lean4QIntegrability.AlternatingPXP.Examples
