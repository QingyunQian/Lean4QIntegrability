module

public import Lean4QIntegrability.Core.Blockade.Counting
public import Lean4QIntegrability.Core.Physical.Adapters
public import Lean4QIntegrability.Core.Physical.Thermodynamic
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Fibonacci
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Physical traces of sums of legal flips

Different sites contribute orthogonally in the physical trace. Counting
directed flips determines both the finite-size variance and its limit,
including along an arbitrary subfamily of allowed lengths. -/

@[expose] public section

open Filter Topology

namespace Lean4QIntegrability
namespace Blockade

variable {L : ℕ} {b : Boundary}

theorem trace_flip (i : Fin L) : Matrix.trace (flip b i) = 0 := by
  simp [Matrix.trace, flip_entry, ChangesAt]

theorem trace_pxp (b : Boundary) (L : ℕ) : Matrix.trace (pxp b L) = 0 := by
  simp [pxp, Matrix.trace_sum, trace_flip]

/-- Two flips at distinct sites cannot return to the original word. -/
theorem trace_flip_mul_of_ne {i j : Fin L} (h : i ≠ j) :
    Matrix.trace (flip b i * flip b j) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases e : ChangesAt i x y
  · have no : ¬ChangesAt j y x := fun f => e.2 (f.1 i h.symm).symm
    simp [flip_entry, no]
  simp [flip_entry, e]

/-- A directed legal flip contributes one to the trace of the square. -/
theorem trace_flip_sq (i : Fin L) :
    Matrix.trace (flip .periodic i ^ 2) = 2 * (Nat.fib (L - 1) : ℂ) := by
  have h : Matrix.trace (flip .periodic i ^ 2) = (flipCount i : ℂ) := by
    rw [flipCount, Fintype.card_subtype, ← Finset.sum_boole, Fintype.sum_prod_type, pow_two]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases e : ChangesAt i x y
    · have f : ChangesAt i y x := ⟨fun j hj => (e.1 j hj).symm, e.2.symm⟩
      simp [flip_entry, e, f]
    simp [flip_entry, e]
  rw [h, flipCount_eq_fib]
  simp

/-- Only the intersection of two sets of sites contributes to the trace. -/
theorem trace_sum_flip_mul (s t : Finset (Fin L)) :
    Matrix.trace ((∑ i ∈ s, flip .periodic i) * ∑ j ∈ t, flip .periodic j) =
      ((s ∩ t).card : ℂ) * (2 * Nat.fib (L - 1)) := by
  have eq (i j : Fin L) :
      Matrix.trace (flip .periodic i * flip .periodic j) =
        if i = j then 2 * (Nat.fib (L - 1) : ℂ) else 0 := by
    by_cases e : i = j
    · subst j
      simp only [ite_true, ← pow_two, trace_flip_sq]
    rw [trace_flip_mul_of_ne e, ite_eq_right e]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Matrix.trace_sum, eq, Finset.sum_ite_eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter]

theorem trace_pxp_sq (L : ℕ) :
    Matrix.trace (pxp .periodic L ^ 2) = (L : ℂ) * (2 * Nat.fib (L - 1)) := by
  simp [pxp, pow_two, trace_sum_flip_mul]

private theorem evenFlips_eq (L : ℕ) :
    evenFlips L = ∑ i : Fin L with Even i.val, flip .periodic i := by
  rw [evenFlips, Finset.sum_filter]

private theorem oddFlips_eq (L : ℕ) :
    oddFlips L = ∑ i : Fin L with ¬Even i.val, flip .periodic i := by
  simp only [oddFlips, Finset.sum_filter, ite_not]

/-- Orthogonality does not require the two layers to have equal size. -/
theorem trace_evenFlips_mul_oddFlips (L : ℕ) :
    Matrix.trace (evenFlips L * oddFlips L) = 0 := by
  rw [evenFlips_eq, oddFlips_eq, trace_sum_flip_mul]
  have empty : Finset.univ.filter (fun i : Fin L => Even i.val) ∩
      Finset.univ.filter (fun i : Fin L => ¬Even i.val) = ∅ := by
    ext i
    simp
  rw [empty]
  simp

theorem hsSquared_evenFlips_add_oddFlips (L : ℕ) :
    Physical.hsSquared (evenFlips L) + Physical.hsSquared (oddFlips L) =
      Physical.hsSquared (pxp .periodic L) := by
  have herm (s : Finset (Fin L)) :
      (∑ i ∈ s, flip .periodic i).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum, (flip_hermitian _).eq]
  have he : (evenFlips L).IsHermitian := by rw [evenFlips_eq]; exact herm _
  have ho : (oddFlips L).IsHermitian := by rw [oddFlips_eq]; exact herm _
  have swap : Matrix.trace (oddFlips L * evenFlips L) = 0 :=
    (Matrix.trace_mul_comm _ _).trans (trace_evenFlips_mul_oddFlips L)
  simp only [Physical.hsSquared, Physical.normalizedTrace, he.eq, ho.eq,
    Matrix.conjTranspose_add, ← evenFlips_add_oddFlips, add_mul, mul_add, Matrix.trace_add, swap,
    trace_evenFlips_mul_oddFlips, add_zero, zero_add, add_div, Complex.add_re]

theorem normalizedTrace_pxp_sq_div (hL : 0 < L) :
    Physical.normalizedTrace (pxp .periodic L ^ 2) / L =
      2 * (Nat.fib (L - 1) : ℂ) / (Nat.fib (L - 1) + (Nat.fib (L + 1) : ℂ)) := by
  have nz : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [Physical.normalizedTrace, trace_pxp_sq, ← periodicCount, periodicCount_eq_fib,
    Nat.cast_add, div_right_comm, mul_div_cancel_left₀ _ nz]

theorem hsSquared_pxp_div (hL : 0 < L) :
    Physical.hsSquared (pxp .periodic L) / L =
      2 * (Nat.fib (L - 1) : ℝ) / (Nat.fib (L - 1) + (Nat.fib (L + 1) : ℝ)) := by
  rw [Physical.hsSquared, pxp_hermitian.eq, ← pow_two, ← Complex.div_natCast_re,
    normalizedTrace_pxp_sq_div hL, ← Nat.cast_add, Complex.div_natCast_re]
  simp

/-- The ratio of consecutive Fibonacci numbers determines the limiting
density of directed legal flips. -/
theorem tendsto_hsSquared_pxp_div :
    Tendsto (fun L : ℕ => Physical.hsSquared (pxp .periodic L) / L) atTop
      (𝓝 (2 / (2 + Real.goldenRatio))) := by
  have ratio := tendsto_fib_succ_div_fib_atTop.comp (tendsto_sub_atTop_nat 1)
  have two : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have pos := Real.goldenRatio_pos
  refine (two.div (two.add ratio) (by positivity)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  change 2 / (2 + (Nat.fib (L - 1 + 1) : ℝ) / Nat.fib (L - 1)) =
    Physical.hsSquared (pxp .periodic L) / L
  rw [hsSquared_pxp_div (by omega), show L + 1 = L - 1 + 2 by omega, Nat.fib_add_two,
    Nat.cast_add]
  have positive : 0 < (Nat.fib (L - 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < L - 1)
  field_simp
  ring

theorem tendsto_variance_pxp_div :
    Tendsto (fun L : ℕ => (Physical.normalizedTrace (pxp .periodic L ^ 2)).re / L)
      atTop (𝓝 (2 / (2 + Real.goldenRatio))) := by
  simpa only [Physical.hsSquared, pxp_hermitian.eq, pow_two] using tendsto_hsSquared_pxp_div

end Blockade

/-- Restricting the PXP family to the allowed sizes of any periodic
blockade family gives a positive variance limit in the length filter.
The unboundedness of allowed sizes is a separate scope condition. -/
theorem BlockadeFamily.positiveVariance_pxp (H : BlockadeFamily .periodic) :
    H.toPhysical.PositiveVariance (fun L _ => Blockade.pxp .periodic L) := by
  have pos := Real.goldenRatio_pos
  refine ⟨2 / (2 + Real.goldenRatio), by positivity, ?_⟩
  have grow : Tendsto (fun L : H.toPhysical.sizes => L.val) H.toPhysical.lengthFilter atTop :=
    tendsto_comap
  refine (Blockade.tendsto_variance_pxp_div.comp grow).congr' (Eventually.of_forall ?_)
  intro L
  have centered : Physical.centered (Blockade.pxp .periodic L.val) =
      Blockade.pxp .periodic L.val := by
    simp [Physical.centered, Physical.normalizedTrace, Blockade.trace_pxp]
  change _ = (Physical.normalizedTrace (Physical.centered (Blockade.pxp .periodic L.val) ^ 2)).re /
    L.val
  rw [centered]
  rfl

end Lean4QIntegrability
