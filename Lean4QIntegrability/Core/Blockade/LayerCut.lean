module

public import Lean4QIntegrability.Core.Blockade.Tiling
public import Lean4QIntegrability.Core.Matrix.SplitBounds
public import Lean4QIntegrability.Core.Matrix.LayerExchange

/-! # Stability under removal of flips in both layers -/

@[expose] public section

namespace Lean4QIntegrability.Blockade.Tiling
noncomputable section

open MatrixPath Physical

variable {L : ℕ}

theorem sum_hermitian (s : Finset (Fin L)) :
    (∑ i ∈ s, flip .periodic i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (flip_hermitian i).eq

/-- Distinct flips have zero cross trace. Each summand contributes at
most one in normalized squared norm. -/
theorem hsSquared_sum_flips_le (s : Finset (Fin L)) :
    hsSquared (∑ i ∈ s, flip .periodic i) ≤ s.card := by
  have pos : 0 < (Fintype.card (Basis .periodic L) : ℝ) := by
    rw [← periodicCount, periodicCount_eq_fib]
    have pos := Nat.fib_pos.mpr (Nat.succ_pos L)
    positivity
  rw [hsSquared, normalizedTrace, (sum_hermitian s).eq, trace_sum_flip_mul, Finset.inter_self,
    Complex.div_natCast_re, div_le_iff₀ pos, ← periodicCount, periodicCount_eq_fib]
  have fib : (Nat.fib (L - 1) : ℝ) ≤ Nat.fib (L + 1) :=
    by exact_mod_cast Nat.fib_mono (show L - 1 ≤ L + 1 by omega)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.re_ofNat, Complex.natCast_im,
    Complex.im_ofNat, mul_zero, sub_zero, zero_mul, Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem separated_of_parity (h : Even L) {i j : Fin L}
    (same : Even i.val ↔ Even j.val) : Chain.offset i 1 ≠ j := by
  rintro rfl
  rw [Nat.even_iff, Nat.even_iff, Chain.offset_val] at same
  rw [Nat.even_iff] at h
  by_cases small : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt small] at same
    omega
  rw [show i.val + 1 = L by omega, Nat.mod_self] at same
  omega

theorem commute_flips_of_parity (h : Even L) (s r : Finset (Fin L))
    (parity : ∀ i ∈ s, ∀ j ∈ r, Even i.val ↔ Even j.val) :
    Commute (∑ i ∈ s, flip .periodic i) (∑ i ∈ r, flip .periodic i) := by
  refine Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj => ?_
  by_cases eq : i = j
  · subst j
    exact Commute.refl _
  have same := parity i hi j hj
  exact flip_commute eq (separated_of_parity h same) (separated_of_parity h same.symm)

/-- Both layers act only at the selected sites. -/
def layerNorm (s : Finset (Fin L)) (t : ℝ) (ht : 0 ≤ t) : ℝ :=
  Real.sqrt (hsSquared (transportedLog (∑ i ∈ s with Even i.val, flip .periodic i)
    (∑ i ∈ s with ¬ Even i.val, flip .periodic i) t ht))

theorem layerNorm_univ (L : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    layerNorm (Finset.univ : Finset (Fin L)) t ht =
      Real.sqrt (hsSquared (transportedLog (evenFlips L) (oddFlips L) t ht)) := by
  simp only [layerNorm, evenFlips, oddFlips, Finset.sum_filter, ite_not]

private theorem layer_cut {A : Phys .periodic L} (ha : A.IsHermitian)
    (hL : Even L) (s : Finset (Fin L)) (p : Fin L → Prop) [DecidablePred p]
    (parity : ∀ i j, p i → p j → (Even i.val ↔ Even j.val))
    (t : ℝ) (ht : 0 < t) :
    |Real.sqrt (hsSquared (transportedLog A (∑ i with p i, flip .periodic i) t ht.le)) -
      Real.sqrt (hsSquared (transportedLog A (∑ i ∈ s with p i, flip .periodic i) t ht.le))| ≤
      Real.sqrt ((Finset.univ \ s).card : ℝ) := by
  let r := s.filter p
  let q := Finset.univ.filter p \ r
  have commute := commute_flips_of_parity hL r q
    (fun i hi j hj => parity i j (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2)
  have e := transportedLog_norm_sub_le ha (sum_hermitian r) (sum_hermitian q) commute ht
  have sum : (∑ i ∈ r, flip .periodic i) + ∑ i ∈ q, flip .periodic i =
      ∑ i with p i, flip .periodic i := by
    rw [add_comm]
    apply Finset.sum_sdiff
    exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  rw [sum] at e
  refine e.trans (Real.sqrt_le_sqrt ((hsSquared_sum_flips_le q).trans ?_))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  simp only [q, r, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ] at hj ⊢
  tauto

/-- Restoring any omitted sites changes the norm by at most twice
the square root of the number of those sites. The step size cancels. -/
theorem layerNorm_sub_le (hL : Even L) (s : Finset (Fin L)) (t : ℝ) (ht : 0 < t) :
    |layerNorm Finset.univ t ht.le (L := L) - layerNorm s t ht.le| ≤
      2 * Real.sqrt ((Finset.univ \ s).card : ℝ) := by
  let even (i : Fin L) := Even i.val
  let odd (i : Fin L) := ¬ Even i.val
  let A := ∑ i : Fin L with even i, flip .periodic i
  let D := ∑ i ∈ s with odd i, flip .periodic i
  have ha : A.IsHermitian := sum_hermitian _
  have hd : D.IsHermitian := sum_hermitian _
  have e := layer_cut ha hL s (fun i => ¬ Even i.val)
    (fun _ _ hi hj => iff_of_false hi hj) t ht
  have o := layer_cut hd hL s (fun i => Even i.val)
    (fun _ _ hi hj => iff_of_true hi hj) t ht
  rw [transportedLog_swap (sum_hermitian _) hd, transportedLog_swap (sum_hermitian _) hd] at o
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add e o)

end
end Lean4QIntegrability.Blockade.Tiling
