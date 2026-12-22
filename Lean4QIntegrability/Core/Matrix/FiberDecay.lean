module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! # Summing two exponential estimates with bounded cutoff multiplicities -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Finset

variable {α : Type*} {s : Finset α} {d : α → ℕ} {M : ℕ} {t C : ℝ}

private theorem sum_fiber_bound (cover : ∀ r, (s.filter fun x => d x = r).card ≤ M)
    {f : α → ℝ} {r : ℕ} {A : ℝ} (pos : 0 ≤ A) (bound : ∀ x ∈ s, d x = r → f x ≤ A) :
    ∑ x ∈ s with d x = r, f x ≤ M * A := by
  calc
    _ ≤ ∑ _x ∈ s.filter (fun x => d x = r), A :=
      Finset.sum_le_sum fun x hx => bound x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    _ = _ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cover r)) pos

private theorem geom_range (t : ℝ) (ht : 0 < t) (n : ℕ) :
    ∑ i ∈ range n, Real.exp (-t) ^ i ≤ (1 - Real.exp (-t))⁻¹ := by
  have lim := hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  exact lim.summable.sum_le_tsum _ (fun _ _ => by positivity) |>.trans_eq lim.tsum_eq

/-- Group a finite family by its cutoff. The first `j + k` fibers use
a common bound. Beyond them a geometric tail gives a bound that is
independent of the size of the family. -/
theorem sum_le_of_two_decays (cover : ∀ r, (s.filter fun x => d x = r).card ≤ M)
    {f : α → ℝ} (ht : 0 < t) (hc : 0 ≤ C) (j k : ℕ)
    (block : ∀ x ∈ s, f x ≤ Real.exp (-t * k) * C)
    (cut : ∀ x ∈ s, f x ≤ Real.exp (-t * ((d x : ℝ) - j)) * C) :
    ∑ x ∈ s, f x ≤ (j + (k : ℝ) + (1 - Real.exp (-t))⁻¹) *
      (M * (Real.exp (-t * k) * C)) := by
  let N := s.sup d + 1
  let A := (M : ℝ) * (Real.exp (-t * k) * C)
  have ha : 0 ≤ A := by unfold A; positivity
  have inside : ∀ x ∈ s, d x ∈ range (j + k + N) := by
    intro x hx
    have le := Finset.le_sup (f := d) hx
    rw [mem_range]
    unfold N
    omega
  rw [← sum_fiberwise_of_maps_to inside f, sum_range_add, add_mul]
  apply add_le_add
  · calc
      _ ≤ ∑ _ ∈ range (j + k), A :=
        sum_le_sum fun r _ => sum_fiber_bound cover (by positivity) (fun x hx _ => block x hx)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add]
  calc
    _ ≤ ∑ i ∈ range N, Real.exp (-t) ^ i * A := by
      apply sum_le_sum
      intro i _
      have eq : Real.exp (-t) ^ i * A =
          M * (Real.exp (-t * ((((j + k + i : ℕ) : ℝ)) - j)) * C) := by
        unfold A
        rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_add,
          show -t * ((j : ℝ) + k + i - j) = i * -t + -t * k by ring,
          Real.exp_add]
        ring
      rw [eq]
      exact sum_fiber_bound cover (by positivity) fun x hx hdx => hdx ▸ cut x hx
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (geom_range t ht N) ha

end
end Lean4QIntegrability.MatrixPath
