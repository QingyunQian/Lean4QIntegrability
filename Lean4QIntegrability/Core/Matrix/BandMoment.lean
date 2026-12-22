module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A uniform rate for linear growth with exponential off-diagonal decay

For fixed label at most two blocks are at any given distance. The first
and second moments of the decaying kernel absorb the label difference
from an exponential weight and the linear growth in the two labels. -/

namespace Lean4QIntegrability.MatrixPath

variable {n : ℕ} {C a t : ℝ}

private noncomputable def distanceMoment (a : ℝ) (d : ℕ) : ℝ :=
  ((d : ℝ) + d ^ 2) * Real.exp (-(a / 2) * d)

private theorem moment_nonneg (a : ℝ) (d : ℕ) : 0 ≤ distanceMoment a d := by
  unfold distanceMoment
  positivity

private theorem moment_summable (ha : 0 < a) : Summable (distanceMoment a) := by
  have h : 0 < a / 2 := by positivity
  unfold distanceMoment
  simpa only [add_mul, pow_one] using
    (Real.summable_pow_mul_exp_neg_nat_mul 1 h).add
      (Real.summable_pow_mul_exp_neg_nat_mul 2 h)

private theorem sum_dist_le (ha : 0 < a) (i : Fin n) :
    (∑ j : Fin n, distanceMoment a (Nat.dist i.val j.val)) ≤ 2 * ∑' d, distanceMoment a d := by
  let f := fun j : Fin n => Nat.dist i.val j.val
  have part (s : Finset (Fin n)) (hinj : Set.InjOn f ↑s) :
      ∑ j ∈ s, distanceMoment a (f j) ≤ ∑' d, distanceMoment a d := by
    rw [← Finset.sum_image hinj]
    exact (moment_summable ha).sum_le_tsum _ (fun _ _ => moment_nonneg _ _)
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j : Fin n => j.val ≤ i.val), two_mul]
  apply add_le_add
  · apply part
    intro j hj k hk h
    have := (Finset.mem_filter.mp hj).2
    have := (Finset.mem_filter.mp hk).2
    dsimp only [f, Nat.dist] at h
    exact Fin.ext (by omega)
  · apply part
    intro j hj k hk h
    have := (Finset.mem_filter.mp hj).2
    have := (Finset.mem_filter.mp hk).2
    dsimp only [f, Nat.dist] at h
    exact Fin.ext (by omega)

private theorem exp_diff_le {x u : ℝ} (h : |x| ≤ u) :
    |Real.exp x - 1| ≤ u * Real.exp u := by
  have hu := (abs_nonneg x).trans h
  obtain ⟨hi, lo⟩ := abs_le.mp h
  refine abs_le.mpr ⟨?_, ?_⟩
  · have le : u ≤ u * Real.exp u := le_mul_of_one_le_right hu (Real.one_le_exp hu)
    linarith only [le, hi, Real.add_one_le_exp x]
  · have le := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at le
    linarith only [le, Real.exp_le_exp.mpr lo]

private theorem exp_delta_decay {i j : ℕ} (ht : 0 ≤ t) (small : t ≤ a / 2) :
    |Real.exp (t * ((i : ℝ) - j)) - 1| * Real.exp (-a * Nat.dist i j) ≤
      t * Nat.dist i j * Real.exp (-(a / 2) * Nat.dist i j) := by
  have dist : |(i : ℝ) - j| = (Nat.dist i j : ℝ) := by
    rcases le_total i j with le | le
    · rw [Nat.dist_eq_sub_of_le le, Nat.cast_sub le, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le))]
    · rw [Nat.dist_eq_sub_of_le_right le, Nat.cast_sub le,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le))]
  have h : |t * ((i : ℝ) - j)| ≤ t * Nat.dist i j := by
    rw [abs_mul, abs_of_nonneg ht, dist]
  apply (mul_le_mul_of_nonneg_right (exp_diff_le h) (Real.exp_pos _).le).trans
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr small) (Nat.cast_nonneg (α := ℝ) (Nat.dist i j))]

private theorem two_labels (i j : ℕ) (x y : ℝ) :
    (1 + (i : ℝ) + j) * x * y ≤
      (1 + (Nat.dist i j : ℝ)) * ((1 + (i : ℝ)) * x ^ 2 + (1 + (j : ℝ)) * y ^ 2) := by
  have hi : (j : ℝ) ≤ i + (Nat.dist i j : ℝ) := by
    exact_mod_cast (show j ≤ i + Nat.dist i j by unfold Nat.dist; omega)
  have hj : (i : ℝ) ≤ j + (Nat.dist i j : ℝ) := by
    exact_mod_cast (show i ≤ j + Nat.dist i j by unfold Nat.dist; omega)
  have h1 : 1 + (i : ℝ) + j ≤ 2 * (1 + Nat.dist i j) * (1 + i) := by
    nlinarith only [hi, show (0 : ℝ) ≤ Nat.dist i j by positivity,
      show (0 : ℝ) ≤ (i : ℝ) * Nat.dist i j by positivity]
  have h2 : 1 + (i : ℝ) + j ≤ 2 * (1 + Nat.dist i j) * (1 + j) := by
    nlinarith only [hj, show (0 : ℝ) ≤ Nat.dist i j by positivity,
      show (0 : ℝ) ≤ (j : ℝ) * Nat.dist i j by positivity]
  nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg x),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg y),
    mul_nonneg (by positivity : 0 ≤ 1 + (i : ℝ) + j) (sq_nonneg (x - y))]

private theorem term_bound (hC : 0 ≤ C) (ht : 0 ≤ t) (small : t ≤ a / 2)
    (i j : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (t * ((i : ℝ) - j)) - 1| *
      (C * (1 + (i : ℝ) + j) * Real.exp (-a * Nat.dist i j)) * x * y ≤
      C * t * (distanceMoment a (Nat.dist i j) * ((1 + (i : ℝ)) * x ^ 2 + (1 + (j : ℝ)) * y ^ 2)) := by
  have first := mul_le_mul_of_nonneg_right (exp_delta_decay (i := i) (j := j) ht small)
    (by positivity : 0 ≤ C * (1 + (i : ℝ) + j) * x * y)
  have second := mul_le_mul_of_nonneg_left (two_labels i j x y)
    (by positivity : 0 ≤ C * t * Nat.dist i j * Real.exp (-(a / 2) * Nat.dist i j))
  unfold distanceMoment
  linarith only [first, second]

private theorem sum_moments (ha : 0 < a) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ∑ i, ∑ j, distanceMoment a (Nat.dist i.val j.val) * (d i + d j) ≤
      4 * (∑' r, distanceMoment a r) * (∑ i, d i) := by
  let f := fun i j : Fin n => distanceMoment a (Nat.dist i.val j.val)
  have left : ∑ i, ∑ j, f i j * d i ≤ (2 * ∑' r, distanceMoment a r) * (∑ i, d i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_dist_le ha i) (hd i)
  have same : ∑ i, ∑ j, f i j * d j = ∑ i, ∑ j, f i j * d i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [f, Nat.dist_comm j.val i.val]
  change ∑ i, ∑ j, f i j * (d i + d j) ≤ _
  simp only [mul_add, Finset.sum_add_distrib, same]
  linarith only [left]

/-- A propagation rate independent of the number and ranks of the blocks. -/
@[expose] public noncomputable def bandFlowRate (C a : ℝ) : ℝ :=
  4 * C * (∑' d : ℕ, ((d : ℝ) + d ^ 2) * Real.exp (-(a / 2) * d)) * max 1 (a / 2)

public theorem bandFlowRate_nonneg (hC : 0 ≤ C) (a : ℝ) : 0 ≤ bandFlowRate C a := by
  have hsum : 0 ≤ ∑' d, distanceMoment a d := tsum_nonneg (moment_nonneg a)
  change 0 ≤ 4 * C * (∑' d, distanceMoment a d) * max 1 (a / 2)
  positivity

/-- Closed form of the exponential propagation rate. -/
public theorem bandFlowRate_eq (C : ℝ) (ha : 0 < a) :
    bandFlowRate C a =
      8 * C * max 1 (a / 2) * Real.exp (-(a / 2)) / (1 - Real.exp (-(a / 2))) ^ 3 := by
  let q := Real.exp (-(a / 2))
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h : ∑' d : ℕ, ((d : ℝ) + d ^ 2) * Real.exp (-(a / 2) * d) =
      q / (1 - q) ^ 2 + q * (1 + q) / (1 - q) ^ 3 := by
    simpa only [q, add_mul, mul_comm (-(a / 2)), Real.exp_nat_mul] using
      ((hasSum_coe_mul_geometric_of_norm_lt_one hr).add
        (hasSum_sq_mul_geometric_of_norm_lt_one hr)).tsum_eq
  rw [bandFlowRate, h]
  have hden := sub_pos.mpr hq
  change _ = 8 * C * max 1 (a / 2) * q / (1 - q) ^ 3
  field_simp
  ring

/-- The weighted change in a decaying kernel costs the norm and the
first moment of the block masses. -/
public theorem bandFlowRate_sum_le (hC : 0 ≤ C) (ha : 0 < a) (ht : 0 ≤ t)
    (small : t ≤ a / 2) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i : Fin n, ∑ j : Fin n,
      |Real.exp (t * ((i.val : ℝ) - j.val)) - 1| *
        (C * (1 + (i.val : ℝ) + j.val) * Real.exp (-a * Nat.dist i.val j.val)) * x i * x j) ≤
      bandFlowRate C a * (∑ i, x i ^ 2) +
        bandFlowRate C a * t * (∑ i, (i.val : ℝ) * x i ^ 2) := by
  let d := fun i : Fin n => (1 + (i.val : ℝ)) * x i ^ 2
  have e : ∑ i, d i = (∑ i, x i ^ 2) + (∑ i, (i.val : ℝ) * x i ^ 2) := by
    simp only [d, add_mul, one_mul, Finset.sum_add_distrib]
  have s := sum_moments ha d (fun i => by unfold d; positivity)
  rw [e] at s
  have first := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      term_bound hC ht small i.val j.val (hx i) (hx j)
  refine first.trans ?_
  simp only [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left s (mul_nonneg hC ht)).trans
  let k := 4 * C * (∑' r, distanceMoment a r)
  have hk : 0 ≤ k := mul_nonneg (by positivity) (tsum_nonneg (moment_nonneg a))
  have h1 : k * t ≤ bandFlowRate C a :=
    mul_le_mul_of_nonneg_left (small.trans (le_max_right _ _)) hk
  have h2 : k ≤ bandFlowRate C a := le_mul_of_one_le_right hk (le_max_left _ _)
  have h3 := mul_le_mul_of_nonneg_right h1
    (show 0 ≤ ∑ i, x i ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ht)
    (show 0 ≤ ∑ i, (i.val : ℝ) * x i ^ 2 from Finset.sum_nonneg fun _ _ => by positivity)
  unfold k at h3 h4
  linarith only [h3, h4]

end Lean4QIntegrability.MatrixPath
