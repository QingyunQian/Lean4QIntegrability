module

public import Lean4QIntegrability.Core.Matrix.BandPropagation
public import Lean4QIntegrability.Core.Matrix.TransportedLog

/-! # Uniform exponential weights for forward and backward transport

Time reversal on a subinterval gives the same bound for the adjoint of
the propagator, without estimating conjugation of the generator by the
full evolution. -/

namespace Lean4QIntegrability.MatrixPath

open Matrix Set
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {P : Fin n → Matrix ι ι ℂ} {C a s B t₀ : ℝ}
variable {A V : ℝ → Matrix ι ι ℂ}

local notation (name := bandTransportAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)

private theorem reverse_time (hs : s ∈ Icc 0 B) :
    MapsTo (fun u => s - u) (Icc 0 s) (Icc 0 B) :=
  fun _ hu => ⟨sub_nonneg.mpr hu.2, (sub_le_self _ hu.1).trans hs.2⟩

/-- Run a unitary evolution backwards from any intermediate time. The
new generator is the negative generator at the reflected time. -/
public theorem Solves.reverse_unitary (hV : Solves A 0 B 1 V)
    (skew : ∀ u ∈ Icc 0 B, star (A u) = -A u) (hs : s ∈ Icc 0 B) :
    Solves (fun u => -A (s - u)) 0 s 1 (fun u => V (s - u) * star (V s)) := by
  refine ⟨?_, fun u hu => ?_⟩
  · simp only [sub_zero]
    exact mem_unitaryGroup_iff.mp (hV.unitary skew s hs)
  · have d : HasDerivWithinAt (fun t => s - t) (-1) (Icc 0 s) u :=
      (hasDerivWithinAt_id u (Icc 0 s)).const_sub s
    have rev := (hV.2 _ (reverse_time hs hu)).scomp u d (reverse_time hs)
    refine (rev.mul_const (star (V s))).congr_deriv ?_
    rw [neg_smul, one_smul, neg_mul, neg_mul, mul_assoc]

private theorem mul_action (M N : Matrix ι ι ℂ) (z : EuclideanSpace ℂ ι) :
    T (M * N) z = T M (T N z) := by rw [map_mul]; rfl

/-- The weighted vector norm increases with the exponent. -/
public theorem BlockResolution.bandWeight_apply_mono (hP : BlockResolution P)
    (z : EuclideanSpace ℂ ι) {r t : ℝ} (le : r ≤ t) :
    ‖T (bandWeight P r) z‖ ≤ ‖T (bandWeight P t) z‖ := by
  have cut (u : ℝ) (i : Fin n) :
      ‖T (P i) (T (bandWeight P u) z)‖ =
        Real.exp (u * i.val) * ‖T (P i) z‖ := by
    rw [← mul_action, hP.mul_bandWeight, ← Complex.coe_smul, map_smul,
      _root_.smul_apply, Complex.coe_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← hP.sum_norm_sq, ← hP.sum_norm_sq]
  apply Finset.sum_le_sum
  intro i _
  rw [cut, cut]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right le (by positivity))) (norm_nonneg _)) 2

private theorem vector_solution (hV : Solves A 0 B 1 V) (x : EuclideanSpace ℂ ι)
    (u : ℝ) (hu : u ∈ Icc 0 B) :
    HasDerivWithinAt (fun v => T (V v) x) (T (A u) (T (V u) x)) (Icc 0 B) u := by
  let e : Matrix ι ι ℂ →L[ℝ] EuclideanSpace ℂ ι := LinearMap.toContinuousLinearMap
    { toFun := fun M => T M x
      map_add' := fun M N => by rw [map_add, _root_.add_apply]
      map_smul' := fun r M => by
        rw [RingHom.id_apply, ← Complex.coe_smul, map_smul, _root_.smul_apply, Complex.coe_smul] }
  have ap (M : Matrix ι ι ℂ) : e M = T M x := rfl
  have d := e.hasFDerivAt.comp_hasDerivWithinAt u (hV.2 u hu)
  simpa only [Function.comp_def, ap, mul_action] using d

private theorem fixed_radius (hP : BlockResolution P) {K : ℝ}
    (hK : 0 ≤ K) (ht₀ : 0 ≤ t₀) (le : s ≤ B) {x y : EuclideanSpace ℂ ι}
    (bound : ‖T (bandWeight P (t₀ * Real.exp (-K * s))) y‖ ≤
      Real.exp (K * s) * ‖T (bandWeight P t₀) x‖) :
    ‖T (bandWeight P (t₀ * Real.exp (-K * B))) y‖ ≤
      Real.exp (K * B) * ‖T (bandWeight P t₀) x‖ := by
  exact (hP.bandWeight_apply_mono y (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left le (neg_nonpos.mpr hK))) ht₀)).trans
      (bound.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left le hK)) (norm_nonneg _)))

private theorem solves_step (hP : BlockResolution P) (hC : 0 ≤ C) (ha : 0 < a)
    (ht₀ : 0 ≤ t₀) (small : t₀ ≤ a / 2) (hV : Solves A 0 B 1 V)
    (skew : ∀ u ∈ Icc 0 B, star (A u) = -A u)
    (bound : ∀ u ∈ Icc 0 B, ∀ i j, ‖P i * A u * P j‖ ≤
      C * (1 + (i.val : ℝ) + j.val) * Real.exp (-a * Nat.dist i.val j.val))
    (hs : s ∈ Icc 0 B) (x : EuclideanSpace ℂ ι) :
    ‖T (bandWeight P (t₀ * Real.exp (-bandFlowRate C a * s))) (T (V s) x)‖ ≤
      Real.exp (bandFlowRate C a * s) * ‖T (bandWeight P t₀) x‖ := by
  have h := hP.norm_bandWeight_flow_le hC ha ht₀ small (vector_solution hV x) skew bound hs
  rw [hV.1, map_one] at h
  exact h

/-- Uniform forward estimate on the whole time interval, with the final
radius on the left and the initial radius on the right. -/
public theorem BlockResolution.norm_bandWeight_solves_le (hP : BlockResolution P)
    (hC : 0 ≤ C) (ha : 0 < a) (ht₀ : 0 ≤ t₀) (small : t₀ ≤ a / 2)
    (hV : Solves A 0 B 1 V) (skew : ∀ u ∈ Icc 0 B, star (A u) = -A u)
    (bound : ∀ u ∈ Icc 0 B, ∀ i j, ‖P i * A u * P j‖ ≤
      C * (1 + (i.val : ℝ) + j.val) * Real.exp (-a * Nat.dist i.val j.val))
    (hs : s ∈ Icc 0 B) (x : EuclideanSpace ℂ ι) :
    ‖T (bandWeight P (t₀ * Real.exp (-bandFlowRate C a * B))) (T (V s) x)‖ ≤
      Real.exp (bandFlowRate C a * B) * ‖T (bandWeight P t₀) x‖ :=
  fixed_radius hP (bandFlowRate_nonneg hC a) ht₀ hs.2
    (solves_step hP hC ha ht₀ small hV skew bound hs x)

/-- Uniform backward estimate. Reversing only the part of the evolution
up to the observation time reproduces the same decay assumption. -/
public theorem BlockResolution.norm_bandWeight_star_solves_le (hP : BlockResolution P)
    (hC : 0 ≤ C) (ha : 0 < a) (ht₀ : 0 ≤ t₀) (small : t₀ ≤ a / 2)
    (hV : Solves A 0 B 1 V) (skew : ∀ u ∈ Icc 0 B, star (A u) = -A u)
    (bound : ∀ u ∈ Icc 0 B, ∀ i j, ‖P i * A u * P j‖ ≤
      C * (1 + (i.val : ℝ) + j.val) * Real.exp (-a * Nat.dist i.val j.val))
    (hs : s ∈ Icc 0 B) (x : EuclideanSpace ℂ ι) :
    ‖T (bandWeight P (t₀ * Real.exp (-bandFlowRate C a * B))) (T (star (V s)) x)‖ ≤
      Real.exp (bandFlowRate C a * B) * ‖T (bandWeight P t₀) x‖ := by
  apply fixed_radius hP (bandFlowRate_nonneg hC a) ht₀ hs.2
  have rev := hV.reverse_unitary skew hs
  have h := solves_step hP hC ha ht₀ small rev (fun u hu => by
      rw [star_neg, skew _ (reverse_time hs hu)])
    (fun u hu i j => by
      rw [mul_neg, neg_mul, norm_neg]
      exact bound _ (reverse_time hs hu) i j)
    (right_mem_Icc.mpr hs.1) x
  simpa only [sub_self, hV.1, Matrix.one_mul] using h

variable {X Y : Matrix ι ι ℂ}

private theorem split_restrict (X Y : Matrix ι ι ℂ) (hs : s ∈ Icc 0 B) :
    splitTransport X Y s hs.1 =
      transport (splitUnitary X Y) (contDiff_splitUnitary X Y) (splitUnitary_mem X Y)
        (hs.1.trans hs.2) s := by
  have sol := transport_solves (contDiff_splitUnitary X Y) (splitUnitary_mem X Y)
    (hs.1.trans hs.2)
  exact transport_eqOn (contDiff_splitUnitary X Y) (splitUnitary_mem X Y) hs.1
    ⟨sol.1, fun u hu => (sol.2 u ⟨hu.1, hu.2.trans hs.2⟩).mono (Icc_subset_Icc le_rfl hs.2)⟩
    (right_mem_Icc.mpr hs.1)

/-- Forward estimate for the end value of a split transport at any time
in the given interval. -/
public theorem BlockResolution.norm_bandWeight_splitTransport_le (hP : BlockResolution P)
    (hC : 0 ≤ C) (ha : 0 < a) (ht₀ : 0 ≤ t₀) (small : t₀ ≤ a / 2)
    (bound : ∀ u ∈ Icc 0 B, ∀ i j, ‖P i * generator (splitUnitary X Y) u * P j‖ ≤
      C * (1 + (i.val : ℝ) + j.val) * Real.exp (-a * Nat.dist i.val j.val))
    (hs : s ∈ Icc 0 B) (x : EuclideanSpace ℂ ι) :
    ‖T (bandWeight P (t₀ * Real.exp (-bandFlowRate C a * B)))
      (T (splitTransport X Y s hs.1) x)‖ ≤
      Real.exp (bandFlowRate C a * B) * ‖T (bandWeight P t₀) x‖ := by
  rw [split_restrict X Y hs]
  exact hP.norm_bandWeight_solves_le hC ha ht₀ small
    (transport_solves (contDiff_splitUnitary X Y) (splitUnitary_mem X Y) (hs.1.trans hs.2))
    (fun u _ => generator_skew (contDiff_splitUnitary X Y) (splitUnitary_mem X Y) u) bound hs x

/-- Backward estimate for the end value of a split transport at any time
in the given interval. -/
public theorem BlockResolution.norm_bandWeight_star_splitTransport_le (hP : BlockResolution P)
    (hC : 0 ≤ C) (ha : 0 < a) (ht₀ : 0 ≤ t₀) (small : t₀ ≤ a / 2)
    (bound : ∀ u ∈ Icc 0 B, ∀ i j, ‖P i * generator (splitUnitary X Y) u * P j‖ ≤
      C * (1 + (i.val : ℝ) + j.val) * Real.exp (-a * Nat.dist i.val j.val))
    (hs : s ∈ Icc 0 B) (x : EuclideanSpace ℂ ι) :
    ‖T (bandWeight P (t₀ * Real.exp (-bandFlowRate C a * B)))
      (T (star (splitTransport X Y s hs.1)) x)‖ ≤
      Real.exp (bandFlowRate C a * B) * ‖T (bandWeight P t₀) x‖ := by
  rw [split_restrict X Y hs]
  exact hP.norm_bandWeight_star_solves_le hC ha ht₀ small
    (transport_solves (contDiff_splitUnitary X Y) (splitUnitary_mem X Y) (hs.1.trans hs.2))
    (fun u _ => generator_skew (contDiff_splitUnitary X Y) (splitUnitary_mem X Y) u) bound hs x

end Lean4QIntegrability.MatrixPath
