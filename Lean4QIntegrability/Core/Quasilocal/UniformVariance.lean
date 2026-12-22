module

public import Lean4QIntegrability.Core.Quasilocal.Energy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Compactness.Compact

/-! # Uniform finite-size bounds for independent thermodynamic directions

Polarization gives convergence of each entry of the covariance matrix.
Compactness on the unit sphere then gives bounds uniform in the real
direction as well as in all sufficiently large allowed lengths. -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Filter Topology Matrix

variable {m : ℕ}

/-- A small positive number and its reciprocal bound the quadratic
function on the unit sphere. Taking that number to zero in the same
product filter as the parameters avoids any nonemptiness assumption
on the sphere. -/
private theorem uniform_quadratic {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (l : Filter α) (f : α → E → ℝ)
    (scale : ∀ i (c : ℝ) x, f i (c • x) = c ^ 2 * f i x)
    (lim : ∀ x : E, x ≠ 0 → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun p : α × E => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 c)) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ x,
      c * ‖x‖ ^ 2 ≤ f i x ∧ f i x ≤ C * ‖x‖ ^ 2 := by
  let S := Metric.sphere (0 : E) 1
  let near := 𝓝[>] (0 : ℝ)
  have good : ∀ᶠ p : (ℝ × α) × E in (near ×ˢ l) ×ˢ 𝓝ˢ S,
      p.1.1 < f p.1.2 p.2 ∧ p.1.1 * f p.1.2 p.2 < 1 := by
    apply (isCompact_sphere (0 : E) 1).mem_prod_nhdsSet_of_forall
    intro x hx
    obtain ⟨c, hc, ht⟩ := lim x (by rintro rfl; simp at hx)
    let g := (near ×ˢ l) ×ˢ 𝓝 x
    have eps : Tendsto (fun p : (ℝ × α) × E => p.1.1) g (𝓝 0) :=
      (tendsto_fst.comp tendsto_fst).mono_right nhdsWithin_le_nhds
    have val : Tendsto (fun p : (ℝ × α) × E => f p.1.2 p.2) g (𝓝 c) :=
      ht.comp ((tendsto_snd.comp tendsto_fst).prodMk tendsto_snd)
    exact (eps.eventually_lt val hc).and
      ((eps.mul val).eventually (gt_mem_nhds (by simp : 0 * c < (1 : ℝ))))
  have positive : ∀ᶠ e in near, 0 < e := self_mem_nhdsWithin
  obtain ⟨e, he, bounds⟩ := (positive.and good.curry.curry).exists
  refine ⟨e, he, 1 / e, by positivity, ?_⟩
  filter_upwards [bounds] with i hi
  intro x
  by_cases hx : x = 0
  · subst x
    have zero := scale i 0 0
    simp at zero
    simp [zero]
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ S := by
    simp only [S, Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hx
  obtain ⟨lo, high⟩ := hi.self_of_nhdsSet y hy
  have value : f i x = ‖x‖ ^ 2 * f i y := by
    rw [← scale, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
  have top : f i y < 1 / e := (lt_div_iff₀ he).mpr ((mul_comm _ _).trans_lt high)
  rw [value, mul_comm e, mul_comm (1 / e)]
  exact ⟨mul_le_mul_of_nonneg_left lo.le (sq_nonneg _),
    mul_le_mul_of_nonneg_left top.le (sq_nonneg _)⟩

namespace Physical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem centered_add (A B : Matrix ι ι ℂ) : centered (A + B) = centered A + centered B := by
  rw [centered, normalizedTrace, Matrix.trace_add, add_div, add_smul, centered, centered,
    normalizedTrace, normalizedTrace, add_sub_add_comm]

private theorem centered_combination (A : Fin m → Matrix ι ι ℂ) (v : Fin m → ℝ) :
    centered (∑ a, (v a : ℂ) • A a) = ∑ a, (v a : ℂ) • centered (A a) := by
  let C : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := centered
      map_add' := centered_add
      map_smul' := centered_smul }
  change C _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul C _ _

end Physical

namespace PhysicalChainFamily
open Physical

variable {b : Boundary} (H : PhysicalChainFamily b)

/-- Real covariance per site computed with the normalized physical trace.
Cyclicity of the trace makes this symmetric. -/
def covariancePerSite (A B : H.OperatorFamily) (L : H.sizes) : ℝ :=
  (normalizedTrace (centered (A L.val L.property) * centered (B L.val L.property))).re / L.val

theorem covariancePerSite_eq (A B : H.OperatorFamily) (L : H.sizes) :
    H.covariancePerSite A B L =
      (H.variancePerSite (fun N hN => A N hN + B N hN) L - H.variancePerSite A L -
        H.variancePerSite B L) / 2 := by
  let X := centered (A L.val L.property)
  let Y := centered (B L.val L.property)
  simp only [covariancePerSite, variancePerSite, centered_add, pow_two,
    add_mul, mul_add, normalizedTrace, Matrix.trace_add, add_div, Complex.add_re]
  rw [Matrix.trace_mul_comm Y X]
  ring

/-- The finite-length variance is the quadratic form of the covariance matrix. -/
theorem variancePerSite_combination (Q : Fin m → H.OperatorFamily) (v : Fin m → ℝ)
    (L : H.sizes) :
    H.variancePerSite (fun N hN => ∑ a, (v a : ℂ) • Q a N hN) L =
      ∑ a, ∑ j, v a * v j * H.covariancePerSite (Q a) (Q j) L := by
  unfold variancePerSite
  rw [centered_combination (fun a => Q a L.val L.property) v, pow_two]
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    covariancePerSite, normalizedTrace, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    Finset.sum_div, Complex.re_sum, ← Complex.ofReal_mul, Complex.re_ofReal_mul, mul_div_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [Matrix.trace_mul_comm]

/-- Coordinate sums suffice to recover the covariance limits, by polarization. -/
theorem exists_covariancePerSite_limit (Q : Fin m → H.OperatorFamily)
    (positive : ∀ v : Fin m → ℝ, v ≠ 0 →
      H.PositiveVariance (fun N hN => ∑ a, (v a : ℂ) • Q a N hN)) (i j : Fin m) :
    ∃ t : ℝ, Tendsto (H.covariancePerSite (Q i) (Q j)) H.lengthFilter (𝓝 t) := by
  let e (a b : Fin m) : ℝ := if b = a then 1 else 0
  have single (a : Fin m) : H.PositiveVariance (Q a) := by
    have nz : e a ≠ 0 := fun eq => by simpa [e] using congrFun eq a
    simpa [e] using positive _ nz
  have both : H.PositiveVariance (fun N hN => Q i N hN + Q j N hN) := by
    have nz : e i + e j ≠ 0 := by
      intro eq
      have h := congrFun eq i
      by_cases h' : i = j <;> norm_num [e, h'] at h
    simpa [e, add_smul, Finset.sum_add_distrib] using positive _ nz
  obtain ⟨a, _, ha⟩ := single i
  obtain ⟨b, _, hb⟩ := single j
  obtain ⟨c, _, hc⟩ := both
  refine ⟨(c - a - b) / 2, ?_⟩
  exact (((hc.sub ha).sub hb).div_const 2).congr fun L =>
    (H.covariancePerSite_eq (Q i) (Q j) L).symm

/-- A fixed positive variance limit in each nonzero real direction
gives one pair of bounds and one threshold for all directions. The
direction can vary with the length once the bounds are obtained.
This holds for either boundary and also for the empty collection. -/
theorem uniformVariance_of_positive (Q : Fin m → H.OperatorFamily)
    (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L)
    (positive : ∀ v : Fin m → ℝ, v ≠ 0 →
      H.PositiveVariance (fun N hN => ∑ a, (v a : ℂ) • Q a N hN)) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ B : ℕ, ∀ L hL, B ≤ L → ∀ v : Fin m → ℝ,
      c * (∑ a, v a ^ 2) ≤ H.variancePerSite (fun N hN => ∑ a, (v a : ℂ) • Q a N hN) ⟨L, hL⟩ ∧
      H.variancePerSite (fun N hN => ∑ a, (v a : ℂ) • Q a N hN) ⟨L, hL⟩ ≤ C * ∑ a, v a ^ 2 := by
  let : H.lengthFilter.NeBot := H.lengthFilter_neBot unbounded
  choose M entry using H.exists_covariancePerSite_limit Q positive
  let E := EuclideanSpace ℝ (Fin m)
  let f (L : H.sizes) (x : E) :=
    H.variancePerSite (fun N hN => ∑ a, (x a : ℂ) • Q a N hN) L
  have scale (L : H.sizes) (c : ℝ) (x : E) : f L (c • x) = c ^ 2 * f L x := by
    unfold f
    rw [← H.variancePerSite_real_smul]
    have action (a) : (c • x).ofLp a = c * x a := rfl
    simp only [action, Complex.ofReal_mul, mul_smul, Finset.smul_sum]
  have lim (x : E) (hx : x ≠ 0) :
      ∃ t : ℝ, 0 < t ∧
        Tendsto (fun p : H.sizes × E => f p.1 p.2) (H.lengthFilter ×ˢ 𝓝 x) (𝓝 t) := by
    have coord (a : Fin m) : Tendsto (fun p : H.sizes × E => p.2 a)
        (H.lengthFilter ×ˢ 𝓝 x) (𝓝 (x a)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) a).tendsto x).comp tendsto_snd
    let t := ∑ i, ∑ j, x i * x j * M i j
    have joint : Tendsto (fun p : H.sizes × E => f p.1 p.2)
        (H.lengthFilter ×ˢ 𝓝 x) (𝓝 t) := by
      simp only [f, H.variancePerSite_combination]
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((coord i).mul (coord j)).mul ((entry i j).comp tendsto_fst)
    have pair : Tendsto (fun L : H.sizes => (L, x)) H.lengthFilter (H.lengthFilter ×ˢ 𝓝 x) :=
      Tendsto.prodMk tendsto_id tendsto_const_nhds
    have along := joint.comp pair
    have nz : (fun a => x a) ≠ 0 := by
      intro h
      apply hx
      ext a
      exact congrFun h a
    obtain ⟨c, hc, hlim⟩ := positive _ nz
    have value : t = c := tendsto_nhds_unique along hlim
    exact ⟨t, value.symm ▸ hc, joint⟩
  obtain ⟨c, hc, C, hC, large⟩ := uniform_quadratic H.lengthFilter f scale lim
  obtain ⟨B, bound⟩ := (H.eventually_length_iff _).mp large
  refine ⟨c, hc, C, hC, B, ?_⟩
  intro L hL h v
  have norm : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ ^ 2 = ∑ a, v a ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
  rw [← norm]
  exact bound L hL h (WithLp.toLp 2 v)

variable {F : PhysicalChainFamily .periodic} {Q : Fin m → F.OperatorFamily}

/-- The common threshold precedes the choice of coefficients. -/
theorem Independent.uniformVariance (h : F.Independent Q)
    (unbounded : ∀ M : ℕ, ∃ L ∈ F.sizes, M ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ B : ℕ, ∀ L hL, B ≤ L → ∀ v : Fin m → ℝ,
      c * (∑ a, v a ^ 2) ≤ F.variancePerSite (F.realCombination Q v) ⟨L, hL⟩ ∧
      F.variancePerSite (F.realCombination Q v) ⟨L, hL⟩ ≤ C * ∑ a, v a ^ 2 :=
  F.uniformVariance_of_positive Q unbounded h

/-- For Hermitian families the same bounds hold for the centered physical
Hilbert–Schmidt norm squared per site. -/
theorem Independent.uniformHsSquared (h : F.Independent Q)
    (unbounded : ∀ M : ℕ, ∃ L ∈ F.sizes, M ≤ L)
    (herm : ∀ a L hL, (Q a L hL).IsHermitian) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ B : ℕ, ∀ L hL, B ≤ L → ∀ v : Fin m → ℝ,
      c * (∑ a, v a ^ 2) ≤ hsSquared (centered (F.realCombination Q v L hL)) / L ∧
      hsSquared (centered (F.realCombination Q v L hL)) / L ≤ C * ∑ a, v a ^ 2 := by
  obtain ⟨c, hc, C, hC, B, bound⟩ := h.uniformVariance unbounded
  refine ⟨c, hc, C, hC, B, ?_⟩
  intro L hL large v
  have l := bound L hL large v
  rw [F.variancePerSite_eq_hsSquared _ _ (realCombination_hermitian herm v L hL)] at l
  exact l

/-- Eventual independence modulo scalars is simultaneous in all real
directions, with no locality assumptions or nonempty-basis premise. -/
theorem eventually_ne_scalar_of_positive (Q : Fin m → H.OperatorFamily)
    (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L)
    (positive : ∀ v : Fin m → ℝ, v ≠ 0 →
      H.PositiveVariance (fun N hN => ∑ a, (v a : ℂ) • Q a N hN)) :
    ∀ᶠ N in H.lengthFilter, ∀ v : Fin m → ℝ, v ≠ 0 → ∀ z : ℂ,
      ∑ a, (v a : ℂ) • Q a N.val N.property ≠ z • 1 := by
  obtain ⟨c, hc, _, _, B, bounds⟩ := H.uniformVariance_of_positive Q unbounded positive
  refine (H.eventually_length_iff _).mpr ⟨B, ?_⟩
  intro L hL large v hv z eq
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
  have pos : 0 < ∑ a, v a ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ a, sq_pos_of_ne_zero ha⟩
  have zero : centered (z • (1 : H.Phys L hL)) = 0 := by
    ext i j
    let : Nonempty (H.Basis L hL) := ⟨i⟩
    exact Matrix.ext_iff.mpr (centered_scalar z) i j
  have lower := (bounds L hL large v).1
  apply (mul_pos hc pos).not_ge
  simpa only [variancePerSite, eq, zero, pow_two, zero_mul, normalizedTrace, Matrix.trace_zero,
    zero_div, Complex.zero_re] using lower

theorem Independent.eventually_ne_scalar (h : F.Independent Q)
    (unbounded : ∀ M : ℕ, ∃ L ∈ F.sizes, M ≤ L) :
    ∀ᶠ L in F.lengthFilter, ∀ v : Fin m → ℝ, v ≠ 0 → ∀ z : ℂ,
      F.realCombination Q v L.val L.property ≠ z • 1 :=
  F.eventually_ne_scalar_of_positive Q unbounded h

end PhysicalChainFamily

end
end Lean4QIntegrability
