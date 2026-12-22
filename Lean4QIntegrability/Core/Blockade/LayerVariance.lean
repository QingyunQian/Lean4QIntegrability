module

public import Lean4QIntegrability.Core.Blockade.TiledVariance

/-! # Positive variance density for the transported even and odd blockade layers -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open MatrixPath Physical Filter Topology

namespace Blockade

variable {t : ℝ}

private theorem layer_facts (L : ℕ) :
    (evenFlips L).IsHermitian ∧ (oddFlips L).IsHermitian ∧
    evenFlips L * regionSign .periodic Finset.univ =
      regionSign .periodic Finset.univ * (-evenFlips L) ∧
    oddFlips L * regionSign .periodic Finset.univ =
      regionSign .periodic Finset.univ * (-oddFlips L) := by
  have reverse (s : Finset (Fin L)) :
      (∑ i ∈ s, flip .periodic i) * regionSign .periodic Finset.univ =
        regionSign .periodic Finset.univ * (-(∑ i ∈ s, flip .periodic i)) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => flip_regionSign_of_mem _ (Finset.mem_univ i)
  have a : evenFlips L = ∑ i : Fin L with Even i.val, flip .periodic i := by
    rw [evenFlips, Finset.sum_filter]
  have b : oddFlips L = ∑ i : Fin L with ¬ Even i.val, flip .periodic i := by
    simp only [oddFlips, Finset.sum_filter, ite_not]
  rw [a, b]
  exact ⟨Tiling.sum_hermitian _, Tiling.sum_hermitian _, reverse _, reverse _⟩

theorem trace_transported_flips (L : ℕ) (ht : 0 ≤ t) :
    Matrix.trace (transportedLog (evenFlips L) (oddFlips L) t ht) = 0 := by
  obtain ⟨ha, hb, ra, rb⟩ := layer_facts L
  rw [trace_transportedLog,
    trace_log_splitPositive_eq_zero ha hb (regionSign_unitary _ _) ra rb, smul_zero]

theorem hsSquared_transported_flips_bounds (L : ℕ) (ht : 0 < t) :
    hsSquared (pxp .periodic L) ≤
      hsSquared (transportedLog (evenFlips L) (oddFlips L) t ht.le) ∧
    hsSquared (transportedLog (evenFlips L) (oddFlips L) t ht.le) ≤
      2 * hsSquared (pxp .periodic L) := by
  obtain ⟨ha, hb, _⟩ := layer_facts L
  simpa only [evenFlips_add_oddFlips, hsSquared_evenFlips_add_oddFlips] using
    transportedLog_bounds ha hb ht

/-- A finite positive limit exists at every fixed positive step,
along any unbounded sequence of even lengths. -/
theorem exists_transported_flips_limit {ι : Type*} {l : Filter ι} [l.NeBot] {len : ι → ℕ}
    (grow : Tendsto len l atTop) (even : ∀ᶠ i in l, Even (len i)) (ht : 0 < t) :
    ∃ v : ℝ, 2 / (2 + Real.goldenRatio) ≤ v ∧ v ≤ 2 * (2 / (2 + Real.goldenRatio)) ∧
      Tendsto (fun i => hsSquared (transportedLog (evenFlips (len i)) (oddFlips (len i))
        t ht.le) / len i) l (𝓝 v) := by
  obtain ⟨x, h⟩ := Tiling.exists_norm_limit ht
  have norm : Tendsto (fun i => Tiling.fullNorm t ht.le (len i)) l (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε pos => ?_
    filter_upwards [grow.eventually (h ε pos), even] with i near yes
    rw [Real.dist_eq]
    exact near yes
  have limit : Tendsto (fun i => hsSquared (transportedLog (evenFlips (len i))
      (oddFlips (len i)) t ht.le) / len i) l (𝓝 (x ^ 2)) := by
    refine (norm.pow 2).congr (fun i => ?_)
    exact Real.sq_sqrt (div_nonneg (hsSquared_nonneg _) (Nat.cast_nonneg _))
  have px := tendsto_hsSquared_pxp_div.comp grow
  refine ⟨x ^ 2, le_of_tendsto_of_tendsto' px limit (fun i => ?_),
    le_of_tendsto_of_tendsto' limit (px.const_mul 2) (fun i => ?_), limit⟩
  · exact div_le_div_of_nonneg_right (hsSquared_transported_flips_bounds _ ht).1 (Nat.cast_nonneg _)
  · simp only [Function.comp_apply, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hsSquared_transported_flips_bounds _ ht).2 (Nat.cast_nonneg _)

end Blockade

/-- Every unbounded family of even periodic blockade rings has
positive variance density for the two transported flip layers.
The step is fixed across all lengths. -/
theorem BlockadeFamily.positiveVariance_transported_flips (H : BlockadeFamily .periodic)
    (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L) (even : ∀ L ∈ H.sizes, Even L)
    (t : ℝ) (ht : 0 < t) :
    H.toPhysical.PositiveVariance (fun L _ =>
      transportedLog (Blockade.evenFlips L) (Blockade.oddFlips L) t ht.le) := by
  let : H.toPhysical.lengthFilter.NeBot := H.toPhysical.lengthFilter_neBot unbounded
  have grow : Tendsto (fun L : H.toPhysical.sizes => L.val) H.toPhysical.lengthFilter atTop :=
    tendsto_comap
  obtain ⟨v, lo, _, limit⟩ := Blockade.exists_transported_flips_limit grow
    (Eventually.of_forall fun L => even L.val L.property) ht
  have pos := Real.goldenRatio_pos
  refine ⟨v, lt_of_lt_of_le (by positivity) lo, limit.congr' (Eventually.of_forall ?_)⟩
  intro L
  rw [H.toPhysical.variancePerSite_eq_hsSquared _ _ (transportedLog_hermitian _ _ _ _)]
  let A := transportedLog (Blockade.evenFlips L.val) (Blockade.oddFlips L.val) t ht.le
  have centered : Physical.centered A = A := by
    simp [A, Physical.centered, Physical.normalizedTrace, Blockade.trace_transported_flips]
  exact congrArg (fun Z : Blockade.Phys .periodic L.val => hsSquared Z / L.val) centered.symm

end
end Lean4QIntegrability
