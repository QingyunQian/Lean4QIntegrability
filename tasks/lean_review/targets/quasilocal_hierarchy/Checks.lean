import Lean4QIntegrability.Criteria.QuasilocalHierarchy.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Ring

open Lean4QIntegrability
open scoped Matrix.Norms.Frobenius
namespace ReviewChecks

variable {ι : Type} [Fintype ι]

theorem hs_as_frobenius (A : Matrix ι ι ℂ) :
    Physical.hsSquared A = ‖A‖ ^ 2 / Fintype.card ι := by
  rw [Physical.hsSquared_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two, Complex.sq_norm]
  have pos : 0 ≤ ∑ i, ∑ j, Complex.normSq (A i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [Real.sq_sqrt pos, Finset.sum_comm]

theorem best_approximation (W : Submodule ℂ (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    ∃ D ∈ W, ∀ E ∈ W, Physical.hsSquared (A - D) ≤ Physical.hsSquared (A - E) := by
  obtain ⟨D, hD, hd⟩ := W.isClosed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0, W.zero_mem⟩ A
  refine ⟨D, hD, fun E hE => ?_⟩
  have h : dist A D ≤ dist A E := hd.symm.le.trans (Metric.infDist_le_dist_of_mem hE)
  rw [dist_eq_norm, dist_eq_norm] at h
  rw [hs_as_frobenius, hs_as_frobenius]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (Nat.cast_nonneg _)

theorem square_bound {u v C μ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hC : 0 < C) (k : ℕ) :
    Real.sqrt u ≤ C * Real.exp (-μ * k) * Real.sqrt v ↔
    u ≤ C ^ 2 * Real.exp (-2 * μ) ^ k * v := by
  have hm : 0 ≤ C * Real.exp (-μ * k) * Real.sqrt v :=
    mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) hm, Real.sq_sqrt hu, mul_pow,
    Real.sq_sqrt hv, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  rw [show (↑(2 : ℕ) : ℝ) * (-μ * (k : ℝ)) = (k : ℝ) * (-2 * μ) by push_cast; ring]


/-- The best approximation error with the physical trace normalization. -/
noncomputable def distanceHS (W : Submodule ℂ (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) : ℝ :=
  sInf {d : ℝ | ∃ D ∈ W, d = Real.sqrt (Physical.hsSquared (A - D))}

theorem distance_le_iff (W : Submodule ℂ (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) (x : ℝ) :
    distanceHS W A ≤ x ↔ ∃ D ∈ W, Real.sqrt (Physical.hsSquared (A - D)) ≤ x := by
  obtain ⟨D, hD, best⟩ := best_approximation W A
  let errors := {d : ℝ | ∃ E ∈ W, d = Real.sqrt (Physical.hsSquared (A - E))}
  have mem : Real.sqrt (Physical.hsSquared (A - D)) ∈ errors := ⟨D, hD, rfl⟩
  have hd : distanceHS W A = Real.sqrt (Physical.hsSquared (A - D)) := by
    change sInf errors = _
    apply le_antisymm
    · refine csInf_le ?_ mem
      refine ⟨0, ?_⟩
      rintro _ ⟨_, _, rfl⟩
      exact Real.sqrt_nonneg _
    · refine le_csInf ⟨_, mem⟩ ?_
      rintro _ ⟨E, hE, rfl⟩
      exact Real.sqrt_le_sqrt (best _ hE)
  rw [hd]
  constructor
  · exact fun h => ⟨D, hD, h⟩
  · rintro ⟨E, hE, h⟩
    exact (Real.sqrt_le_sqrt (best E hE)).trans h

theorem tail_iff (W : Submodule ℂ (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ)
    [DecidableEq ι] {C : ℝ} (hC : 0 < C) (μ : ℝ) (k : ℕ) :
    distanceHS W A ≤ C * Real.exp (-μ * k) * Real.sqrt (Physical.hsSquared (Physical.centered A)) ↔
      ∃ D ∈ W, Physical.hsSquared (A - D) ≤
        C ^ 2 * Real.exp (-2 * μ) ^ k * Physical.hsSquared (Physical.centered A) := by
  rw [distance_le_iff]
  exact exists_congr fun _ => and_congr_right fun _ =>
    square_bound (Physical.hsSquared_nonneg _) (Physical.hsSquared_nonneg _) hC k

theorem decay_parameters {K ρ : ℝ} (hK : 0 < K) (hp : 0 < ρ) (hlt : ρ < 1) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ C ^ 2 = K ∧ Real.exp (-2 * μ) = ρ := by
  refine ⟨Real.sqrt K, -Real.log ρ / 2, Real.sqrt_pos.2 hK,
    div_pos (neg_pos.2 (Real.log_neg hp hlt)) (by norm_num), Real.sq_sqrt hK.le, ?_⟩
  rw [show -2 * (-Real.log ρ / 2) = Real.log ρ by ring, Real.exp_log hp]

/-- The subtype infimum and the infimum of the set of distances have the same range. -/
theorem iInf_eq_distance (W : Submodule ℂ (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    (⨅ D : W, Real.sqrt (Physical.hsSquared (A - D.val))) = distanceHS W A := by
  unfold iInf distanceHS
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨⟨D, hD⟩, rfl⟩
    exact ⟨D, hD, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨⟨D, hD⟩, rfl⟩

open Lean4QIntegrability.QuasilocalHierarchy

/-- Both boundary references use the same untransformed distance predicate. -/
def distanceProperty {b : Boundary} (H : PhysicalChainFamily b) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, 0 < C ∧ ∃ μ : ℝ, 0 < μ ∧
  ∃ B : ℕ, ∀ L (hL : L ∈ H.sizes), B ≤ L →
    ∃ V : Submodule ℝ (H.Phys L hL),
      (∀ A ∈ V, A.IsHermitian) ∧
      1 ∈ V ∧ H.hamiltonian L hL ∈ V ∧
      n + Module.finrank ℝ (Submodule.span ℝ {1, H.hamiltonian L hL}) ≤ Module.finrank ℝ V ∧
      (∀ A ∈ V, ∀ F ∈ V, Commute A F) ∧
      ∀ A ∈ V, ∀ k : ℕ, distanceHS (H.localSpace L hL k) A ≤
        C * Real.exp (-μ * k) * Real.sqrt (Physical.hsSquared (Physical.centered A))

theorem satisfies_iff_distance {b : Boundary} (H : PhysicalChainFamily b) :
    Satisfies H ↔ distanceProperty H := by
  constructor
  · intro h n hn
    obtain ⟨K, ρ, hK, hp, hlt, B, spaces⟩ := h n hn
    obtain ⟨C, μ, hC, hμ, rfl, rfl⟩ := decay_parameters hK hp hlt
    refine ⟨C, hC, μ, hμ, B, ?_⟩
    intro L hL large
    obtain ⟨V, herm, one, energy, dim, comm, approx⟩ := spaces L hL large
    exact ⟨V, herm, one, energy, dim, comm, fun A hA k =>
      (tail_iff _ A hC μ k).2 (approx A hA k)⟩
  · intro h n hn
    obtain ⟨C, hC, μ, hμ, B, spaces⟩ := h n hn
    refine ⟨C ^ 2, Real.exp (-2 * μ), pow_pos hC _, Real.exp_pos _,
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) hμ), B, ?_⟩
    intro L hL large
    obtain ⟨V, herm, one, energy, dim, comm, approx⟩ := spaces L hL large
    exact ⟨V, herm, one, energy, dim, comm, fun A hA k =>
      (tail_iff _ A hC μ k).1 (approx A hA k)⟩

-- Preserve the exact terms of the signed periodic reference.
def scopePeriodic : PhysicalChainFamily .periodic → Prop :=
  fun H : PhysicalChainFamily .periodic =>
  (∀ M : ℕ, ∃ L : ℕ, L ∈ H.sizes ∧ M ≤ L) ∧
  (∀ (L : ℕ) (hL : L ∈ H.sizes), Matrix.IsHermitian (H.hamiltonian L hL)) ∧
  2 ≤ H.dim ∧
  (∀ (L : ℕ) (hL : L ∈ H.sizes), Nonempty (H.Basis L hL))

def conditionPeriodic : PhysicalChainFamily .periodic → Prop :=
  fun H : PhysicalChainFamily .periodic =>
  ∀ n : ℕ, 1 ≤ n →
  ∃ C : ℝ, 0 < C ∧
  ∃ μ : ℝ, 0 < μ ∧
  ∃ B : ℕ, ∀ (L : ℕ) (hL : L ∈ H.sizes), B ≤ L →
  ∃ V : Submodule ℝ (H.Phys L hL),
    (∀ A : H.Phys L hL, A ∈ V → Matrix.IsHermitian A) ∧
    (1 : H.Phys L hL) ∈ V ∧
    H.hamiltonian L hL ∈ V ∧
    n + Module.finrank ℝ (Submodule.span ℝ ({(1 : H.Phys L hL), H.hamiltonian L hL} : Set (H.Phys L hL))) ≤ Module.finrank ℝ V ∧
    (∀ A : H.Phys L hL, A ∈ V → ∀ F : H.Phys L hL, F ∈ V → Commute A F) ∧
    (∀ A : H.Phys L hL, A ∈ V → ∀ k : ℕ,
      sInf {r : ℝ | ∃ D : H.Phys L hL, D ∈ H.localSpace L hL k ∧ r = Real.sqrt (Physical.hsSquared (A - D))} ≤
        C * Real.exp (-μ * (k : ℝ)) * Real.sqrt (Physical.hsSquared (Physical.centered A)))

theorem applicablePeriodicIff (H : PhysicalChainFamily .periodic) :
    periodic.applicable H ↔ scopePeriodic H := Iff.rfl

theorem propertyPeriodicIff (H : PhysicalChainFamily .periodic) :
    periodic.property H ↔ conditionPeriodic H := satisfies_iff_distance H

-- Preserve the exact terms of the signed openFree reference.
def scopeOpen : PhysicalChainFamily .openFree → Prop :=
  fun H : PhysicalChainFamily .openFree => (∀ (M : ℕ), ∃ (L : ℕ), L ∈ H.sizes ∧ M ≤ L) ∧ (∀ (L : ℕ) (hL : L ∈ H.sizes), Matrix.IsHermitian (H.hamiltonian L hL)) ∧ 2 ≤ H.dim ∧ (∀ (L : ℕ) (hL : L ∈ H.sizes), Nonempty (H.Basis L hL))

def conditionOpen : PhysicalChainFamily .openFree → Prop :=
  fun H : PhysicalChainFamily .openFree => ∀ (n : ℕ), 1 ≤ n → ∃ (C : ℝ), 0 < C ∧ ∃ (μ : ℝ), 0 < μ ∧ ∃ (B : ℕ), ∀ (L : ℕ) (hL : L ∈ H.sizes), B ≤ L → ∃ (V : Submodule ℝ (H.Phys L hL)), (∀ (A : H.Phys L hL), A ∈ V → Matrix.IsHermitian A) ∧ (1 : H.Phys L hL) ∈ V ∧ H.hamiltonian L hL ∈ V ∧ n + Module.finrank ℝ (Submodule.span ℝ ({1, H.hamiltonian L hL} : Set (H.Phys L hL))) ≤ Module.finrank ℝ V ∧ (∀ (A : H.Phys L hL), A ∈ V → ∀ (F : H.Phys L hL), F ∈ V → Commute A F) ∧ (∀ (A : H.Phys L hL), A ∈ V → ∀ (k : ℕ), (⨅ (D : ↥(H.localSpace L hL k)), Real.sqrt (Physical.hsSquared (A - (D : H.Phys L hL)))) ≤ C * Real.exp (-μ * (k : ℝ)) * Real.sqrt (Physical.hsSquared (Physical.centered A)))

theorem applicableOpenIff (H : PhysicalChainFamily .openFree) :
    openFree.applicable H ↔ scopeOpen H := Iff.rfl

theorem propertyOpenIff (H : PhysicalChainFamily .openFree) :
    openFree.property H ↔ conditionOpen H := by
  unfold conditionOpen
  simp_rw [iInf_eq_distance]
  exact satisfies_iff_distance H

end ReviewChecks
