import Lean4QIntegrability.Criteria.ParametrizedReshetikhinCondition.Examples
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open Lean4QIntegrability Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace ReviewChecks

private theorem positiveSquare (x : ℝ) : (∃ y : ℝ, y ≠ 0 ∧ x = y * y) ↔ 0 < x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mul_self_pos.mpr hy
  · intro hx
    exact ⟨Real.sqrt x, (Real.sqrt_pos.mpr hx).ne', (Real.mul_self_sqrt hx.le).symm⟩

private theorem insideInterval (e t : ℝ) :
    ((∃ y : ℝ, y ≠ 0 ∧ e + t = y * y) ∧ (∃ y : ℝ, y ≠ 0 ∧ e - t = y * y)) ↔
      t ∈ Ioo (-e) e := by
  rw [positiveSquare, positiveSquare, mem_Ioo]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- The extra complex coordinate in the independent reference encodes the closed unit disk. -/
private theorem disk (z : ℂ) : (∃ w : ℂ, z * star z + w * star w = 1) ↔ ‖z‖ ≤ 1 := by
  simp only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_add,
    Complex.ofReal_eq_one]
  constructor
  · rintro ⟨w, hw⟩
    nlinarith [sq_nonneg ‖w‖, norm_nonneg z]
  · intro hz
    refine ⟨(Real.sqrt (1 - ‖z‖ ^ 2) : ℝ), ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by nlinarith [norm_nonneg z])]
    ring

private theorem scaledDisk (a b : ℂ) :
    (∃ z w : ℂ, z * star z + w * star w = 1 ∧ a = b * z) ↔ ‖a‖ ≤ ‖b‖ := by
  constructor
  · rintro ⟨z, w, hw, rfl⟩
    simpa [norm_mul] using mul_le_mul_of_nonneg_left ((disk z).mp ⟨w, hw⟩) (norm_nonneg b)
  · intro bound
    by_cases zero : b = 0
    · subst b
      have ha : a = 0 := norm_le_zero_iff.mp (by simpa using bound)
      exact ⟨0, 1, by simp, by simp [ha]⟩
    · have h : ‖a / b‖ ≤ 1 := by simpa [norm_div, div_le_one (norm_pos_iff.mpr zero)] using bound
      obtain ⟨w, hw⟩ := (disk (a / b)).mpr h
      exact ⟨a / b, w, hw, by field_simp⟩

private theorem entryBound {d : ℕ} (a : Op (Fin d) (Fin 2)) (s : ℝ) (n : ℕ) :
    (∀ i j, ∃ z w : ℂ, z * star z + w * star w = 1 ∧ (n : ℂ) * a i j = (s : ℂ) * z) ↔
      (n : ℝ) * ‖a‖ ≤ ‖s‖ := by
  have scale : ‖(n : ℂ) • a‖ = (n : ℝ) * ‖a‖ := by rw [norm_smul, Complex.norm_natCast]
  rw [← scale, Matrix.norm_le_iff (norm_nonneg s)]
  simp only [scaledDisk, Complex.norm_real, Matrix.smul_apply, smul_eq_mul]

/-- At each positive reciprocal tolerance, one radius controls all matrix entries. -/
private theorem entryDerivative {d : ℕ} {u : Set ℝ} (hu : IsOpen u) {t : ℝ} (ht : t ∈ u)
    (f : ℝ → Op (Fin d) (Fin 2)) (v : Op (Fin d) (Fin 2)) :
    (∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, s ∈ Ioo (-δ) δ → t + s ∈ u →
        ∀ i j, ∃ z w : ℂ, z * star z + w * star w = 1 ∧
          ((n + 1 : ℕ) : ℂ) * (f (t + s) i j - f t i j - (s : ℂ) * v i j) = (s : ℂ) * z) ↔
      HasDerivAt f v t := by
  let R (s : ℝ) := f (t + s) - f t - s • v
  have cells (n : ℕ) (s : ℝ) := entryBound (R s) s (n+1)
  simp only [R, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul] at cells
  simp_rw [cells]
  refine Iff.trans ?_ (hasDerivAt_iff_isLittleO_nhds_zero (f := f) (f' := v) (x := t)).symm
  rw [Asymptotics.isLittleO_iff_nat_mul_le]
  have close : ∀ᶠ s : ℝ in 𝓝 0, t + s ∈ u := by
    have hc : ContinuousAt (fun s : ℝ => t + s) 0 := continuousAt_const.add continuousAt_id
    exact hc (hu.mem_nhds (by simpa using ht))
  constructor
  · intro bounds n
    obtain ⟨δ, pos, onBall⟩ := bounds n
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) pos, close] with s near hin
    have abs_s : |s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using near
    have hs := onBall s (abs_lt.mp abs_s) hin
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n.le_succ) (norm_nonneg _)) hs
  · intro bounds n
    obtain ⟨δ, pos, onBall⟩ := Metric.eventually_nhds_iff.mp (bounds (n+1))
    exact ⟨δ, pos, fun s near _ => onBall (by simpa [Real.dist_eq] using abs_lt.mpr near)⟩

section SmoothCurves
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set ℝ}

private theorem smooth_of_jet (hU : IsOpen U) (jet : ℕ → ℝ → F)
    (hj : ∀ k t, t ∈ U → HasDerivAt (jet k) (jet (k + 1) t) t) :
    ContDiffOn ℝ ∞ (jet 0) U := by
  apply contDiffOn_infty.mpr
  have smooth : ∀ n : ℕ, ∀ k, ContDiffOn ℝ n (jet k) U := by
    intro n
    induction n with
    | zero =>
      intro k
      exact contDiffOn_zero.mpr fun t ht => (hj k t ht).continuousAt.continuousWithinAt
    | succ n ih =>
      intro k
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hU]
      refine ⟨fun t ht => (hj k t ht).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · simp
      · exact (ih (k + 1)).congr fun t ht => (hj k t ht).deriv
  exact fun n => smooth n 0

private theorem jet_of_smooth {h : ℝ → F} (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) :
    ∃ jet : ℕ → ℝ → F, jet 0 = h ∧ jet 1 = deriv h ∧
      ∀ k t, t ∈ U → HasDerivAt (jet k) (jet (k + 1) t) t := by
  refine ⟨fun k => iteratedDeriv k h, by simp, by simp, ?_⟩
  have hs : ∀ k, ContDiffOn ℝ ∞ (iteratedDeriv k h) U := by
    intro k
    induction k with
    | zero => simpa using hh
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ((contDiffOn_infty_iff_deriv_of_isOpen hU).mp ih).2
  intro k t ht
  change HasDerivAt (iteratedDeriv k h) (iteratedDeriv (k + 1) h t) t
  rw [iteratedDeriv_succ]
  exact ((hs k).differentiableOn (by simp) t ht).differentiableAt (hU.mem_nhds ht) |>.hasDerivAt
end SmoothCurves

def refApplicable : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic => 2 ≤ H.dim ∧ (∀ M : ℕ, ∃ N : ℕ, N ∈ H.sizes ∧ M ≤ N) ∧ (∃ a : Op (Fin H.dim) (Fin 2), Matrix.IsHermitian a ∧ ∀ (N : ℕ) (hN : N ∈ H.sizes) (h2 : 2 ≤ N), Chain.translationSum .periodic h2 a = H.hamiltonian N hN)

def refProperty : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic =>
  let D := Op (Fin H.dim) (Fin 2)
  let T := Op (Fin H.dim) (Fin 3)
  let pos := fun x : ℝ => ∃ y : ℝ, y ≠ 0 ∧ x = y * y
  let inside := fun (e t : ℝ) => pos (e + t) ∧ pos (e - t)
  let left := fun a : D => (Op.embed (Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3)) a : T)
  let right := fun a : D => (Op.embed (Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)) a : T)
  let bracket := fun (a b : T) => a * b - b * a
  ∃ e : ℝ, pos e ∧ ∃ h : ℝ → D,
    (∀ t : ℝ, inside e t → Matrix.IsHermitian (h t)) ∧
    ∃ jet : ℕ → ℝ → D,
      (∀ t : ℝ, inside e t → jet 0 t = h t) ∧
      (∀ (k : ℕ) (t : ℝ), inside e t → ∀ n : ℕ, ∃ δ : ℝ, pos δ ∧
        ∀ s : ℝ, inside δ s → inside e (t + s) →
        ∀ (i j : Fin 2 → Fin H.dim), ∃ z w : ℂ,
          z * star z + w * star w = 1 ∧
          ((n + 1 : ℕ) : ℂ) * (jet k (t + s) i j - jet k t i j - (s : ℂ) * jet (k + 1) t i j) = (s : ℂ) * z) ∧
      (∀ (N : ℕ) (hN : N ∈ H.sizes) (h2 : 2 ≤ N), Chain.translationSum .periodic h2 (h 0) = H.hamiltonian N hN) ∧
      (∀ t : ℝ, inside e t → ∃ K : D,
        let a := left (h t)
        let b := right (h t)
        let u := left (jet 1 t)
        let v := right (jet 1 t)
        bracket (a + b) (bracket a b) + Complex.I • (bracket a u + bracket a v + bracket b u) = right K - left K)

theorem applicableIff (H : ChainFamily .periodic) :
    ParametrizedReshetikhinCondition.criterion.applicable H ↔ refApplicable H := Iff.rfl

theorem propertyIff (H : ChainFamily .periodic) :
    ParametrizedReshetikhinCondition.criterion.property H ↔ refProperty H := by
  change ParametrizedReshetikhinCondition.Satisfies H ↔ _
  simp only [refProperty, insideInterval]
  simp only [positiveSquare]
  constructor
  · rintro ⟨e, he, h, smooth, herm, gen, loc⟩
    obtain ⟨jet, j0, j1, hj⟩ := jet_of_smooth isOpen_Ioo smooth
    refine ⟨e, he, h, herm, jet, fun t _ => congrFun j0 t, ?_, gen.2, ?_⟩
    · exact fun k t ht => (entryDerivative isOpen_Ioo ht _ _).mpr (hj k t ht)
    · intro t ht
      obtain ⟨K, hK⟩ := loc t ht
      refine ⟨K, ?_⟩
      change ParametrizedReshetikhinCondition.LocalIdentity (h t) (jet 1 t) K
      rw [j1]
      exact hK
  · rintro ⟨e, he, h, herm, jet, j0, diff, gen, loc⟩
    have hj : ∀ k t, t ∈ Ioo (-e) e → HasDerivAt (jet k) (jet (k+1) t) t :=
      fun k t ht => (entryDerivative isOpen_Ioo ht _ _).mp (diff k t ht)
    have smooth := (smooth_of_jet isOpen_Ioo jet hj).congr (fun t ht => (j0 t ht).symm)
    refine ⟨e, he, h, smooth, herm, ⟨herm 0 ⟨neg_lt_zero.mpr he, he⟩, gen⟩, ?_⟩
    intro t ht
    obtain ⟨K, hK⟩ := loc t ht
    have eqNear : jet 0 =ᶠ[𝓝 t] h := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using j0 s hs
    have first : deriv h t = jet 1 t := eqNear.deriv_eq.symm.trans (hj 0 t ht).deriv
    exact ⟨K, by simpa only [first, ParametrizedReshetikhinCondition.LocalIdentity,
      ReshetikhinCondition.leftBond, ReshetikhinCondition.rightBond, Ring.lie_def] using hK⟩

theorem standardCase {H : ChainFamily .periodic} {a K : Op (Fin H.dim) (Fin 2)}
    (gen : ReshetikhinCondition.IsBondDensity H a) (eqn : ReshetikhinCondition.LocalIdentity a K) :
    ParametrizedReshetikhinCondition.criterion.property H :=
  ParametrizedReshetikhinCondition.of_standardIdentity gen eqn

theorem commutingCase {H : ChainFamily .periodic} {a : Op (Fin H.dim) (Fin 2)}
    (gen : ReshetikhinCondition.IsBondDensity H a)
    (comm : Commute (ReshetikhinCondition.leftBond a) (ReshetikhinCondition.rightBond a)) :
    ParametrizedReshetikhinCondition.criterion.property H :=
  ParametrizedReshetikhinCondition.of_commuting gen comm

end ReviewChecks
