module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Algebra.Basic

/-! Adapted for this model from Yupeng Wang's archived matrix development at
795e9a42bcca5735cbd668b388fd53034b89e7e6, Lean4QIntegrability/Core/Matrix/Evolution.lean. -/

@[expose] public section

namespace Lean4QIntegrability.AlternatingPXP.MatrixPath

open Set Filter Metric
open scoped NNReal Topology

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
  {A U V : ℝ → E} {a b c : ℝ} {X : E}

/-- An evolution by left multiplication, including the one-sided derivatives at
the ends. Values outside the interval play no role. -/
def Solves (A : ℝ → E) (a b : ℝ) (X : E) (V : ℝ → E) : Prop :=
  V a = X ∧ ∀ t ∈ Icc a b, HasDerivWithinAt V (A t * V t) (Icc a b) t

theorem Solves.continuousOn (h : Solves A a b X V) : ContinuousOn V (Icc a b) :=
  fun t ht => (h.2 t ht).continuousWithinAt

omit [NormedAlgebra ℝ E] in
private theorem mul_lipschitz {x : E} {K : ℝ≥0} (h : ‖x‖ ≤ K) :
    LipschitzWith K (fun y => x * y) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem Solves.eqOn (h : Solves A a b X U) (h' : Solves A a b X V)
    (ha : ContinuousOn A (Icc a b)) : EqOn U V (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  refine ODE_solution_unique_of_mem_Icc_right (K := M.toNNReal) (s := fun _ => univ)
    (v := fun t x => A t * x) ?_ h.continuousOn ?_ (fun _ _ => mem_univ _) h'.continuousOn
      ?_ (fun _ _ => mem_univ _) (h.1.trans h'.1.symm)
  · intro t ht
    exact (mul_lipschitz ((hM t (Ico_subset_Icc_self ht)).trans (Real.le_coe_toNNReal M))).lipschitzOnWith
  · intro t ht
    exact (h.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · intro t ht
    exact (h'.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

private theorem join (hab : a ≤ b) (hbc : b ≤ c)
    (h : Solves A a b X U) (h' : Solves A b c (U b) V) :
    ∃ W, Solves A a c X W := by
  let W : ℝ → E := fun t => if t ≤ b then U t else V t
  have l : EqOn W U (Icc a b) := fun t ht => ite_eq_left ht.2
  have r : EqOn W V (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with e | lt
    · subst t
      exact (ite_eq_left le_rfl).trans h'.1.symm
    · exact ite_eq_right lt.not_ge
  have hl : ∀ t ∈ Icc a b, HasDerivWithinAt W (A t * W t) (Icc a b) t := by
    intro t ht
    rw [l ht]
    exact (h.2 t ht).congr_of_mem (fun _ hx => l hx) ht
  have hr : ∀ t ∈ Icc b c, HasDerivWithinAt W (A t * W t) (Icc b c) t := by
    intro t ht
    rw [r ht]
    exact (h'.2 t ht).congr_of_mem (fun _ hx => r hx) ht
  refine ⟨W, (l (left_mem_Icc.mpr hab)).trans h.1, ?_⟩
  intro t ht
  rcases lt_trichotomy t b with lt | eq | gt
  · apply (hl t ⟨ht.1, lt.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le_nhds lt)]
      with y hy hyb using ⟨hy.1, hyb⟩
  · subst t
    exact ((hl b ⟨hab, le_rfl⟩).union (hr b ⟨le_rfl, hbc⟩)).mono Icc_subset_Icc_union_Icc
  · apply (hr t ⟨gt.le, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_ge_nhds gt)]
      with y hy hyb using ⟨hyb, hy.2⟩

variable [CompleteSpace E]

private theorem short_interval (hab : a ≤ b) (ha : ContinuousOn A (Icc a b))
    {K : ℝ≥0} (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (hsmall : 2 * K * (b - a) ≤ 1) (X : E) : ∃ V, Solves A a b X V := by
  let t₀ : Icc a b := ⟨a, le_rfl, hab⟩
  suffices h : IsPicardLindelof (fun t x => A t * x) t₀ X ‖X‖₊ 0 (2 * K * ‖X‖₊) K from
    h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  constructor
  · exact fun t ht => (mul_lipschitz (hK t ht)).lipschitzOnWith
  · exact fun x _ => ha.mul continuousOn_const
  · intro t ht y hy
    have hsub : ‖y - X‖ ≤ ‖X‖ := by
      rw [← dist_eq_norm]
      exact mem_closedBall.mp hy
    have hn := (norm_le_norm_sub_add y X).trans (add_le_add_left hsub _)
    push_cast
    calc
      _ ≤ ‖A t‖ * ‖y‖ := norm_mul_le _ _
      _ ≤ (K : ℝ) * (‖X‖ + ‖X‖) := mul_le_mul (hK t ht) hn (norm_nonneg y) K.2
      _ = _ := by ring
  · change ((↑(2 * K * ‖X‖₊) : ℝ) * max (b - a) (a - a) ≤ _)
    rw [sub_self, max_eq_left (sub_nonneg.mpr hab)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg X)]

/-- A continuous coefficient gives a solution on the entire compact interval.
Bisect until the same short-time estimate works for every initial value. -/
theorem exists_solves (hab : a ≤ b) (ha : ContinuousOn A (Icc a b)) (X : E) :
    ∃ V, Solves A a b X V := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  let K := M.toNNReal
  have hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K :=
    fun t ht => (hM t ht).trans (Real.le_coe_toNNReal M)
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * (K : ℝ) * (b - a))
  suffices aux : ∀ m : ℕ, ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      2 * K * (v - u) ≤ (m : ℝ) + 1 → ∀ Y : E, ∃ W, Solves A u v Y W from
    aux n a b le_rfl hab le_rfl (by linarith) X
  intro m
  induction m with
  | zero =>
    intro u v hu huv hv hsize Y
    have hsub := Icc_subset_Icc hu hv
    exact short_interval huv (ha.mono hsub) (K := K)
      (fun t ht => hK t (hsub ht)) (by simpa using hsize) Y
  | succ m ih =>
    intro u v hu huv hv hsize Y
    push_cast at hsize
    let w := (u + v) / 2
    have huw : u ≤ w := by dsimp [w]; linarith
    have hwv : w ≤ v := by dsimp [w]; linarith
    obtain ⟨U, hU⟩ := ih u w hu huw (hwv.trans hv) (by dsimp [w]; nlinarith) Y
    obtain ⟨V, hV⟩ := ih w v (hu.trans huw) hwv hv (by dsimp [w]; nlinarith) (U w)
    exact join huw hwv hU hV

end Lean4QIntegrability.AlternatingPXP.MatrixPath
