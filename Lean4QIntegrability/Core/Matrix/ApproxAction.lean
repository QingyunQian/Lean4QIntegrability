module

public import Lean4QIntegrability.Core.Matrix.SignInput
public import Lean4QIntegrability.Core.Quasilocal.SectionTransfer

/-! # Products acting on norm-approximable sections -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Filter Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} {m : I → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {l : Filter I} {S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i))}
  {R : SectionRelation (fun i => EuclideanSpace ℂ (m i))}
  {U : ℕ → ∀ i, EuclideanSpace ℂ (m i) → Prop}
  {n : I → ℕ} {P : ∀ i, Fin (n i) → Matrix (m i) (m i) ℂ}
  {H A B X : ∀ i, Matrix (m i) (m i) ℂ} {b : ℕ} {K u : ℝ}
  {x : ∀ i, EuclideanSpace ℂ (m i)}

local notation (name := approxActionEval) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ)

/-- Matrix families acting on sections that can be approximated in norm. -/
def ApproxAction (l : Filter I) (S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i)))
    (A : ∀ i, Matrix (m i) (m i) ℂ) : Prop :=
  ∀ x, Approximable l S x → Approximable l S (fun i => T (A i) (x i))

namespace ApproxAction

theorem of_core {C : ℝ} (pos : 0 < C) (bound : ∀ᶠ i in l, ‖A i‖ ≤ C)
    (core : ∀ y ∈ S, Approximable l S (fun i => T (A i) (y i))) :
    ApproxAction l S A := by
  intro y hy
  refine hy.map (fun i v => T (A i) v) pos ?_ core
  filter_upwards [bound] with i hi v w
  rw [← map_sub]
  have h := (T (A i)).le_opNorm (v - w)
  rw [l2_opNorm_toEuclideanCLM] at h
  exact h.trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

theorem of_preserves (tr : SectionTransfer l S R)
    (pres : PreservesSections l R (fun i v => T (A i) v))
    {C : ℝ} (bound : ∀ᶠ i in l, ‖A i‖ ≤ C) : ApproxAction l S A :=
  of_core (A := A) (C := |C| + 1) (by positivity)
    (bound.mono fun _ h => (h.trans (le_abs_self _)).trans (le_add_of_nonneg_right zero_le_one))
    (fun _ hy => Approximable.of_mem (pres.mem tr hy))

theorem one : ApproxAction l S (fun _ => 1) := by
  intro y hy
  simpa only [map_one, one_apply_eq_self] using hy

theorem congr (h : ApproxAction l S A) (eq : ∀ᶠ i in l, A i = B i) :
    ApproxAction l S B :=
  fun y hy => (h y hy).congr (eq.mono fun i hi => by rw [hi])

theorem add (h : ApproxAction l S A) (k : ApproxAction l S B) :
    ApproxAction l S (fun i => A i + B i) := by
  intro y hy
  simp only [map_add, _root_.add_apply]
  exact (h _ hy).add (k _ hy)

theorem smul (h : ApproxAction l S A) (c : ℝ) :
    ApproxAction l S (fun i => c • A i) := by
  intro y hy
  refine ((h y hy).smul (c : ℂ)).congr (Eventually.of_forall fun i => ?_)
  simp only [Pi.smul_apply, ← Complex.coe_smul c (A i), map_smul, _root_.smul_apply]

theorem mul (h : ApproxAction l S A) (k : ApproxAction l S B) :
    ApproxAction l S (fun i => A i * B i) := by
  intro y hy
  simp only [map_mul, mul_apply_eq_comp]
  exact h _ (k _ hy)

/-- The extra factor of the unbounded matrix can be moved onto a
common test vector before taking the norm limit. -/
theorem mul_left (h : ApproxAction l S A) (tr : SectionTransfer l S R)
    (pres : PreservesSections l R (fun i v => T (H i) v))
    (side : ∀ᶠ i in l, SignSide (H i) (A i) u) (lt : u < 1) :
    ApproxAction l S (fun i => A i * H i) := by
  refine of_core (one_div_pos.mpr (sub_pos.mpr lt)) ?_ ?_
  · filter_upwards [side] with i hi
    rw [← hi.comm.eq]
    exact hi.bound_left lt
  intro y hy
  simp only [map_mul, mul_apply_eq_comp]
  exact h _ (Approximable.of_mem (pres.mem tr hy))

theorem pair (h : ApproxAction l S A) (k : ApproxAction l S B)
    (tr : SectionTransfer l S R)
    (pres : PreservesSections l R (fun i v => T (H i) v))
    (side : ∀ᶠ i in l, SignSide (H i) (A i) u) (lt : u < 1)
    (unit : ∀ᶠ i in l, IsUnit (H i))
    (rel : ApproxAction l S (fun i => (H i)⁻¹ * X i)) :
    ApproxAction l S (fun i => A i * X i * B i) := by
  refine (((h.mul_left tr pres side lt).mul rel).mul k).congr ?_
  filter_upwards [unit] with i hi
  rw [Matrix.mul_assoc (A i), Matrix.mul_nonsing_inv_cancel_left _ _
    ((isUnit_iff_isUnit_det _).mp hi)]

end ApproxAction

end
end Lean4QIntegrability.MatrixPath
