module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.Periodic.ChiralFullRankAxial
import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.ZeroCorrection
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial.AxisHamiltonian
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial.RealFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Conjugation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.StrictPart
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.Common
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A Reshetikhin-twisted six-vertex solution for the periodic chiral full-rank axial family.

An oriented spin rotation brings the exchange to `J = !![x, d, 0; -d, x, 0; 0, 0, K]` with `d ≠ 0`
and the field to `b = ![0, 0, b]`. Setting `r_xy = √(x² + d²) > 0`, `ω = (x + i d) / r_xy`,
`Δ = K / r_xy`, and `r² = Δ² - 1`, twisting the antiparallel exchange entries of the six-vertex
braid gate by `ω` and `ω⁻¹` preserves the braid Yang–Baxter equation and commutation with
`Z₁ + Z₂`. Dressing with `exp(i u b Z₁) · (·) · exp(-i v b Z₁)` yields an entire regular solution
whose diagonal density is Hermitian for all real `t`, equals the bond density at `t = 0`, and has
nonzero strict two-site part. Pulling back along the oriented spin frame finishes the proof. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition
  (leftBond rightBond leftBond_apply rightBond_apply IsBondDensity)
open ReshetikhinFamily
open NoHigherLocalCharges.IsingMixed
open NoHigherLocalCharges.SpinFrame (axes_and_bond_in_frame coordinates)
open LocalConservedQuantityHierarchy.ChiralFullRankAxial (chiralAxis exists_frame)
open NotApplicable (strictPart_eq_bondDensity)
open NormedSpace
open scoped Matrix.Norms.Operator

noncomputable section

namespace ChiralFullRankAxial

private abbrev Bond := Op (Fin 2) (Fin 2)
private abbrev Triple := Op (Fin 2) (Fin 3)

private abbrev pair (a : Pauli) : Bond := PauliString.toOp fun _ => a

private abbrev xySubYx : Bond :=
  Op.tensor ![Pauli.X.matrix, Pauli.Y.matrix] - Op.tensor ![Pauli.Y.matrix, Pauli.X.matrix]

private def chiralPair (ω : ℂ) : Bond :=
  ((ω + ω⁻¹) / 2) • (pair .X + pair .Y) + ((ω - ω⁻¹) / (2 * Complex.I)) • xySubYx

private def chiralBond (x d K : ℂ) : Bond :=
  x • (pair .X + pair .Y) + d • xySubYx + K • pair .Z

private def chiralGate (ω a b : ℂ) : Bond :=
  1 + ((a - 1) / 2) • (1 + pair .Z) + (b / 2) • chiralPair ω

private theorem chiralGate_apply {ω : ℂ} (hω : ω ≠ 0) (a b : ℂ) (i j k l : Fin 2) :
    chiralGate ω a b ![i, j] ![k, l] =
      (if i = j then a else 1) * (if i = k ∧ j = l then 1 else 0) +
      (if i = j then 0 else if i = 0 then b * ω else b * ω⁻¹) *
        (if j = k ∧ i = l then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [chiralGate, chiralPair, xySubYx, PauliString.toOp, Op.tensor_apply, Pauli.matrix,
      Fin.prod_univ_two, funext_iff, Fin.forall_fin_succ] <;>
    field_simp [hω, Complex.I_ne_zero] <;> ring_nf

private theorem left_action {ω : ℂ} (hω : ω ≠ 0) (a b : ℂ) (M : Triple) (i j k : Fin 2)
    (t : Fin 3 → Fin 2) :
    (leftBond (chiralGate ω a b) * M) ![i, j, k] t =
      (if i = j then a else 1) * M ![i, j, k] t +
      (if i = j then 0 else if i = 0 then b * ω else b * ω⁻¹) * M ![j, i, k] t := by
  have entry (s : Fin 3 → Fin 2) : leftBond (chiralGate ω a b) ![i, j, k] s =
      (if i = j then a else 1) * (if ![i, j, k] = s then 1 else 0) +
      (if i = j then 0 else if i = 0 then b * ω else b * ω⁻¹) *
        (if ![j, i, k] = s then 1 else 0) := by
    by_cases h : k = s 2 <;>
      simp [leftBond_apply, chiralGate_apply hω, funext_iff, Fin.forall_fin_succ, h]
  simp [Matrix.mul_apply, entry, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem right_action {ω : ℂ} (hω : ω ≠ 0) (a b : ℂ) (M : Triple) (i j k : Fin 2)
    (t : Fin 3 → Fin 2) :
    (rightBond (chiralGate ω a b) * M) ![i, j, k] t =
      (if j = k then a else 1) * M ![i, j, k] t +
      (if j = k then 0 else if j = 0 then b * ω else b * ω⁻¹) * M ![i, k, j] t := by
  have entry (s : Fin 3 → Fin 2) : rightBond (chiralGate ω a b) ![i, j, k] s =
      (if j = k then a else 1) * (if ![i, j, k] = s then 1 else 0) +
      (if j = k then 0 else if j = 0 then b * ω else b * ω⁻¹) *
        (if ![i, k, j] = s then 1 else 0) := by
    by_cases h : i = s 0 <;>
      simp [rightBond_apply, chiralGate_apply hω, funext_iff, Fin.forall_fin_succ, h]
  simp [Matrix.mul_apply, entry, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem chiralGate_braid {ω : ℂ} (hω : ω ≠ 0) (a b c d e f : ℂ)
    (ha : c = a * e - b * f) (hb : b = d * e - c * f) (hf : f = d * a - c * b) :
    rightBond (chiralGate ω a b) * leftBond (chiralGate ω c d) * rightBond (chiralGate ω e f) =
      leftBond (chiralGate ω e f) * rightBond (chiralGate ω c d) * leftBond (chiralGate ω a b) := by
  have action (M : Triple) :
      rightBond (chiralGate ω a b) * (leftBond (chiralGate ω c d) *
          (rightBond (chiralGate ω e f) * M)) =
        leftBond (chiralGate ω e f) * (rightBond (chiralGate ω c d) *
          (leftBond (chiralGate ω a b) * M)) := by
    ext s t
    obtain ⟨i, j, k, rfl⟩ : ∃ i j k, s = ![i, j, k] :=
      ⟨s 0, s 1, s 2, funext fun l => by fin_cases l <;> rfl⟩
    simp only [left_action hω, right_action hω]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num <;>
      field_simp [hω] <;> grind
  simpa only [mul_one, Matrix.mul_assoc] using action 1

/-! ### Entire weights, including the case `r = 0` -/

private def flip (r x : ℂ) : ℂ :=
  if r = 0 then x else Complex.sinh (r * x) / r

private def parallel (Δ r x : ℂ) : ℂ := Complex.cosh (r * x) + Δ * flip r x

private theorem parallel_add {Δ r : ℂ} (hr : r ^ 2 = Δ ^ 2 - 1) (x y : ℂ) :
    parallel Δ r (x + y) = parallel Δ r x * parallel Δ r y - flip r x * flip r y := by
  by_cases h : r = 0
  · subst r
    simp [parallel, flip]
    linear_combination x * y * hr
  · simp only [parallel, flip, ite_eq_right h, mul_add, Complex.sinh_add, Complex.cosh_add]
    field_simp
    linear_combination Complex.sinh (r * x) * Complex.sinh (r * y) * hr

private theorem flip_sub (Δ r x y : ℂ) :
    flip r (x - y) = flip r x * parallel Δ r y - parallel Δ r x * flip r y := by
  by_cases h : r = 0
  · subst r
    simp [parallel, flip]
    ring
  · simp only [parallel, flip, ite_eq_right h, mul_sub, Complex.sinh_sub]
    ring

private theorem flip_zero (r : ℂ) : flip r 0 = 0 := by simp [flip]

private def chiralCore (ω J Δ r s : ℂ) : Bond :=
  (1 - Δ * (2 * Complex.I * J * s) / 2) •
    chiralGate ω (parallel Δ r (2 * Complex.I * J * s)) (flip r (2 * Complex.I * J * s))

private theorem chiralCore_braid {ω Δ r : ℂ} (hω : ω ≠ 0) (hr : r ^ 2 = Δ ^ 2 - 1)
    (J u v w : ℂ) :
    rightBond (chiralCore ω J Δ r (u - v)) * leftBond (chiralCore ω J Δ r (u - w)) *
        rightBond (chiralCore ω J Δ r (v - w)) =
      leftBond (chiralCore ω J Δ r (v - w)) * rightBond (chiralCore ω J Δ r (u - w)) *
        leftBond (chiralCore ω J Δ r (u - v)) := by
  let x := 2 * Complex.I * J * (u - v)
  let y := 2 * Complex.I * J * (v - w)
  have add : 2 * Complex.I * J * (u - w) = x + y := by dsimp [x, y]; ring
  have h := chiralGate_braid hω _ _ _ _ _ _ (parallel_add hr x y)
    (by simpa only [add_sub_cancel_right] using flip_sub Δ r (x + y) y)
    (by simpa only [add_sub_cancel_left] using flip_sub Δ r (x + y) x)
  simp only [chiralCore, add, leftBond, rightBond, Op.embed_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  exact congrArg₂ (fun (c : ℂ) (M : Triple) => c • M) (by ring) h

/-! ### The axial field commutes with the twisted six-vertex matrix -/

private theorem pair_coordinates (s : Fin 2 → Fin 2) : ∃ i j, s = ![i, j] :=
  ⟨s 0, s 1, funext fun l => by fin_cases l <;> rfl⟩

private theorem total_eq_diagonal (m : ℂ) :
    (Op.site (m • Pauli.Z.matrix) (0 : Fin 2) + Op.site (m • Pauli.Z.matrix) 1 : Bond) =
      Matrix.diagonal fun s =>
        m * ((if s 0 = 0 then 1 else -1) + (if s 1 = 0 then 1 else -1)) := by
  ext s t
  obtain ⟨i, j, rfl⟩ := pair_coordinates s
  obtain ⟨k, l, rfl⟩ := pair_coordinates t
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Op.site, Fin.prod_univ_two, Pauli.matrix, Matrix.one_apply, funext_iff,
      Fin.forall_fin_succ, Function.update] <;> ring

private theorem total_commute {ω : ℂ} (hω : ω ≠ 0) (m a b : ℂ) :
    Commute (Op.site (m • Pauli.Z.matrix) (0 : Fin 2) + Op.site (m • Pauli.Z.matrix) 1)
      (chiralGate ω a b) := by
  rw [total_eq_diagonal, Commute, SemiconjBy]
  ext s t
  obtain ⟨i, j, rfl⟩ := pair_coordinates s
  obtain ⟨k, l, rfl⟩ := pair_coordinates t
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, chiralGate_apply hω]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [mul_comm]

private theorem dress {M : Type} [Monoid M] (X Y : ℂ → M)
    (xy : ∀ s t, Commute (X s) (Y t)) (xx : ∀ s t, Commute (X s) (X t))
    (inv : ∀ t, X (-t) * X t = 1) (invY : ∀ t, Y (-t) * Y t = 1)
    (A B D P Q S : M)
    (ha : ∀ t, Commute (Y t * X t) A) (hd : ∀ t, Commute (X t * Y t) D)
    (hq : ∀ t, Commute (X t * Y t) Q)
    (hb : ∀ t, Commute (X t) B) (hp : ∀ t, Commute (X t) P)
    (hs : ∀ t, Commute (X t) S) (h : P * Q * S = A * B * D) (u v w : ℂ) :
    Y u * P * Y (-v) * (X u * Q * X (-w)) * (Y v * S * Y (-w)) =
      X v * A * X (-w) * (Y u * B * Y (-w)) * (X u * D * X (-v)) := by
  have twist : Y (-v) * Q * Y v = X v * Q * X (-v) := by
    have e := congrArg (fun z => Y (-v) * z * X (-v)) (hq v).eq
    simp only [(xy v v).eq, ← mul_assoc, invY, one_mul] at e
    rw [mul_assoc _ (X v), (xx v (-v)).eq, inv, mul_one] at e
    exact e.symm
  have l : Y u * P * Y (-v) * (X u * Q * X (-w)) * (Y v * S * Y (-w)) =
      X v * (Y u * X u) * (P * Q * S) * (X (-w) * Y (-w)) * X (-v) := by
    simp only [mul_assoc]
    rw [(xy u (-v)).symm.left_comm, (hp u).symm.left_comm, (xy (-w) v).left_comm,
      (hs (-w)).left_comm, ← mul_assoc (Y (-v)) Q, ← mul_assoc (Y (-v) * Q), twist]
    simp only [mul_assoc]
    rw [(hp v).symm.left_comm, (xx u v).left_comm, (xy v u).symm.left_comm,
      (hs (-v)).left_comm, (xx (-v) (-w)).left_comm, (xy (-v) (-w)).eq]
  rw [l, h]
  simp only [mul_assoc]
  rw [(xy (-w) u).left_comm, (hb (-w)).left_comm, (xy u (-w)).symm.left_comm,
    (xx (-w) u).left_comm, (hb u).symm.left_comm, ← mul_assoc (Y u) (X u),
    (ha u).left_comm, ← mul_assoc (X (-w)) (Y (-w)), (hd (-w)).symm.left_comm]
  simp only [mul_assoc]

private theorem embed_exp (e : Fin 2 ↪ Fin 3) (G : Bond) :
    Op.embed e (exp G) = exp (Op.embed e G) := by
  let f : Bond →+* Triple :=
    { toFun := Op.embed e
      map_zero' := Op.embed_zero e
      map_add' := Op.embed_add e
      map_one' := Op.embed_one e
      map_mul' := Op.embed_mul e }
  exact map_exp f (Op.embedLinear e).continuous_of_finiteDimensional G

private theorem site_commute (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (Op.site M (0 : Fin 3)) (Op.site M 1) := by
  rw [Commute, SemiconjBy, Op.site, Op.site, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext k
  fin_cases k <;> simp

private theorem total_commute_left {ω : ℂ} (hω : ω ≠ 0) (b J Δ r s : ℂ) :
    Commute (Op.site (b • Pauli.Z.matrix) (0 : Fin 3) + Op.site (b • Pauli.Z.matrix) 1)
      (leftBond (chiralCore ω J Δ r s)) := by
  have q : Commute (Op.site (b • Pauli.Z.matrix) (0 : Fin 2) + Op.site (b • Pauli.Z.matrix) 1)
      (chiralCore ω J Δ r s) := (total_commute hω b _ _).smul_right _
  have e := congrArg (leftBond (d := 2)) q.eq
  simp only [leftBond, Op.embed_mul, Op.embed_add, NoHigherLocalCharges.XXX.embed_site] at e
  exact e

private def twist (b : ℂ) : Bond := Complex.I • Op.site (b • Pauli.Z.matrix) 0

private def chiralSolution (ω J Δ r b : ℂ) : Checked 2 :=
  fun p => exp (p.1 • twist b) * chiralCore ω J Δ r (p.1 - p.2) * exp (-p.2 • twist b)

private theorem chiralSolution_braid {ω Δ r : ℂ} (hω : ω ≠ 0) (hr : r ^ 2 = Δ ^ 2 - 1)
    (J b u v w : ℂ) : Braid (chiralSolution ω J Δ r b) u v w := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := b • Pauli.Z.matrix
  let X : ℂ → Triple := fun t => exp (t • (Complex.I • Op.site M (0 : Fin 3)))
  let Y : ℂ → Triple := fun t => exp (t • (Complex.I • Op.site M (1 : Fin 3)))
  have xy (s t : ℂ) : Commute (X s) (Y t) :=
    ((((site_commute M).smul_left Complex.I).smul_right Complex.I).smul_left s |>.smul_right t).exp
  have inv (G : Triple) (t : ℂ) : exp (-t • G) * exp (t • G) = 1 := by
    erw [← exp_add_of_commute (((Commute.refl G).smul_left (-t)).smul_right t)]
    simp
  have left (s t : ℂ) : Commute (X t * Y t) (leftBond (chiralCore ω J Δ r s)) := by
    unfold X Y
    erw [← exp_add_of_commute ((((site_commute M).smul_left Complex.I).smul_right Complex.I
      |>.smul_left t).smul_right t), ← smul_add, ← smul_add]
    exact (((total_commute_left hω b J Δ r s).smul_left _).smul_left _).exp_left
  have right (s t : ℂ) : Commute (X t) (rightBond (chiralCore ω J Δ r s)) := by
    have q := NoHigherLocalCharges.XXX.commute_site_embed
      (Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)) M (chiralCore ω J Δ r s) (i := 0) (by decide)
    exact ((q.smul_left _).smul_left _).exp_left
  simp only [Braid, chiralSolution, twist, leftBond, rightBond, Op.embed_mul, embed_exp,
    Op.embed_smul, NoHigherLocalCharges.XXX.embed_site]
  exact dress X Y xy (fun s t => (((Commute.refl _).smul_left s).smul_right t).exp)
    (inv _) (inv _) _ _ _ _ _ _ (fun t => by rw [(xy t t).symm.eq]; exact left _ t)
    (left _) (left _) (right _) (right _) (right _) (chiralCore_braid hω hr J u v w) u v w

/-! ### Analyticity, regularity, and diagonal derivative -/

private theorem chiralSolution_analytic (ω J Δ r b : ℂ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (chiralSolution ω J Δ r b) p := by
  have d : AnalyticAt ℂ (fun q : ℂ × ℂ => 2 * Complex.I * J * (q.1 - q.2)) p :=
    analyticAt_const.mul (analyticAt_fst.sub analyticAt_snd)
  have hf : AnalyticAt ℂ (fun q : ℂ × ℂ => flip r (2 * Complex.I * J * (q.1 - q.2))) p := by
    by_cases h : r = 0
    · simpa only [flip, h, ite_true] using d
    · simp only [flip, ite_eq_right h]
      exact (Complex.analyticAt_sinh.comp (analyticAt_const.mul d)).div_const
  have ha : AnalyticAt ℂ (fun q : ℂ × ℂ => parallel Δ r (2 * Complex.I * J * (q.1 - q.2))) p :=
    (Complex.analyticAt_cosh.comp (analyticAt_const.mul d)).add (analyticAt_const.mul hf)
  have hg : AnalyticAt ℂ (fun q : ℂ × ℂ =>
      chiralGate ω (parallel Δ r (2 * Complex.I * J * (q.1 - q.2)))
        (flip r (2 * Complex.I * J * (q.1 - q.2)))) p :=
    (analyticAt_const.add (((ha.sub analyticAt_const).div_const).smul analyticAt_const)).add
      ((hf.div_const).smul analyticAt_const)
  have hc : AnalyticAt ℂ (fun q : ℂ × ℂ => chiralCore ω J Δ r (q.1 - q.2)) p :=
    (analyticAt_const.sub (analyticAt_const.mul d).div_const).smul hg
  have x : AnalyticAt ℂ (fun q : ℂ × ℂ => exp (q.1 • twist b)) p :=
    (exp_analytic _).comp (analyticAt_fst.smul analyticAt_const)
  have y : AnalyticAt ℂ (fun q : ℂ × ℂ => exp (-q.2 • twist b)) p :=
    (exp_analytic _).comp (analyticAt_snd.neg.smul analyticAt_const)
  exact (x.mul hc).mul y

private theorem chiralCore_zero (ω J Δ r : ℂ) : chiralCore ω J Δ r 0 = 1 := by
  simp [chiralCore, parallel, chiralGate, flip_zero]

private theorem chiralSolution_regular (ω J Δ r b z : ℂ) :
    chiralSolution ω J Δ r b (z, z) = 1 := by
  simp only [chiralSolution, sub_self, chiralCore_zero, mul_one, neg_smul]
  erw [← exp_add_of_commute ((Commute.refl (z • twist b)).neg_right)]
  simp

private theorem chiralCore_deriv (ω J Δ r t : ℂ) :
    HasDerivAt (fun u : ℂ => chiralCore ω J Δ r (u - t))
      (Complex.I • (J • chiralPair ω + (J * Δ) • pair .Z)) t := by
  let x := fun u : ℂ => 2 * Complex.I * J * (u - t)
  have hx : HasDerivAt x (2 * Complex.I * J) t := by
    simpa [x] using ((hasDerivAt_id' t).sub_const t).const_mul (2 * Complex.I * J)
  have h0 : x t = 0 := by simp [x]
  have hb : HasDerivAt (fun u => flip r (x u)) (2 * Complex.I * J) t := by
    by_cases h : r = 0
    · simpa only [flip, h, ite_true] using hx
    · simpa [flip, h, h0, mul_div_cancel_left₀ _ h] using
        (hx.const_mul r).csinh.div_const r
  have ha : HasDerivAt (fun u => parallel Δ r (x u)) (Δ * (2 * Complex.I * J)) t := by
    simpa [parallel, h0] using (hx.const_mul r).ccosh.fun_add (hb.const_mul Δ)
  have hg := (HasDerivAt.const_add (1 : Bond)
    (((ha.sub_const 1).div_const 2).smul_const (1 + pair .Z))).fun_add
      ((hb.div_const 2).smul_const (chiralPair ω))
  have hd := (HasDerivAt.const_sub (1 : ℂ) ((hx.const_mul Δ).div_const 2)).smul hg
  refine hd.congr_deriv ?_
  simp only [x, sub_self, mul_zero, parallel, flip_zero, Complex.cosh_zero, add_zero, zero_div,
    zero_smul, sub_zero, one_smul]
  match_scalars <;> ring

private theorem chiralSolution_density (ω J Δ r b : ℂ) (t : ℝ) :
    density (chiralSolution ω J Δ r b) t =
      exp ((t : ℂ) • twist b) * (J • chiralPair ω + (J * Δ) • pair .Z) *
        exp (-(t : ℂ) • twist b) + Op.site (b • Pauli.Z.matrix) 0 := by
  let G := twist b
  have d := ((hasDerivAt_exp_smul_const' G (t : ℂ)).mul (chiralCore_deriv ω J Δ r t)).mul_const
    (exp (-(t : ℂ) • G))
  have inv : exp ((t : ℂ) • G) * exp (-(t : ℂ) • G) = 1 := by
    simpa [chiralSolution, chiralCore_zero] using chiralSolution_regular ω J Δ r b t
  unfold density
  erw [d.deriv]
  simp only [sub_self, chiralCore_zero, mul_one, add_mul, mul_assoc G]
  erw [inv, mul_one]
  rw [smul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  simp only [G, twist, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, add_comm]
  rfl

/-! ### Canonical `chiralAxis` parameters -/

private theorem bondDensity_chiralAxis (x d K b : ℝ) :
    bondDensity (chiralAxis x d K b) = chiralBond x d K := by
  ext s t
  obtain ⟨i, j, rfl⟩ := pair_coordinates s
  obtain ⟨k, l, rfl⟩ := pair_coordinates t
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bondDensity, chiralAxis, chiralBond, xySubYx, pair, PauliString.toOp, Op.tensor_apply,
      Pauli.matrix, Fin.sum_univ_three, Fin.prod_univ_two, axis] <;>
    ring

private theorem chiralAxis_field (x d K b : ℝ) :
    axisMatrix (chiralAxis x d K b).b = (b : ℂ) • Pauli.Z.matrix := by
  simp [axisMatrix, chiralAxis, Fin.sum_univ_three, axis]

private theorem site_isHermitian (v : Fin 3 → ℝ) :
    (Op.site (axisMatrix v) (0 : Fin 2)).IsHermitian := by
  rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp [(axisMatrix_isHermitian v).eq]

private theorem chiralAxis_density {x d K b : ℝ} (hd : d ≠ 0) (r : ℂ) (t : ℝ) :
    let r_xy : ℝ := Real.sqrt (x ^ 2 + d ^ 2)
    let ω : ℂ := ((x : ℂ) + Complex.I * d) / r_xy
    density (chiralSolution ω r_xy ((K / r_xy : ℝ) : ℂ) r b) t =
      exp ((t : ℂ) • twist b) * bondDensity (chiralAxis x d K b) * exp (-(t : ℂ) • twist b) +
        Op.site (axisMatrix (chiralAxis x d K b).b) 0 := by
  intro r_xy ω
  have hpos : 0 < x ^ 2 + d ^ 2 := by positivity
  have hr_pos : 0 < r_xy := Real.sqrt_pos.mpr hpos
  have hr_ne : (r_xy : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hsq : ((x : ℂ) + Complex.I * d) * ((x : ℂ) - Complex.I * d) = (r_xy : ℂ) ^ 2 := by
    have hr2 : (r_xy : ℂ) ^ 2 = (x : ℂ) ^ 2 + (d : ℂ) ^ 2 := by
      exact_mod_cast Real.sq_sqrt hpos.le
    rw [hr2]
    linear_combination -(d : ℂ) ^ 2 * Complex.I_sq
  have hω_inv : ω⁻¹ = ((x : ℂ) - Complex.I * d) / r_xy := by
    have hnum_ne : ((x : ℂ) + Complex.I * d) ≠ 0 := by
      intro h0
      have : (r_xy : ℂ) ^ 2 = 0 := by rw [← hsq, h0, zero_mul]
      exact pow_ne_zero 2 hr_ne this
    dsimp [ω]
    rw [inv_div]
    field_simp [hnum_ne, hr_ne]
    exact hsq.symm
  have hpair : (r_xy : ℂ) • chiralPair ω = (x : ℂ) • (pair .X + pair .Y) + (d : ℂ) • xySubYx := by
    unfold chiralPair
    rw [smul_add, smul_smul, smul_smul]
    have h1 : (r_xy : ℂ) * ((ω + ω⁻¹) / 2) = x := by
      dsimp [ω]; rw [hω_inv]; field_simp [hr_ne]; ring
    have h2 : (r_xy : ℂ) * ((ω - ω⁻¹) / (2 * Complex.I)) = d := by
      dsimp [ω]; rw [hω_inv]; field_simp [hr_ne, Complex.I_ne_zero]; ring
    rw [h1, h2]
  have hratio : (r_xy : ℂ) * ((K / r_xy : ℝ) : ℂ) = K := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ K hr_pos.ne']
  rw [chiralSolution_density, hpair, hratio, bondDensity_chiralAxis, chiralBond, chiralAxis_field]

private theorem chiralAxis_hermitian {x d K b : ℝ} (hd : d ≠ 0) (r : ℂ) (t : ℝ) :
    let r_xy : ℝ := Real.sqrt (x ^ 2 + d ^ 2)
    let ω : ℂ := ((x : ℂ) + Complex.I * d) / r_xy
    (density (chiralSolution ω r_xy ((K / r_xy : ℝ) : ℂ) r b) t).IsHermitian := by
  intro r_xy ω
  rw [chiralAxis_density hd]
  apply Matrix.IsHermitian.add _ (site_isHermitian _)
  have e : exp (-(t : ℂ) • twist b) = (exp ((t : ℂ) • twist b)).conjTranspose := by
    have h := site_isHermitian (chiralAxis x d K b).b
    rw [chiralAxis_field] at h
    rw [← Matrix.exp_conjTranspose, twist, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      h.eq]
    simp
  rw [e]
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (bondDensity_isHermitian _).eq, mul_assoc]

private theorem chiralAxis_anchor {x d K b : ℝ} (hd : d ≠ 0) (r : ℂ) :
    let r_xy : ℝ := Real.sqrt (x ^ 2 + d ^ 2)
    let ω : ℂ := ((x : ℂ) + Complex.I * d) / r_xy
    density (chiralSolution ω r_xy ((K / r_xy : ℝ) : ℂ) r b) 0 =
      fieldBondDensity (chiralAxis x d K b) := by
  intro r_xy ω
  rw [chiralAxis_density hd]
  simp [fieldBondDensity, axisMatrix]

/-! ### Pulling back along an oriented spin frame -/

private theorem inverse_adjoint {O : Matrix (Fin 3) (Fin 3) ℝ}
    {S T : Matrix (Fin 2) (Fin 2) ℂ} (inv : T * S = 1)
    (back : ∀ a, T * (axis a).matrix * S = spin (O.col a)) {N : ℕ} (Q : Op (Fin 2) (Fin N)) :
    (conj T S Q).conjTranspose = conj T S Q.conjTranspose := by
  have spin_herm (v : Fin 3 → ℝ) : (spin v).IsHermitian := by
    simpa [spin, axisMatrix] using axisMatrix_isHermitian v
  have axes (w : Pauli) : (T * w.matrix * S).IsHermitian := by
    cases w with
    | I => simp [Pauli.matrix, inv]
    | X => exact (back 0).symm ▸ spin_herm (O.col 0)
    | Y => exact (back 1).symm ▸ spin_herm (O.col 1)
    | Z => exact (back 2).symm ▸ spin_herm (O.col 2)
  have hQ : Q ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix N)) := by
    rw [PauliWord.span_all]
    exact Submodule.mem_top
  induction hQ using Submodule.span_induction with
  | mem A h =>
    obtain ⟨w, rfl⟩ := h
    rw [show w.matrix.conjTranspose = w.matrix from PauliString.toOp_isHermitian w]
    change (conj T S (Op.tensor fun i => (w i).matrix)).conjTranspose =
      conj T S (Op.tensor fun i => (w i).matrix)
    rw [conj_tensor, Op.tensor_conjTranspose]
    exact congrArg Op.tensor (funext fun i => (axes (w i)).eq)
  | zero => simp
  | add _ _ _ _ ha hb => simp only [conj_add, Matrix.conjTranspose_add, ha, hb]
  | smul a _ _ ha => simp only [conj_smul, Matrix.conjTranspose_smul, ha]

private def conjChecked (T S : Matrix (Fin 2) (Fin 2) ℂ) (C : Checked 2) : Checked 2 :=
  fun z => conj T S (C z)

private theorem conjChecked_analytic (T S : Matrix (Fin 2) (Fin 2) ℂ) {C : Checked 2}
    (hC : ∀ p, AnalyticAt ℂ C p) (p : ℂ × ℂ) : AnalyticAt ℂ (conjChecked T S C) p :=
  (analyticAt_const.mul (hC p)).mul analyticAt_const

private theorem conjChecked_regular {T S : Matrix (Fin 2) (Fin 2) ℂ} (inv : T * S = 1)
    {C : Checked 2} (hC : ∀ z, C (z, z) = 1) (z : ℂ) : conjChecked T S C (z, z) = 1 := by
  rw [conjChecked, hC]
  exact conj_one inv

private theorem conjChecked_braid {T S : Matrix (Fin 2) (Fin 2) ℂ} (inv : T * S = 1)
    {C : Checked 2} (hC : ∀ u v w, Braid C u v w) (u v w : ℂ) :
    Braid (conjChecked T S C) u v w := by
  have lb (A : Bond) : leftBond (conj T S A) = conj T S (leftBond A) :=
    (conj_embed inv _ A).symm
  have rb (A : Bond) : rightBond (conj T S A) = conj T S (rightBond A) :=
    (conj_embed inv _ A).symm
  have h := hC u v w
  unfold Braid at h ⊢
  simp only [conjChecked, lb, rb, ← conj_mul inv]
  exact congrArg (conj T S) h

private theorem density_conjChecked (T S : Matrix (Fin 2) (Fin 2) ℂ) {C : Checked 2} (t : ℝ)
    (hC : AnalyticAt ℂ C (t, t)) :
    density (conjChecked T S C) t = conj T S (density C t) := by
  have diff : DifferentiableAt ℂ (fun u : ℂ => C (u, (t : ℂ))) t := by
    have hp : DifferentiableAt ℂ (fun u : ℂ => (u, (t : ℂ))) (t : ℂ) :=
      differentiableAt_id.prodMk (differentiableAt_const (t : ℂ))
    exact DifferentiableAt.comp (g := C) (f := fun u : ℂ => (u, (t : ℂ))) (t : ℂ)
      hC.differentiableAt hp
  have d := (diff.hasDerivAt.const_mul (Op.tensor fun _ : Fin 2 => T)).mul_const
    (Op.tensor fun _ : Fin 2 => S)
  unfold density conjChecked
  erw [d.deriv]
  rw [conj, Matrix.mul_smul, Matrix.smul_mul]
  rfl

private theorem isBondDensity_conj {p q : Parameters} {O : Matrix (Fin 3) (Fin 3) ℝ}
    {S T : Matrix (Fin 2) (Fin 2) ℂ} (inv : T * S = 1)
    (back : ∀ a, T * (axis a).matrix * S = spin (O.col a))
    (frame : ∀ N, conj T S (hamiltonian .periodic q N) = hamiltonian .periodic p N)
    {h : Bond} (hq : IsBondDensity (periodic.family q) h) :
    IsBondDensity (periodic.family p) (conj T S h) := by
  refine ⟨(inverse_adjoint inv back h).trans (congrArg (conj T S) hq.1.eq), fun N hN h₂ => ?_⟩
  have e : Chain.translationSum .periodic h₂ h = hamiltonian .periodic q N := hq.2 N hN h₂
  change Chain.translationSum .periodic h₂ (conj T S h) = hamiltonian .periodic p N
  rw [← frame N, ← e]
  simp only [Chain.translationSum, conj_sum, conj_embed inv]

end ChiralFullRankAxial

open ChiralFullRankAxial in
/-- The normal nonsymmetric full-rank chiral exchange with an axial field admits a
Reshetikhin-twisted regular six-vertex solution dressed with the axial field evolution. -/
public theorem periodicChiralFullRankAxial :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.chiralFullRankAxial where
  nonempty := GeneralizedReshetikhinCondition.periodicChiralFullRankAxial.nonempty
  applicable p _ :=
    ⟨⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      fieldBondDensity p, fieldBondDensity_isBondDensity p⟩, fun h => False.elim (by
        change 2 ≤ 1 at h
        omega)⟩
  satisfies (p : Parameters) hp := by
    obtain ⟨O, x, d, K, b, orth, orient, hd, shape⟩ := exists_frame p hp
    obtain ⟨S, T, inv, axes, bonds⟩ := axes_and_bond_in_frame O orth orient
    have rev : T * S = 1 := mul_eq_one_comm.mp inv
    have back (a : Fin 3) : T * (axis a).matrix * S = spin (O.col a) := by
      rw [← axes]
      simp only [Matrix.mul_assoc, rev, mul_one, ← Matrix.mul_assoc T S, one_mul]
    have spinBack (q : Fin 3 → ℝ) : T * spin q * S = spin (O.mulVec q) := by
      calc
        _ = ∑ a, (q a : ℂ) • spin (O.col a) := by
          conv_lhs => rw [spin]
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, back]
        _ = _ := by
          ext i j
          simp [spin, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.col, Complex.ofReal_add,
            Complex.ofReal_mul, Matrix.smul_apply]
          ring
    have fieldEq : T * spin (coordinates p O).b * S = spin p.b := by
      rw [spinBack]
      simp only [coordinates, Matrix.mulVec_mulVec, mul_eq_one_comm.mp orth, Matrix.one_mulVec]
    have bondEq : conj T S (bondDensity (coordinates p O)) = bondDensity p := by
      rw [← bonds, conj_conj inv]
    have frame (N : ℕ) :
        conj T S (hamiltonian .periodic (coordinates p O) N) = hamiltonian .periodic p N := by
      unfold hamiltonian
      simp only [field_eq, conj_add, conj_sum, conj_site rev, fieldEq]
      split <;> simp only [Chain.translationSum, conj_sum, conj_embed rev, bondEq, conj_zero]
    let r_xy : ℝ := Real.sqrt (x ^ 2 + d ^ 2)
    let ω : ℂ := ((x : ℂ) + Complex.I * d) / r_xy
    have hpos : 0 < x ^ 2 + d ^ 2 := by positivity
    have hr_ne : (r_xy : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    have hω : ω ≠ 0 := by
      apply div_ne_zero _ hr_ne
      intro h0
      have hre : x = 0 := by simpa using congrArg Complex.re h0
      have him : d = 0 := by simpa using congrArg Complex.im h0
      exact hd him
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((((K / r_xy : ℝ) : ℂ)) ^ 2 - 1)
      (by decide : 0 < 2)
    let C0 : Checked 2 := chiralSolution ω r_xy ((K / r_xy : ℝ) : ℂ) r b
    let C : Checked 2 := conjChecked T S C0
    have hbond : IsBondDensity (periodic.family p)
        (conj T S (fieldBondDensity (chiralAxis x d K b))) := by
      rw [← shape]
      exact isBondDensity_conj rev back frame (fieldBondDensity_isBondDensity _)
    have hanchor : density C 0 = conj T S (fieldBondDensity (chiralAxis x d K b)) := by
      dsimp [C, C0]
      rw [density_conjChecked T S 0 (chiralSolution_analytic _ _ _ _ _ _), chiralAxis_anchor hd]
    refine ⟨1, one_pos, C,
      fun z _ => conjChecked_analytic T S (chiralSolution_analytic _ _ _ _ _) z,
      fun z _ => conjChecked_regular rev (chiralSolution_regular _ _ _ _ _) z,
      fun u _ v _ w _ => conjChecked_braid rev (chiralSolution_braid hω hr _ _ ) u v w,
      fun t _ => ?_, ?_, ?_⟩
    · dsimp [C, C0]
      erw [density_conjChecked T S t (chiralSolution_analytic _ _ _ _ _ _)]
      exact (inverse_adjoint rev back _).trans
        (congrArg (conj T S) (chiralAxis_hermitian hd r t).eq)
    · erw [hanchor]
      exact hbond
    · obtain ⟨h, hhd, hn⟩ :=
        (GeneralizedReshetikhinCondition.periodicChiralFullRankAxial.applicable p hp).2.2.2
      change GeneralizedReshetikhinCondition.strictPart (density C 0) ≠ 0
      erw [hanchor, strictPart_eq_bondDensity p hbond, ← strictPart_eq_bondDensity p hhd]
      exact hn

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix
