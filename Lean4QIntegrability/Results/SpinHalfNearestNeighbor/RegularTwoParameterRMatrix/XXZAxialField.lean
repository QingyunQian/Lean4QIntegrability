module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.Periodic.XxzAxialField
import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Uniaxial
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.ZeroCorrection
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.AxisHamiltonian
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.SixVertex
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The six-vertex solution for the periodic XXZ chain with a field along its simple axis.

Write the exchange as `J = a(1 - uuᵀ) + c uuᵀ` with a unit axis `u` and the field as `b u`.
In the frame where `u` is the Z axis the witness in braid form is

`C(x, y) = exp(i x b Z₁) · g(x - y) · exp(-i y b Z₁)`,

where `g` is the six-vertex matrix with anisotropy `Δ = c / a` and spectral scale `a`.
The six-vertex matrix commutes with `Z₁ + Z₂`, so the one-site factors move to the two ends
of the braid identity. Its density at zero is the exchange bond plus the field on the first
site. A Hermitian involution of the on-site basis carries the witness back to the axis `u`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition
  (leftBond rightBond leftBond_apply rightBond_apply IsBondDensity)
open ReshetikhinFamily
open NoHigherLocalCharges.IsingMixed
open LocalConservedQuantityHierarchy.XXZAxialField
  (axisParameters exists_axial_unitary hamiltonian_in_axial_frame xxzBond bondDensity_eq_xxzBond)
open NotApplicable (strictPart_eq_bondDensity)
open NormedSpace
open scoped Matrix.Norms.Operator

noncomputable section

namespace XXZAxialField

private abbrev Bond := Op (Fin 2) (Fin 2)
private abbrev Triple := Op (Fin 2) (Fin 3)

private abbrev pair (a : Pauli) : Bond := PauliString.toOp fun _ => a

/-! ### The braid identity of the six-vertex matrix reduces to three scalar equations -/

/-- Parallel spins along Z carry the weight `a`. Antiparallel spins carry the block with
diagonal `1` and exchange weight `b`. -/
private def gate (a b : ℂ) : Bond :=
  1 + ((a - 1) / 2) • (1 + pair .Z) + (b / 2) • (pair .X + pair .Y)

private theorem gate_apply (a b : ℂ) (i j k l : Fin 2) :
    gate a b ![i, j] ![k, l] =
      (if i = j then a else 1) * (if i = k ∧ j = l then 1 else 0) +
      (if i = j then 0 else b) * (if j = k ∧ i = l then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [gate, PauliString.toOp, Pauli.matrix, Fin.prod_univ_two,
      Matrix.one_apply, funext_iff, Fin.forall_fin_succ, Complex.I_mul_I]

private theorem left_action (a b : ℂ) (M : Triple) (i j k : Fin 2) (t : Fin 3 → Fin 2) :
    (leftBond (gate a b) * M) ![i, j, k] t =
      (if i = j then a else 1) * M ![i, j, k] t +
      (if i = j then 0 else b) * M ![j, i, k] t := by
  have entry (s : Fin 3 → Fin 2) : leftBond (gate a b) ![i, j, k] s =
      (if i = j then a else 1) * (if ![i, j, k] = s then 1 else 0) +
      (if i = j then 0 else b) * (if ![j, i, k] = s then 1 else 0) := by
    by_cases h : k = s 2 <;> simp [leftBond_apply, gate_apply, funext_iff, Fin.forall_fin_succ, h]
  simp [Matrix.mul_apply, entry, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem right_action (a b : ℂ) (M : Triple) (i j k : Fin 2) (t : Fin 3 → Fin 2) :
    (rightBond (gate a b) * M) ![i, j, k] t =
      (if j = k then a else 1) * M ![i, j, k] t +
      (if j = k then 0 else b) * M ![i, k, j] t := by
  have entry (s : Fin 3 → Fin 2) : rightBond (gate a b) ![i, j, k] s =
      (if j = k then a else 1) * (if ![i, j, k] = s then 1 else 0) +
      (if j = k then 0 else b) * (if ![i, k, j] = s then 1 else 0) := by
    by_cases h : i = s 0 <;> simp [rightBond_apply, gate_apply, funext_iff, Fin.forall_fin_succ, h]
  simp [Matrix.mul_apply, entry, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem gate_braid (a b c d e f : ℂ)
    (ha : c = a * e - b * f) (hb : b = d * e - c * f) (hf : f = d * a - c * b) :
    rightBond (gate a b) * leftBond (gate c d) * rightBond (gate e f) =
      leftBond (gate e f) * rightBond (gate c d) * leftBond (gate a b) := by
  have action (M : Triple) :
      rightBond (gate a b) * (leftBond (gate c d) * (rightBond (gate e f) * M)) =
        leftBond (gate e f) * (rightBond (gate c d) * (leftBond (gate a b) * M)) := by
    ext s t
    obtain ⟨i, j, k, rfl⟩ : ∃ i j k, s = ![i, j, k] :=
      ⟨s 0, s 1, s 2, funext fun l => by fin_cases l <;> rfl⟩
    simp only [left_action, right_action]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num <;> grind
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

/-- The six-vertex matrix at spectral difference `s` with exchange scale `J`. The scalar
factor removes the identity term from its logarithmic derivative. -/
private def core (J Δ r s : ℂ) : Bond :=
  (1 - Δ * (2 * Complex.I * J * s) / 2) •
    gate (parallel Δ r (2 * Complex.I * J * s)) (flip r (2 * Complex.I * J * s))

private theorem core_braid {Δ r : ℂ} (hr : r ^ 2 = Δ ^ 2 - 1) (J u v w : ℂ) :
    rightBond (core J Δ r (u - v)) * leftBond (core J Δ r (u - w)) *
        rightBond (core J Δ r (v - w)) =
      leftBond (core J Δ r (v - w)) * rightBond (core J Δ r (u - w)) *
        leftBond (core J Δ r (u - v)) := by
  let x := 2 * Complex.I * J * (u - v)
  let y := 2 * Complex.I * J * (v - w)
  have add : 2 * Complex.I * J * (u - w) = x + y := by dsimp [x, y]; ring
  have h := gate_braid _ _ _ _ _ _ (parallel_add hr x y)
    (by simpa only [add_sub_cancel_right] using flip_sub Δ r (x + y) y)
    (by simpa only [add_sub_cancel_left] using flip_sub Δ r (x + y) x)
  simp only [core, add, leftBond, rightBond, Op.embed_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  exact congrArg₂ (fun (c : ℂ) (M : Triple) => c • M) (by ring) h

/-! ### The axial field commutes with the six-vertex matrix -/

private theorem pair_coordinates (s : Fin 2 → Fin 2) : ∃ i j, s = ![i, j] :=
  ⟨s 0, s 1, funext fun l => by fin_cases l <;> rfl⟩

/-- The field `m Z` on both sites of a bond is diagonal in the Z basis. -/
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

private theorem total_commute (m a b : ℂ) :
    Commute (Op.site (m • Pauli.Z.matrix) (0 : Fin 2) + Op.site (m • Pauli.Z.matrix) 1)
      (gate a b) := by
  rw [total_eq_diagonal, Commute, SemiconjBy]
  ext s t
  obtain ⟨i, j, rfl⟩ := pair_coordinates s
  obtain ⟨k, l, rfl⟩ := pair_coordinates t
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, gate_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [mul_comm]

/-! ### One-site factors move to the two ends of the braid -/

-- Move the exponentials to the two ends of the braid. X and Y are the same
-- one-site evolution on the first and second factors, respectively.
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

private theorem total_commute_left (b J Δ r s : ℂ) :
    Commute (Op.site (b • Pauli.Z.matrix) (0 : Fin 3) + Op.site (b • Pauli.Z.matrix) 1)
      (leftBond (core J Δ r s)) := by
  have q : Commute (Op.site (b • Pauli.Z.matrix) (0 : Fin 2) + Op.site (b • Pauli.Z.matrix) 1)
      (core J Δ r s) := (total_commute b _ _).smul_right _
  have e := congrArg (leftBond (d := 2)) q.eq
  simp only [leftBond, Op.embed_mul, Op.embed_add, NoHigherLocalCharges.XXX.embed_site] at e
  exact e

/-- The generator `i b Z` of the field evolution on the first site of a bond. -/
private def twist (b : ℂ) : Bond := Complex.I • Op.site (b • Pauli.Z.matrix) 0

/-- The six-vertex matrix dressed with the axial field, in the frame where the axis is Z. -/
private def solution (J Δ r b : ℂ) : Checked 2 :=
  fun p => exp (p.1 • twist b) * core J Δ r (p.1 - p.2) * exp (-p.2 • twist b)

private theorem solution_braid {Δ r : ℂ} (hr : r ^ 2 = Δ ^ 2 - 1) (J b u v w : ℂ) :
    Braid (solution J Δ r b) u v w := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := b • Pauli.Z.matrix
  let X := fun t : ℂ => exp (t • Complex.I • Op.site M (0 : Fin 3))
  let Y := fun t : ℂ => exp (t • Complex.I • Op.site M (1 : Fin 3))
  have xy (s t : ℂ) : Commute (X s) (Y t) :=
    ((((site_commute M).smul_left Complex.I).smul_right Complex.I).smul_left s |>.smul_right t).exp
  have inv (G : Triple) (t : ℂ) : exp (-t • G) * exp (t • G) = 1 := by
    erw [← exp_add_of_commute (((Commute.refl G).smul_left (-t)).smul_right t)]
    simp
  have left (s t : ℂ) : Commute (X t * Y t) (leftBond (core J Δ r s)) := by
    unfold X Y
    erw [← exp_add_of_commute ((((site_commute M).smul_left Complex.I).smul_right Complex.I
      |>.smul_left t).smul_right t), ← smul_add, ← smul_add]
    exact (((total_commute_left b J Δ r s).smul_left _).smul_left _).exp_left
  have right (s t : ℂ) : Commute (X t) (rightBond (core J Δ r s)) := by
    have q := NoHigherLocalCharges.XXX.commute_site_embed
      (Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)) M (core J Δ r s) (i := 0) (by decide)
    exact ((q.smul_left _).smul_left _).exp_left
  simp only [Braid, solution, twist, leftBond, rightBond, Op.embed_mul, embed_exp, Op.embed_smul,
    NoHigherLocalCharges.XXX.embed_site]
  exact dress X Y xy (fun s t => (((Commute.refl _).smul_left s).smul_right t).exp)
    (inv _) (inv _) _ _ _ _ _ _ (fun t => by rw [(xy t t).symm.eq]; exact left _ t)
    (left _) (left _) (right _) (right _) (right _) (core_braid hr J u v w) u v w

/-! ### Analyticity, regularity and the density on the diagonal -/

private theorem solution_analytic (J Δ r b : ℂ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (solution J Δ r b) p := by
  have d : AnalyticAt ℂ (fun q : ℂ × ℂ => 2 * Complex.I * J * (q.1 - q.2)) p :=
    analyticAt_const.mul (analyticAt_fst.sub analyticAt_snd)
  have hr : AnalyticAt ℂ (fun q : ℂ × ℂ => r * (2 * Complex.I * J * (q.1 - q.2))) p :=
    analyticAt_const.mul d
  have hb : AnalyticAt ℂ (fun q : ℂ × ℂ => flip r (2 * Complex.I * J * (q.1 - q.2))) p := by
    by_cases h : r = 0
    · simpa only [flip, h, ite_true] using d
    · simp only [flip, ite_eq_right h]
      exact (Complex.analyticAt_sinh.comp hr).div_const
  have ha : AnalyticAt ℂ
      (fun q : ℂ × ℂ => parallel Δ r (2 * Complex.I * J * (q.1 - q.2))) p :=
    (Complex.analyticAt_cosh.comp hr).add (analyticAt_const.mul hb)
  have hg : AnalyticAt ℂ (fun q : ℂ × ℂ => gate (parallel Δ r (2 * Complex.I * J * (q.1 - q.2)))
      (flip r (2 * Complex.I * J * (q.1 - q.2)))) p :=
    (analyticAt_const.add ((ha.sub analyticAt_const).div_const.smul analyticAt_const)).add
      (hb.div_const.smul analyticAt_const)
  have hc : AnalyticAt ℂ (fun q : ℂ × ℂ => core J Δ r (q.1 - q.2)) p :=
    (analyticAt_const.sub (analyticAt_const.mul d).div_const).smul hg
  have x : AnalyticAt ℂ (fun q : ℂ × ℂ => exp (q.1 • twist b)) p :=
    (exp_analytic _).comp (analyticAt_fst.smul analyticAt_const)
  have y : AnalyticAt ℂ (fun q : ℂ × ℂ => exp (-q.2 • twist b)) p :=
    (exp_analytic _).comp (analyticAt_snd.neg.smul analyticAt_const)
  exact (x.mul hc).mul y

private theorem core_zero (J Δ r : ℂ) : core J Δ r 0 = 1 := by
  simp [core, parallel, gate, flip_zero]

private theorem solution_regular (J Δ r b z : ℂ) : solution J Δ r b (z, z) = 1 := by
  simp only [solution, sub_self, core_zero, mul_one, neg_smul]
  erw [← exp_add_of_commute ((Commute.refl (z • twist b)).neg_right)]
  simp

/-- The six-vertex matrix has the XXZ bond as its logarithmic derivative. -/
private theorem core_deriv (J Δ r t : ℂ) :
    HasDerivAt (fun u : ℂ => core J Δ r (u - t)) (Complex.I • xxzBond J (J * Δ)) t := by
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
      ((hb.div_const 2).smul_const (pair .X + pair .Y))
  have hd := (HasDerivAt.const_sub (1 : ℂ) ((hx.const_mul Δ).div_const 2)).smul hg
  convert hd using 1
  · rfl
  · rfl
  simp only [h0, parallel, flip_zero, mul_zero, Complex.cosh_zero, add_zero, sub_self, zero_div,
    zero_smul, sub_zero, one_smul, xxzBond]
  match_scalars <;> ring

/-- On the diagonal the field evolution conjugates the exchange bond and leaves the field. -/
private theorem solution_density (J Δ r b : ℂ) (t : ℝ) :
    density (solution J Δ r b) t =
      exp ((t : ℂ) • twist b) * xxzBond J (J * Δ) * exp (-(t : ℂ) • twist b) +
        Op.site (b • Pauli.Z.matrix) 0 := by
  let G := twist b
  have d := ((hasDerivAt_exp_smul_const' G (t : ℂ)).mul (core_deriv J Δ r t)).mul_const
    (exp (-(t : ℂ) • G))
  have inv : exp ((t : ℂ) • G) * exp (-(t : ℂ) • G) = 1 := by
    simpa [solution, core_zero] using solution_regular J Δ r b t
  unfold density
  erw [d.deriv]
  simp only [sub_self, core_zero, mul_one, add_mul, mul_assoc G]
  erw [inv, mul_one]
  simp only [G, twist, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul, add_comm]
  rfl

/-! ### The frame of the simple axis -/

private theorem axis_field (J K b : ℝ) :
    axisMatrix (axisParameters J K b).b = (b : ℂ) • Pauli.Z.matrix := by
  simp [axisMatrix, axisParameters, Fin.sum_univ_three, axis]

private theorem site_isHermitian (v : Fin 3 → ℝ) :
    (Op.site (axisMatrix v) (0 : Fin 2)).IsHermitian := by
  rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp [(axisMatrix_isHermitian v).eq]

/-- In the frame of the axis the density is the rotated exchange bond plus the field. -/
private theorem axis_density {J K b : ℝ} (hJ : J ≠ 0) (r : ℂ) (t : ℝ) :
    density (solution J ((K / J : ℝ) : ℂ) r b) t =
      exp ((t : ℂ) • twist b) * bondDensity (axisParameters J K b) *
        exp (-(t : ℂ) • twist b) + Op.site (axisMatrix (axisParameters J K b).b) 0 := by
  have ratio : (J : ℂ) * ((K / J : ℝ) : ℂ) = K := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ K hJ]
  rw [solution_density, ratio, bondDensity_eq_xxzBond (axisParameters J K b) J K rfl, axis_field]

private theorem axis_hermitian {J K b : ℝ} (hJ : J ≠ 0) (r : ℂ) (t : ℝ) :
    (density (solution J ((K / J : ℝ) : ℂ) r b) t).IsHermitian := by
  rw [axis_density hJ]
  apply Matrix.IsHermitian.add _ (site_isHermitian _)
  have e : exp (-(t : ℂ) • twist b) = (exp ((t : ℂ) • twist b)).conjTranspose := by
    have h := site_isHermitian (axisParameters J K b).b
    rw [axis_field] at h
    rw [← Matrix.exp_conjTranspose, twist, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      h.eq]
    simp
  rw [e]
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (bondDensity_isHermitian _).eq, mul_assoc]

private theorem axis_anchor {J K b : ℝ} (hJ : J ≠ 0) (r : ℂ) :
    density (solution J ((K / J : ℝ) : ℂ) r b) 0 = fieldBondDensity (axisParameters J K b) := by
  rw [axis_density hJ]
  simp [fieldBondDensity]

variable {S : Matrix (Fin 2) (Fin 2) ℂ}

private theorem conj_isHermitian (herm : S.IsHermitian) {A : Bond} (hA : A.IsHermitian) :
    (conj S S A).IsHermitian := by
  have T : (Op.tensor fun _ : Fin 2 => S).conjTranspose = Op.tensor fun _ => S := by
    rw [Op.tensor_conjTranspose]
    simp only [herm.eq]
  rw [Matrix.IsHermitian, conj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, T, hA.eq,
    Matrix.mul_assoc]

/-- The density of a conjugated witness is the conjugated density. -/
private theorem density_conj (S : Matrix (Fin 2) (Fin 2) ℂ) {C : Checked 2} (t : ℝ)
    (hC : AnalyticAt ℂ C ((t : ℂ), (t : ℂ))) :
    density (fun z => conj S S (C z)) t = conj S S (density C t) := by
  have inner : DifferentiableAt ℂ (fun u : ℂ => (u, (t : ℂ))) (t : ℂ) :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have diff : DifferentiableAt ℂ (fun u : ℂ => C (u, (t : ℂ))) (t : ℂ) :=
    DifferentiableAt.comp (f := fun u : ℂ => (u, (t : ℂ))) (t : ℂ) hC.differentiableAt inner
  have d := (diff.hasDerivAt.const_mul (Op.tensor fun _ : Fin 2 => S)).mul_const
    (Op.tensor fun _ : Fin 2 => S)
  unfold density
  erw [d.deriv]
  rw [conj, Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- A bond density of the chain in the axis frame rotates to one of the original chain. -/
private theorem isBondDensity_conj {p q : Parameters} (herm : S.IsHermitian) (unit : S * S = 1)
    (frame : ∀ N, conj S S (hamiltonian .periodic p N) = hamiltonian .periodic q N)
    {h : Bond} (hq : IsBondDensity (periodic.family q) h) :
    IsBondDensity (periodic.family p) (conj S S h) := by
  refine ⟨conj_isHermitian herm hq.1, fun N hN h₂ => ?_⟩
  have e : Chain.translationSum .periodic h₂ h = hamiltonian .periodic q N := hq.2 N hN h₂
  change Chain.translationSum .periodic h₂ (conj S S h) = hamiltonian .periodic p N
  rw [← conj_conj unit (hamiltonian .periodic p N), frame N, ← e]
  simp only [Chain.translationSum, conj_sum, conj_embed unit]

/-! ### The witness in the original frame -/

/-- The dressed six-vertex matrix, rotated from the Z axis back to the simple axis. -/
private def witness (S : Matrix (Fin 2) (Fin 2) ℂ) (J Δ r b : ℂ) : Checked 2 :=
  fun z => conj S S (solution J Δ r b z)

private theorem witness_analytic (S : Matrix (Fin 2) (Fin 2) ℂ) (J Δ r b : ℂ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (witness S J Δ r b) p :=
  (analyticAt_const.mul (solution_analytic J Δ r b p)).mul analyticAt_const

private theorem witness_regular (unit : S * S = 1) (J Δ r b z : ℂ) :
    witness S J Δ r b (z, z) = 1 := by
  rw [witness, solution_regular]
  exact conj_one unit

private theorem witness_braid (unit : S * S = 1) {Δ r : ℂ} (hr : r ^ 2 = Δ ^ 2 - 1)
    (J b u v w : ℂ) : Braid (witness S J Δ r b) u v w := by
  have lb (A : Bond) : leftBond (conj S S A) = conj S S (leftBond A) :=
    (conj_embed unit _ A).symm
  have rb (A : Bond) : rightBond (conj S S A) = conj S S (rightBond A) :=
    (conj_embed unit _ A).symm
  have h := solution_braid hr J b u v w
  unfold Braid at h ⊢
  simp only [witness, lb, rb, ← conj_mul unit]
  exact congrArg (conj S S) h

private theorem witness_hermitian (herm : S.IsHermitian) {J K b : ℝ} (hJ : J ≠ 0) (r : ℂ)
    (t : ℝ) : (density (witness S J ((K / J : ℝ) : ℂ) r b) t).IsHermitian := by
  unfold witness
  rw [density_conj S t (solution_analytic _ _ _ _ _)]
  exact conj_isHermitian herm (axis_hermitian hJ r t)

private theorem witness_anchor (S : Matrix (Fin 2) (Fin 2) ℂ) {J K b : ℝ} (hJ : J ≠ 0) (r : ℂ) :
    density (witness S J ((K / J : ℝ) : ℂ) r b) 0 =
      conj S S (fieldBondDensity (axisParameters J K b)) := by
  unfold witness
  rw [density_conj S 0 (solution_analytic _ _ _ _ _), axis_anchor hJ]

end XXZAxialField

open XXZAxialField in
/-- The XXZ chain with a field along its simple axis admits a regular six-vertex solution
dressed with the field evolution. -/
public theorem periodicXXZAxialField :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.xxzAxialField where
  nonempty := GeneralizedReshetikhinCondition.periodicXXZAxialField.nonempty
  applicable p _ :=
    ⟨⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      fieldBondDensity p, fieldBondDensity_isBondDensity p⟩, fun h => False.elim (by
        change 2 ≤ 1 at h
        omega)⟩
  satisfies (p : Parameters) hp := by
    obtain ⟨a, c, u, ha, -, hac, unit, shape⟩ := (uniaxial_iff p).mp ⟨hp.1, hp.2.1, hp.2.2.1⟩
    obtain ⟨b, field⟩ := (fieldOnSimpleAxis_iff_multiple p unit hac shape).mp hp.2.2.2
    obtain ⟨S, herm, invol, rot⟩ := exists_axial_unitary u unit
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((((c / a : ℝ) : ℂ)) ^ 2 - 1)
      (by decide : 0 < 2)
    have bond : IsBondDensity (periodic.family p)
        (conj S S (fieldBondDensity (axisParameters a c b))) :=
      isBondDensity_conj herm invol
        (fun N => hamiltonian_in_axial_frame p a c b u shape field S invol rot .periodic N)
        (fieldBondDensity_isBondDensity _)
    refine ⟨1, one_pos, witness S a ((c / a : ℝ) : ℂ) r b, fun z _ => witness_analytic _ _ _ _ _ z,
      fun z _ => witness_regular invol _ _ _ _ z,
      fun x _ y _ w _ => witness_braid invol hr a b x y w,
      fun t _ => witness_hermitian herm ha r t, ?_, ?_⟩
    · erw [witness_anchor S ha r]
      exact bond
    · obtain ⟨h, hd, hn⟩ :=
        (GeneralizedReshetikhinCondition.periodicXXZAxialField.applicable p hp).2.2.2
      change GeneralizedReshetikhinCondition.strictPart
        (density (witness S a ((c / a : ℝ) : ℂ) r b) 0) ≠ 0
      erw [witness_anchor S ha r, strictPart_eq_bondDensity p bond,
        ← strictPart_eq_bondDensity p hd]
      exact hn

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix
