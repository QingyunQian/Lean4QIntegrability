module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.Periodic.ChiralPlanarNormalField
public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.Periodic.IsingTransverse
public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.Periodic.XyNormalField
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.ZeroCorrection
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralPlanarNormalField.Frame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Frame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYNormalField.Frame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.OrientedFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.StrictPart
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.FreeFermion8vB
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.Common
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.IsingGeneralized
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! `RegularTwoParameterRMatrix` holds on the three periodic free-fermion normal-field
subdomains of `SpinHalfNearestNeighbor`: `isingTransverse`, `xyNormalField`, and
`chiralPlanarNormalField`.

Each subdomain admits an oriented orthonormal spin frame whose third axis is the field
direction (and a common left/right null axis of `J`), reducing the Hamiltonian to the
canonical planar form `planarCanon Jp γ D h` via an explicit 2D rotation diagonalizing
the symmetric part of the planar block. Pulling back the universal zero-singularity
eight-vertex B witness from `FreeFermion8vB` completes all three proofs uniformly. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond IsBondDensity)
open NoHigherLocalCharges.IsingMixed
  (spin conj conj_one conj_add conj_smul conj_mul conj_sum conj_embed conj_site conj_tensor)
open NoHigherLocalCharges.SpinFrame (coordinates axes_and_bond_in_frame unit_direction)
open ReshetikhinFamily (fieldBondDensity fieldBondDensity_isBondDensity axisMatrix_isHermitian)
open FreeFermion8vB (Bond planarJ planarCanon periodicPlanarCanon_satisfies)
open scoped Matrix.Norms.Operator

noncomputable section

namespace FreeFermionNormalField

/-! ### Pulling back along an oriented spin frame -/

private theorem inverse_adjoint {O : Matrix (Fin 3) (Fin 3) ℝ}
    {S T : Matrix (Fin 2) (Fin 2) ℂ} (inv : T * S = 1)
    (back : ∀ a, T * (axis a).matrix * S = spin (O.col a)) {N : ℕ} (Q : Op (Fin 2) (Fin N)) :
    (conj T S Q).conjTranspose = conj T S Q.conjTranspose := by
  have spin_herm (v : Fin 3 → ℝ) : (spin v).IsHermitian := by
    have : spin v = ReshetikhinFamily.axisMatrix v := rfl
    rw [this]; exact axisMatrix_isHermitian v
  have axes (w : Pauli) : (T * w.matrix * S).IsHermitian := by
    cases w with
    | I => simp [Pauli.matrix, inv]
    | X => exact (back 0).symm ▸ spin_herm (O.col 0)
    | Y => exact (back 1).symm ▸ spin_herm (O.col 1)
    | Z => exact (back 2).symm ▸ spin_herm (O.col 2)
  have hQ : Q ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix N)) := by
    rw [PauliWord.span_all]; exact Submodule.mem_top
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

private theorem conj_inv_self {S T : Matrix (Fin 2) (Fin 2) ℂ} (invTS : T * S = 1)
    (A : Bond) : conj T S (conj S T A) = A := by
  have hT1 : Op.tensor (fun _ : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    ext s s'
    simp only [Op.tensor_apply, Matrix.one_apply, funext_iff, Fin.forall_fin_succ,
      Fin.isValue, Fin.prod_univ_two]
    by_cases h0 : s 0 = s' 0 <;> by_cases h1 : s 1 = s' 1 <;> simp [h0, h1]
  simp only [conj, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Op.tensor fun _ : Fin 2 => T), Op.tensor_mul, invTS, hT1, one_mul, mul_one]

private def conjChecked (T S : Matrix (Fin 2) (Fin 2) ℂ) (C : Checked 2) : Checked 2 :=
  fun z => conj T S (C z)

private theorem density_conjChecked (T S : Matrix (Fin 2) (Fin 2) ℂ) {C : Checked 2} (τ : ℝ)
    (hC : AnalyticAt ℂ C (τ, τ)) :
    density (conjChecked T S C) τ = conj T S (density C τ) := by
  have diff : DifferentiableAt ℂ (fun u : ℂ => C (u, (τ : ℂ))) τ :=
    DifferentiableAt.comp (g := C) (f := fun u : ℂ => (u, (τ : ℂ))) (τ : ℂ)
      (AnalyticAt.differentiableAt hC)
      (differentiableAt_id.prodMk (differentiableAt_const (τ : ℂ)))
  have d := (diff.hasDerivAt.const_mul (Op.tensor fun _ : Fin 2 => T)).mul_const
    (Op.tensor fun _ : Fin 2 => S)
  unfold density conjChecked
  erw [d.deriv]
  exact (conj_smul (-Complex.I) _).symm

private theorem satisfies_of_oriented_frame {p : Parameters} {O : Matrix (Fin 3) (Fin 3) ℝ}
    (orth : O.transpose * O = 1) (orient : O.col 1 = crossProduct (O.col 2) (O.col 0))
    {Jp γ D h : ℝ} (hcoord : coordinates p O = planarCanon Jp γ D h)
    (hne : Jp ≠ 0 ∨ γ ≠ 0 ∨ D ≠ 0) :
    RegularTwoParameterRMatrix.Satisfies (SpinHalfNearestNeighbor.periodic.family p) := by
  let q := planarCanon Jp γ D h
  obtain ⟨S, T, invST, axes, bonds⟩ := axes_and_bond_in_frame O orth orient
  have invTS : T * S = 1 := mul_eq_one_comm.mp invST
  have back (a : Fin 3) : T * (axis a).matrix * S = spin (O.col a) := by
    rw [← axes a]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc T S, invTS, one_mul, mul_one]
  have hbond_back : conj T S (bondDensity q) = bondDensity p := by
    rw [show q = coordinates p O from hcoord.symm, ← bonds p]
    exact conj_inv_self invTS _
  have hfield_back : T * spin q.b * S = spin p.b := by
    have hq_b : q.b = O.transpose.mulVec p.b := by
      have := congrArg Parameters.b hcoord
      simpa [coordinates, q] using this.symm
    have hfwd : S * spin p.b * T = spin q.b := by
      rw [hq_b]
      have hrows (i : Fin 3) : S * (axis i).matrix * T = ∑ a, (O i a : ℂ) • (axis a).matrix := by
        have hback : (∑ a, (O i a : ℂ) • spin (O.col a)) = (axis i).matrix := by
          calc
            _ = ∑ t, (((O * O.transpose) i t : ℝ) : ℂ) • (axis t).matrix := by
              simp only [spin, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply,
                Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul,
                Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
            _ = _ := by
              rw [mul_eq_one_comm.mp orth, Finset.sum_eq_single i]
              · simp
              · intro j _ ne; simp [ne.symm]
              · simp
        conv_lhs => rw [← hback]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, axes]
      simp only [spin, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hrows,
        Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [mul_comm (p.b b : ℂ)]
    rw [← hfwd]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc T S, invTS, one_mul, mul_one]
  have hframe (N : ℕ) : conj T S (hamiltonian .periodic q N) = hamiltonian .periodic p N := by
    simp only [hamiltonian, NoHigherLocalCharges.IsingMixed.field_eq, conj_add, conj_sum,
      conj_site invTS, hfield_back]
    split
    · simp only [Chain.translationSum, conj_sum, conj_embed invTS]
      exact congrArg (· + _) (Finset.sum_congr rfl fun j _ =>
        congrArg (Op.embed (Chain.shift j _)) hbond_back)
    · simp [conj]
  obtain ⟨ρ, hρ, C, han, hreg, hbr, hherm, hbond, hstrict⟩ :=
    periodicPlanarCanon_satisfies Jp γ D h hne
  have hbond' : IsBondDensity (SpinHalfNearestNeighbor.periodic.family p) (conj T S (density C 0)) := by
    refine ⟨(inverse_adjoint invTS back (density C 0)).trans
      (congrArg (conj T S) hbond.1.eq), fun N hN h₂ => ?_⟩
    have e : Chain.translationSum .periodic h₂ (density C 0) = hamiltonian .periodic q N :=
      hbond.2 N hN h₂
    change Chain.translationSum .periodic h₂ (conj T S (density C 0)) = hamiltonian .periodic p N
    rw [← hframe N, ← e, Chain.translationSum, Chain.translationSum]
    erw [conj_sum]
    exact Finset.sum_congr rfl fun j _ => (conj_embed invTS _ _).symm
  have hC0_an : AnalyticAt ℂ C ((0 : ℂ), (0 : ℂ)) :=
    han (0, 0) ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hρ⟩
  let Lconj : Bond →ₗ[ℂ] Bond :=
    { toFun := conj T S
      map_add' := fun x y => conj_add x y
      map_smul' := fun c A => conj_smul c A }
  refine ⟨ρ, hρ, conjChecked T S C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨u, v⟩ ⟨hu, hv⟩
    exact (Lconj.toContinuousLinearMap.analyticAt _).comp (han (u, v) ⟨hu, hv⟩)
  · intro z hz
    dsimp only [conjChecked]
    rw [hreg z hz]
    exact conj_one invTS
  · intro u hu v hv w hw
    have lb (A : Bond) : leftBond (conj T S A) = conj T S (leftBond A) :=
      (conj_embed invTS _ A).symm
    have rb (A : Bond) : rightBond (conj T S A) = conj T S (rightBond A) :=
      (conj_embed invTS _ A).symm
    have hbr_step (A B D : Bond) (h : rightBond A * leftBond B * rightBond D =
        leftBond D * rightBond B * leftBond A) :
        rightBond (conj T S A) * leftBond (conj T S B) * rightBond (conj T S D) =
          leftBond (conj T S D) * rightBond (conj T S B) * leftBond (conj T S A) := by
      rw [lb, rb, lb, rb, lb, rb, ← conj_mul invTS, ← conj_mul invTS,
        ← conj_mul invTS, ← conj_mul invTS, h]
    exact hbr_step (C (u, v)) (C (u, w)) (C (v, w)) (hbr u hu v hv w hw)
  · intro τ hτ
    have hτb : (τ : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hτ
    erw [density_conjChecked T S τ (han (τ, τ) ⟨hτb, hτb⟩)]
    exact (inverse_adjoint invTS back (density C τ)).trans (congrArg (conj T S) (hherm τ hτ).eq)
  · erw [density_conjChecked T S 0 hC0_an]
    exact hbond'
  · change GeneralizedReshetikhinCondition.strictPart (density (conjChecked T S C) 0) ≠ 0
    erw [density_conjChecked T S 0 hC0_an]
    rw [NotApplicable.strictPart_eq_bondDensity p hbond']
    intro hb0
    have hq0 : bondDensity q = 0 := by
      rw [← conj_inv_self invST (bondDensity q),
        show conj T S (bondDensity q) = bondDensity p from hbond_back, hb0]
      simp [conj]
    apply hstrict
    exact (NotApplicable.strictPart_eq_bondDensity q hbond).trans hq0

/-! ### Explicit 2D rotation bringing any planar block to canonical form -/

private theorem diagonalize_planar_block (m00 m01 m10 m11 : ℝ) :
    ∃ (c s Jp γ D : ℝ), c ^ 2 + s ^ 2 = 1 ∧
      let R : Matrix (Fin 3) (Fin 3) ℝ := !![c, -s, 0; s, c, 0; 0, 0, 1]
      R.transpose * !![m00, m01, 0; m10, m11, 0; 0, 0, 0] * R = planarJ Jp γ D ∧
      (m00 ≠ 0 ∨ m01 ≠ 0 ∨ m10 ≠ 0 ∨ m11 ≠ 0 → Jp ≠ 0 ∨ γ ≠ 0 ∨ D ≠ 0) := by
  let a : ℝ := m00 - m11
  let b : ℝ := m01 + m10
  let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  let Jp : ℝ := (m00 + m11) / 2
  let γ : ℝ := r / 2
  let D : ℝ := (m01 - m10) / 2
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hrot : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      (c ^ 2 - s ^ 2) * a + 2 * c * s * b = r ∧
      (c ^ 2 - s ^ 2) * b - 2 * c * s * a = 0 := by
    by_cases hr0 : r = 0
    · have ha0 : a = 0 := by nlinarith [hr_sq, sq_nonneg a, sq_nonneg b]
      have hb0 : b = 0 := by nlinarith [hr_sq, sq_nonneg a, sq_nonneg b]
      exact ⟨1, 0, by norm_num, by simp [ha0, hr0], by simp [hb0]⟩
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      have ha_le : |a| ≤ r := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
      have h1pa : 0 ≤ (1 + a / r) / 2 := by
        have := (abs_le.mp ha_le).1
        have : -1 ≤ a / r := (le_div_iff₀ hr_pos).mpr (by linarith)
        linarith
      have h1ma : 0 ≤ (1 - a / r) / 2 := by
        have := (abs_le.mp ha_le).2
        have : a / r ≤ 1 := (div_le_iff₀ hr_pos).mpr (by linarith)
        linarith
      let c := Real.sqrt ((1 + a / r) / 2)
      let σ : ℝ := if 0 ≤ b then 1 else -1
      let s := σ * Real.sqrt ((1 - a / r) / 2)
      have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
      have hσ_b : σ * |b| = b := by
        dsimp [σ]
        by_cases hb : 0 ≤ b
        · simp [hb, abs_of_nonneg hb]
        · push Not at hb; simp [not_le.mpr hb, abs_of_neg hb]
      have hc2 : c ^ 2 = (1 + a / r) / 2 := Real.sq_sqrt h1pa
      have hs2 : s ^ 2 = (1 - a / r) / 2 := by
        dsimp [s]; rw [mul_pow, hσ_sq, one_mul, Real.sq_sqrt h1ma]
      have h2cs : 2 * c * s = b / r := by
        dsimp [c, s]
        rw [show 2 * Real.sqrt ((1 + a / r) / 2) * (σ * Real.sqrt ((1 - a / r) / 2)) =
            σ * (2 * Real.sqrt ((1 + a / r) / 2 * ((1 - a / r) / 2))) by
          rw [Real.sqrt_mul h1pa]; ring]
        have hprod : (1 + a / r) / 2 * ((1 - a / r) / 2) = (b / (2 * r)) ^ 2 := by
          have hr2 : r ^ 2 = (m00 - m11) ^ 2 + (m01 + m10) ^ 2 := hr_sq
          field_simp [hr0]; linear_combination hr2
        rw [hprod, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * r)]
        have : σ * (2 * (|b| / (2 * r))) = (σ * |b|) / r := by ring
        rw [this, hσ_b]
      refine ⟨c, s, by linarith, ?_, ?_⟩
      · have hr2 : r ^ 2 = (m00 - m11) ^ 2 + (m01 + m10) ^ 2 := hr_sq
        rw [show c ^ 2 - s ^ 2 = a / r by linarith, h2cs]
        field_simp [hr0]; linear_combination -hr2
      · rw [show c ^ 2 - s ^ 2 = a / r by linarith, h2cs]
        field_simp [hr0]; ring
  obtain ⟨c, s, hcs, h1, h2⟩ := hrot
  refine ⟨c, s, Jp, γ, D, hcs, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, planarJ]
    · linear_combination Jp * hcs + h1 / 2
    · linear_combination D * hcs + h2 / 2
    · linear_combination -D * hcs + h2 / 2
    · linear_combination Jp * hcs - h1 / 2
  · intro hne
    by_contra! hz
    rcases hz with ⟨hJp, hγ, hD⟩
    have hr0 : r = 0 := by linarith [show γ = r / 2 from rfl]
    have ha0 : a = 0 := by nlinarith [hr_sq, sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [hr_sq, sq_nonneg a, sq_nonneg b]
    rcases hne with h0 | h0 | h0 | h0
    · exact h0 (by linarith [show Jp = (m00 + m11) / 2 from rfl, show a = m00 - m11 from rfl])
    · exact h0 (by linarith [show D = (m01 - m10) / 2 from rfl, show b = m01 + m10 from rfl])
    · exact h0 (by linarith [show D = (m01 - m10) / 2 from rfl, show b = m01 + m10 from rfl])
    · exact h0 (by linarith [show Jp = (m00 + m11) / 2 from rfl, show a = m00 - m11 from rfl])

private theorem satisfies_of_normal_axis {p : Parameters} (n : Fin 3 → ℝ) (t : ℝ)
    (hn : n ≠ 0) (jn : p.J.mulVec n = 0) (jtn : p.J.transpose.mulVec n = 0)
    (hb : p.b = t • n) (hJ_ne : p.J ≠ 0) :
    RegularTwoParameterRMatrix.Satisfies (SpinHalfNearestNeighbor.periodic.family p) := by
  obtain ⟨z, r, hr, nz, zz⟩ := unit_direction n hn
  have perp : ∃ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ z = 0 := by
    by_cases h0 : z 0 = 0
    · exact ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three],
        by simp [dotProduct, Fin.sum_univ_three, h0]⟩
    · let w : Fin 3 → ℝ := ![-z 1, z 0, 0]
      have hw : w ≠ 0 := fun e => h0 (congrFun e 1)
      have wz : w ⬝ᵥ z = 0 := by simp [w, dotProduct, Fin.sum_univ_three, mul_comm]
      obtain ⟨x, r', hr', wx, xx⟩ := unit_direction w hw
      rw [wx, smul_dotProduct, smul_eq_mul] at wz
      exact ⟨x, xx, (mul_eq_zero.mp wz).resolve_left hr'.ne'⟩
  obtain ⟨x, xx, xz⟩ := perp
  let y := crossProduct z x
  have zx : z ⬝ᵥ x = 0 := by rwa [dotProduct_comm]
  have zy : z ⬝ᵥ y = 0 := dot_self_cross _ _
  have xy : x ⬝ᵥ y = 0 := dot_cross_self _ _
  have yz : y ⬝ᵥ z = 0 := by rwa [dotProduct_comm]
  have yx : y ⬝ᵥ x = 0 := by rwa [dotProduct_comm]
  have yy : y ⬝ᵥ y = 1 := by simp [y, cross_dot_cross, zz, xx, zx, xz]
  let rows : Matrix (Fin 3) (Fin 3) ℝ := ![x, y, z]
  let O₀ := rows.transpose
  have orth₀ : O₀.transpose * O₀ = 1 := by
    ext i j
    change rows i ⬝ᵥ rows j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    fin_cases i <;> fin_cases j <;> simp [rows, xx, xy, xz, yx, yy, yz, zx, zy, zz]
  have hand₀ : O₀.col 1 = crossProduct (O₀.col 2) (O₀.col 0) := rfl
  let q₀ := coordinates p O₀
  have jz : p.J.mulVec (O₀.col 2) = 0 := by
    change p.J.mulVec z = 0
    rw [nz, Matrix.mulVec_smul] at jn
    exact (smul_eq_zero.mp jn).resolve_left hr.ne'
  have jtz : p.J.transpose.mulVec (O₀.col 2) = 0 := by
    change p.J.transpose.mulVec z = 0
    rw [nz, Matrix.mulVec_smul] at jtn
    exact (smul_eq_zero.mp jtn).resolve_left hr.ne'
  have entry (i j : Fin 3) : q₀.J i j = O₀.col i ⬝ᵥ p.J.mulVec (O₀.col j) := by
    change (O₀.transpose * p.J * O₀) i j = _
    rw [Matrix.mul_assoc]; rfl
  have row2 (i : Fin 3) : q₀.J 2 i = 0 := by
    rw [entry, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, jtz, zero_dotProduct]
  have col2 (i : Fin 3) : q₀.J i 2 = 0 := by simp [entry, jz]
  have hq0J : q₀.J = !![q₀.J 0 0, q₀.J 0 1, 0; q₀.J 1 0, q₀.J 1 1, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [row2, col2]
  have hq0b : q₀.b = ![0, 0, t * r] := by
    funext i
    change O₀.col i ⬝ᵥ p.b = _
    rw [hb, nz, smul_smul, dotProduct_smul]
    have dots : O₀.col i ⬝ᵥ O₀.col 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 :=
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i 2) orth₀
    rw [show z = O₀.col 2 from rfl, dots]
    fin_cases i <;> norm_num [Matrix.one_apply]
  have hne_entries : q₀.J 0 0 ≠ 0 ∨ q₀.J 0 1 ≠ 0 ∨ q₀.J 1 0 ≠ 0 ∨ q₀.J 1 1 ≠ 0 := by
    by_contra! h0
    have hq0_zero : q₀.J = 0 := by
      rw [hq0J, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hp_zero : p.J = 0 := by
      have hmul : O₀ * q₀.J * O₀.transpose = p.J := by
        change O₀ * (O₀.transpose * p.J * O₀) * O₀.transpose = p.J
        rw [show O₀ * (O₀.transpose * p.J * O₀) * O₀.transpose =
            (O₀ * O₀.transpose) * p.J * (O₀ * O₀.transpose) by simp only [Matrix.mul_assoc],
          mul_eq_one_comm.mp orth₀, Matrix.one_mul, Matrix.mul_one]
      rw [← hmul, hq0_zero, Matrix.mul_zero, Matrix.zero_mul]
    exact hJ_ne hp_zero
  obtain ⟨c, s, Jp, γ, D, hcs, hdiag, hne⟩ :=
    diagonalize_planar_block (q₀.J 0 0) (q₀.J 0 1) (q₀.J 1 0) (q₀.J 1 1)
  let R : Matrix (Fin 3) (Fin 3) ℝ := !![c, -s, 0; s, c, 0; 0, 0, 1]
  have hR_orth : R.transpose * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_three] <;>
      linarith
  let O := O₀ * R
  have orth : O.transpose * O = 1 := by
    change (O₀ * R).transpose * (O₀ * R) = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O₀.transpose O₀, orth₀,
      Matrix.one_mul, hR_orth]
  have hand : O.col 1 = crossProduct (O.col 2) (O.col 0) := by
    have hc0 : O.col 0 = c • O₀.col 0 + s • O₀.col 1 := by
      funext k; simp [O, R, Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
    have hc1 : O.col 1 = (-s) • O₀.col 0 + c • O₀.col 1 := by
      funext k; simp [O, R, Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
    have hc2 : O.col 2 = O₀.col 2 := by
      funext k; simp [O, R, Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_three]
    have h20 : crossProduct (O₀.col 2) (O₀.col 0) = O₀.col 1 := hand₀.symm
    have h21 : crossProduct (O₀.col 2) (O₀.col 1) = -O₀.col 0 := by
      have hzz : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three, sq] using zz
      have hxz : x 0 * z 0 + x 1 * z 1 + x 2 * z 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using xz
      rw [← h20]
      change crossProduct z (crossProduct z x) = -x
      funext k
      fin_cases k <;> simp [crossProduct]
      · linear_combination -x 0 * hzz + z 0 * hxz
      · linear_combination -x 1 * hzz + z 1 * hxz
      · linear_combination -x 2 * hzz + z 2 * hxz
    rw [hc0, hc1, hc2, map_add, map_smul, map_smul, h20, h21]
    funext k; simp; ring
  have hcoord : coordinates p O = planarCanon Jp γ D (t * r) := by
    have hJeq : O.transpose * p.J * O = planarJ Jp γ D := by
      calc
        O.transpose * p.J * O = R.transpose * q₀.J * R := by
          simp only [O, q₀, coordinates, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = planarJ Jp γ D := by rw [hq0J]; exact hdiag
    have hbeq : O.transpose.mulVec p.b = ![0, 0, t * r] := by
      have : O.transpose.mulVec p.b = R.transpose.mulVec q₀.b := by
        simp [O, q₀, coordinates, Matrix.transpose_mul, Matrix.mulVec_mulVec]
      rw [this, hq0b]
      funext i; fin_cases i <;> simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact congrArg₂ Parameters.mk hJeq hbeq
  exact satisfies_of_oriented_frame orth hand hcoord (hne hne_entries)

private theorem applicable (p : Parameters) : Applicable (SpinHalfNearestNeighbor.periodic.family p) :=
  ⟨⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
    fieldBondDensity p, fieldBondDensity_isBondDensity p⟩, fun h => False.elim (by
      change 2 ≤ 1 at h
      omega)⟩

end FreeFermionNormalField

open FreeFermionNormalField in
/-- `RegularTwoParameterRMatrix` holds on the periodic transverse-field Ising chain. -/
public theorem periodicIsingTransverse :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.isingTransverse where
  nonempty := ReshetikhinFamily.periodicIsingTransverseGeneralizedReshetikhin.nonempty
  applicable p _ := applicable p
  satisfies p hp := by
    obtain ⟨d, v, hd, vv, bb, orth, hJ⟩ :=
      LocalConservedQuantityHierarchy.IsingTransverse.isingTransverse_decompose hp
    have hb_ne : p.b ≠ 0 := hp.2.2.2
    have hJ_ne : p.J ≠ 0 := by
      intro hz
      have h := hp.2.1; rw [hz, Matrix.rank_zero] at h; omega
    have jn : p.J.mulVec p.b = 0 := by
      funext k
      simp only [Matrix.mulVec, dotProduct, hJ, Pi.zero_apply]
      calc
        ∑ l, v k * v l / d * p.b l = (v k / d) * (v ⬝ᵥ p.b) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
        _ = 0 := by rw [orth, mul_zero]
    have jtn : p.J.transpose.mulVec p.b = 0 := by rwa [hp.1]
    exact satisfies_of_normal_axis p.b 1 hb_ne jn jtn (by simp) hJ_ne

open FreeFermionNormalField in
/-- `RegularTwoParameterRMatrix` holds on the periodic XY chain with a normal field. -/
public theorem periodicXYNormalField :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.xyNormalField where
  nonempty := GeneralizedReshetikhinCondition.periodicXYNormalField.nonempty
  applicable p _ := applicable p
  satisfies p hp := by
    have hJ_ne : p.J ≠ 0 := by
      intro hz
      have h := hp.2.1; rw [hz, Matrix.rank_zero] at h; omega
    by_cases hb0 : p.b = 0
    · -- Any null vector of symmetric rank-2 `J` works as normal axis with `t = 0`.
      have hdet : p.J.det = 0 := by
        by_contra hn
        have := rank_three_iff_det_ne_zero.mpr hn
        have := hp.2.1; omega
      let herm : p.J.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hp.1
      obtain ⟨i, hi⟩ : ∃ i, herm.eigenvalues i = 0 := by
        rw [herm.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff] at hdet
        simpa using hdet
      let n := herm.eigenvectorUnitary.val.col i
      have hn : n ≠ 0 := by
        intro hz
        have h1 : n ⬝ᵥ n = 1 := by
          have e := congrFun (congrFun (Unitary.coe_star_mul_self herm.eigenvectorUnitary) i) i
          simpa [n, dotProduct, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_apply, Unitary.coe_star, Matrix.col] using e
        rw [hz, zero_dotProduct] at h1; norm_num at h1
      have jn : p.J.mulVec n = 0 := by
        simpa [n, hi] using herm.mulVec_eigenvectorBasis i
      have jtn : p.J.transpose.mulVec n = 0 := by rwa [hp.1]
      exact satisfies_of_normal_axis n 0 hn jn jtn (by simp [hb0]) hJ_ne
    · have jn : p.J.mulVec p.b = 0 := hp.2.2
      have jtn : p.J.transpose.mulVec p.b = 0 := by rwa [hp.1]
      exact satisfies_of_normal_axis p.b 1 hb0 jn jtn (by simp) hJ_ne

open FreeFermionNormalField in
/-- `RegularTwoParameterRMatrix` holds on the periodic chiral planar chain with a normal field. -/
public theorem periodicChiralPlanarNormalField :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.chiralPlanarNormalField where
  nonempty := by
    refine ⟨⟨!![0, 0, 0; 0, 0, 1; 0, 0, 0], 0⟩, ?_, ![1, 0, 0], ?_, ?_, ?_, 0, by simp⟩
    · intro sym
      have e := sym.apply 1 2
      norm_num at e
    · intro h
      have := congrFun h 0
      norm_num at this
    · funext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · funext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  applicable p _ := applicable p
  satisfies p hp := by
    obtain ⟨hnsym, n, hn, jn, jtn, t, hb⟩ := hp
    have hJ_ne : p.J ≠ 0 := by
      intro hz; apply hnsym; change p.J.IsSymm; rw [hz]; exact Matrix.isSymm_zero
    exact satisfies_of_normal_axis n t hn jn jtn hb hJ_ne

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix
