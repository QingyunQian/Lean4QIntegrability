module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.HokkyoNonintegrability
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Density
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.TracelessBasis
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! `HokkyoNonintegrability` is not applicable on the periodic `kitaevD` and `chiralPotts`
subdomains of `SpinOneNearestNeighbor`. On `kitaevD`, the exchange matrix is a single outer
product `K 0 1 • e₀ ⊗ e₁`. On `chiralPotts`, the strict bond density is built from the two
commuting traceless matrices `P = axis clockP` and `Q = axis clockQ`, so `P ⊗ I` commutes
with `bondDensity p`, obstructing endpoint injectivity. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.HokkyoNonintegrability (Applicable IsStrictPart)
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity)
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.LocalCoordinates
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
  (embed_site site_mem_rangeLE_one)

private abbrev Site := Spin.Mat 2

private theorem gen_trace (a : Fin 8) : (generator a).trace = 0 := by
  fin_cases a <;>
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, generator, Spin.sx, Spin.sy, Spin.sz,
      Spin.lowering_apply, Spin.raising, Spin.Level, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.diagonal_apply] <;>
    ring

private theorem pot_herm (p : Parameters) : (potential p).IsHermitian := by
  rw [Matrix.IsHermitian, potential, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.conjTranspose_smul, (generator_isHermitian i).eq, Complex.star_def, Complex.conj_ofReal]

private noncomputable def canonDens (p : Parameters) : Op (Fin 3) (Fin 2) :=
  bondDensity p + Op.site (potential p) 0

private theorem canonDens_isBondDensity (p : Parameters) :
    IsBondDensity (periodic.family p) (canonDens p) := by
  constructor
  · apply Matrix.IsHermitian.add (bondDensity_isHermitian p)
    change (Op.site (potential p) (0 : Fin 2)).IsHermitian
    rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
    congr 1; funext i
    by_cases h : i = 0 <;> simp [Function.update, h, (pot_herm p).eq]
  · intro N _ hN
    change Chain.translationSum .periodic hN (bondDensity p + Op.site (potential p) 0) =
      hamiltonian .periodic p N
    simp only [Chain.translationSum, Boundary.starts, Op.embed_add, Finset.sum_add_distrib,
      hamiltonian, hN, ↓reduceDIte]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [embed_site, Chain.shift_apply, Fin.val_zero, Chain.offset_zero]

private theorem not_within_one {α : Type*} {unit : α} {w : Fin 2 → α}
    (h0 : w 0 ≠ unit) (h1 : w 1 ≠ unit) : ¬ Within unit w 1 := by
  rintro (all | ⟨j, fit⟩)
  · exact h0 (all 0)
  · obtain ⟨a0, ha0, hj0⟩ := fit 0 h0
    obtain ⟨a1, ha1, hj1⟩ := fit 1 h1
    have eq0 : a0 = 0 := by omega
    have eq1 : a1 = 0 := by omega
    subst eq0; subst eq1
    rw [Chain.offset_zero] at hj0 hj1
    exact absurd (hj0.trans hj1.symm) (by decide)

private theorem coeff_bond_unit (p : Parameters) (w : Fin 2 → Letter 3)
    (h : w 0 = .inl () ∨ w 1 = .inl ()) :
    coeff (siteBasis (by decide : 0 < 3)) w (bondDensity p) = 0 := by
  simp only [bondDensity, map_sum, map_smul, coeff_tensor, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rcases h with h0 | h1
  · simp [h0, scalarPart, gen_trace a]
  · simp [h1, scalarPart, gen_trace b]

private theorem strict_eq_bond (p : Parameters) {h u : Op (Fin 3) (Fin 2)}
    (hdens : IsBondDensity (periodic.family p) h) (hu : IsStrictPart h u) :
    u = bondDensity p := by
  let b := siteBasis (by decide : 0 < 3)
  rw [← reconstruct b u, ← reconstruct b (bondDensity p)]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  by_cases h0 : w 0 = .inl ()
  · rw [strict_coeff_unit (by decide : 0 < 3) hu w 0 h0, coeff_bond_unit p w (Or.inl h0)]
  · by_cases h1 : w 1 = .inl ()
    · rw [strict_coeff_unit (by decide : 0 < 3) hu w 1 h1, coeff_bond_unit p w (Or.inr h1)]
    · have hnot : ¬ Within (.inl ()) w 1 := not_within_one h0 h1
      have hdiff1 : coeff b w (h - u) = 0 :=
        (mem_range_iff b (siteBasis_unit _) (h - u) 1).mp hu.1 w hnot
      have hpot : coeff b w (Op.site (potential p) 0) = 0 :=
        (mem_range_iff b (siteBasis_unit _) (Op.site (potential p) 0) 1).mp
          (site_mem_rangeLE_one .periodic (potential p) (0 : Fin 2)) w hnot
      have hasm : assemble (d := 3) (N := 6) (k := 2) (by decide) (fun _ => h - canonDens p) ∈
          Chain.rangeLE (Fin 3) .periodic 6 1 := by
        have h6mem : 6 ∈ (periodic.family p).sizes := show 2 ≤ 6 by decide
        have eq0 : assemble (d := 3) (N := 6) (k := 2) (by decide) (fun _ => h - canonDens p) = 0 := by
          change ∑ j : Fin 6, Op.embed (Chain.shift j (by decide : 2 ≤ 6)) (h - canonDens p) = 0
          simp only [Op.embed_sub, Finset.sum_sub_distrib]
          change Chain.translationSum .periodic (by decide : 2 ≤ 6) h -
            Chain.translationSum .periodic (by decide : 2 ≤ 6) (canonDens p) = 0
          have h1 : Chain.translationSum .periodic (by decide : 2 ≤ 6) h = hamiltonian .periodic p 6 :=
            hdens.2 6 h6mem (by decide)
          have h2 : Chain.translationSum .periodic (by decide : 2 ≤ 6) (canonDens p) =
              hamiltonian .periodic p 6 :=
            (canonDens_isBondDensity p).2 6 h6mem (by decide)
          rw [h1, h2, sub_self]
        rw [eq0]; exact Submodule.zero_mem _
      have hdiff2 : coeff b w (h - canonDens p) = 0 :=
        (assemble_lower_iff b (siteBasis_unit _) (by decide : 2 * 2 ≤ 6)
          (fun _ => h - canonDens p)).mp hasm 0 w h0 h1
      rw [map_sub, sub_eq_zero] at hdiff1 hdiff2
      rw [← hdiff1, hdiff2, canonDens, map_add, hpot, add_zero]

private theorem sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem sqrt2_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

private theorem axis_clockP_eq :
    axis clockP = (1 / ((Real.sqrt 2 : ℝ) : ℂ)) • !![0, 1, 1; 1, 0, 1; 1, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [axis, clockP, Fin.sum_univ_eight, generator, Spin.sx, Spin.lowering_apply,
      Spin.raising, Spin.Level] <;>
    field_simp [sqrt2_ne_zero] <;> norm_num [sqrt2_sq]

private theorem axis_clockQ_eq :
    axis clockQ = (Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) • !![0, -1, 1; 1, 0, -1; -1, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [axis, clockQ, Fin.sum_univ_eight, generator, Spin.sy, Spin.lowering_apply,
      Spin.raising, Spin.Level] <;>
    field_simp [sqrt2_ne_zero] <;> norm_num [sqrt2_sq]

private theorem clockP_comm_clockQ : Commute (axis clockP) (axis clockQ) := by
  rw [axis_clockP_eq, axis_clockQ_eq]
  refine (Commute.smul_left ?_ _).smul_right _
  rw [Commute, SemiconjBy]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]

private theorem clockP_ne_zero : axis clockP ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : Site => M 0 1) h
  norm_num [axis, clockP, Fin.sum_univ_eight, generator, Spin.sx, Spin.lowering_apply,
    Spin.raising, Spin.Level, sqrt2_ne_zero] at h01

private theorem clockP_trace : (axis clockP).trace = 0 := by
  simp [axis, clockP, Fin.sum_univ_eight, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
    generator, Spin.sx, Spin.lowering_apply, Spin.raising, Spin.Level]

private theorem bond_vecMulVec (x y : Fin 8 → ℝ) :
    (∑ a : Fin 8, ∑ b : Fin 8, ((x a * y b : ℝ) : ℂ) • Op.tensor ![generator a, generator b]) =
      Op.tensor ![axis x, axis y] := by
  ext s t
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    axis, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem bondDensity_chiralPotts {p : Parameters} {t l b : ℝ}
    (hK : p.K = (-(2 * t * l / Real.sqrt 3)) •
      (Real.cos (b / 3) • clockSymm + Real.sin (b / 3) • clockSkew)) :
    bondDensity p = ((-(2 * t * l / Real.sqrt 3) : ℝ) : ℂ) • (
      (Real.cos (b / 3) : ℂ) • (Op.tensor ![axis clockP, axis clockP] + Op.tensor ![axis clockQ, axis clockQ]) +
      (Real.sin (b / 3) : ℂ) • (Op.tensor ![axis clockQ, axis clockP] - Op.tensor ![axis clockP, axis clockQ])) := by
  have hsplit : ∀ c r s : ℝ,
      (∑ i : Fin 8, ∑ j : Fin 8,
        ((c * (r * (clockP i * clockP j + clockQ i * clockQ j) +
               s * (clockQ i * clockP j - clockP i * clockQ j)) : ℝ) : ℂ) •
          Op.tensor ![generator i, generator j]) =
      (c : ℂ) • ((r : ℂ) • (Op.tensor ![axis clockP, axis clockP] + Op.tensor ![axis clockQ, axis clockQ]) +
                 (s : ℂ) • (Op.tensor ![axis clockQ, axis clockP] - Op.tensor ![axis clockP, axis clockQ])) := by
    intro c r s
    rw [← bond_vecMulVec clockP clockP, ← bond_vecMulVec clockQ clockQ,
      ← bond_vecMulVec clockQ clockP, ← bond_vecMulVec clockP clockQ]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum,
      smul_smul, ← add_smul, ← sub_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; push_cast; ring
  have hraw : bondDensity p = ∑ i : Fin 8, ∑ j : Fin 8,
      (((-(2 * t * l / Real.sqrt 3)) *
        (Real.cos (b / 3) * (clockP i * clockP j + clockQ i * clockQ j) +
         Real.sin (b / 3) * (clockQ i * clockP j - clockP i * clockQ j)) : ℝ) : ℂ) •
        Op.tensor ![generator i, generator j] := by
    unfold bondDensity
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hK]
    simp [clockSymm, clockSkew, Matrix.vecMulVec_apply]
    congr 1; ring
  rw [hraw, hsplit]

private theorem commute_site0_of_commute {A B C : Site} (hAC : Commute A C) :
    Commute (Op.tensor ![A, B]) (Op.site C 0) := by
  rw [Commute, SemiconjBy, Op.site, Op.tensor_mul, Op.tensor_mul]
  congr 1; funext k; fin_cases k
  · simpa using hAC.eq
  · simp

public theorem periodicKitaevD :
    Tasks.SpinOneNearestNeighbor.HokkyoNonintegrability.periodic.kitaevD where
  nonempty := by
    refine ⟨⟨Matrix.of fun i j => if (i, j) = (0, 1) then 1 else 0, 0⟩,
      by simp, fun i j hij => ite_eq_right hij, fun _ _ => rfl⟩
  outside p hp := by
    let e0 : Fin 8 → ℝ := fun a => if a = 0 then 1 else 0
    let e1 : Fin 8 → ℝ := fun b => if b = 1 then 1 else 0
    apply not_applicable_of_factorized_exchange p (p.K 0 1) e0 e1
    intro a b
    by_cases h : (a, b) = (0, 1)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [e0, e1]
    · rw [hp.2.1 a b h]
      by_cases ha : a = 0
      · subst ha; have hb : b ≠ 1 := fun hb => h (by subst hb; rfl); simp [e0, e1, hb]
      · simp [e0, e1, ha]

public theorem periodicChiralPotts :
    Tasks.SpinOneNearestNeighbor.HokkyoNonintegrability.periodic.chiralPotts where
  nonempty := by
    refine ⟨⟨(-(2 * 1 * 1 / Real.sqrt 3)) • (Real.cos (0 / 3) • clockSymm + Real.sin (0 / 3) • clockSkew),
      diagonalField (-2 * 1 * Real.sin (0 / 3)) (2 * 1 / Real.sqrt 3 * Real.cos (0 / 3))⟩,
      1, 1, 0, 0, one_ne_zero, zero_lt_one, by simp, rfl, rfl⟩
  outside p hp := by
    obtain ⟨t, l, _, b, _, _, _, hK, _⟩ := hp
    rintro ⟨_, _, _, h, u, hdens, hu, hinj, _⟩
    have hueq : u = bondDensity p := strict_eq_bond p hdens hu
    have hcomm : Commute u (Op.site (axis clockP) 0) := by
      rw [hueq, bondDensity_chiralPotts hK]
      exact (((commute_site0_of_commute (Commute.refl (axis clockP))).add_left
        (commute_site0_of_commute clockP_comm_clockQ.symm)).smul_left _ |>.add_left
        (((commute_site0_of_commute clockP_comm_clockQ.symm).sub_left
          (commute_site0_of_commute (Commute.refl (axis clockP)))).smul_left _)).smul_left _
    exact clockP_ne_zero ((hinj (axis clockP) clockP_trace).1 hcomm)

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability
