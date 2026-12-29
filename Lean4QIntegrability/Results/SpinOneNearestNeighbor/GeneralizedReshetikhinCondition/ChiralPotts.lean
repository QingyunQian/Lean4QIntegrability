module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Density
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.TracelessBasis
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Translation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! `GeneralizedReshetikhinCondition` fails on the periodic `chiralPotts` subdomain of
`SpinOneNearestNeighbor`. The strict bond interaction `u = bondDensity p` is a nonzero
linear combination of tensor products of the two commuting traceless matrices
`P = axis clockP` and `Q = axis clockQ`. Because `[P, Q] = 0`, adjacent strict bonds
commute (`⁅leftBond u, rightBond u⁆ = 0`), collapsing every candidate range-three charge
into `Chain.rangeLE (Fin 3) .periodic B 2`. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart charge)
open Lean4QIntegrability.HokkyoNonintegrability (translationInvariant_sum)
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity leftBond rightBond)
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.LocalCoordinates
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
  (embed_site site_mem_rangeLE_one)

attribute [local instance] LieRing.ofAssociativeRing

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

private theorem strictPart_add' (A B : Op (Fin 3) (Fin 2)) :
    strictPart (A + B) = strictPart A + strictPart B := by
  ext s t
  simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.of_apply, Matrix.trace_add,
    Finset.sum_add_distrib, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

private theorem strictPart_smul' (c : ℂ) (A : Op (Fin 3) (Fin 2)) :
    strictPart (c • A) = c • strictPart A := by
  ext s t
  simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.of_apply, Matrix.trace_smul,
    ← Finset.mul_sum, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

private theorem strictPart_sum' {ι : Type*} (s : Finset ι) (f : ι → Op (Fin 3) (Fin 2)) :
    strictPart (∑ i ∈ s, f i) = ∑ i ∈ s, strictPart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : strictPart (0 : Op (Fin 3) (Fin 2)) = 0 := by simpa using strictPart_smul' 0 0
      simpa using h0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, strictPart_add', ih]

private theorem trace_t2' (A B : Site) : (Op.tensor ![A, B]).trace = A.trace * B.trace := by
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun s => (s 0, s 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun s => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  calc
    (Op.tensor ![A, B]).trace = ∑ s : Fin 2 → Fin 3, A (s 0) (s 0) * B (s 1) (s 1) := by
      simp [Matrix.trace, Matrix.diag_apply, Op.tensor_apply, Fin.prod_univ_two]
    _ = ∑ p : Fin 3 × Fin 3, A p.1 p.1 * B p.2 p.2 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = A.trace * B.trace := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

private theorem strictPart_t2_traceless (A B : Site) (hA : A.trace = 0) (hB : B.trace = 0) :
    strictPart (Op.tensor ![A, B]) = Op.tensor ![A, B] := by
  have htr₂ : (Matrix.of fun x y : Fin 3 => ∑ z : Fin 3, Op.tensor ![A, B] ![x, z] ![y, z]) = 0 := by
    ext x y
    simp only [Matrix.of_apply, Matrix.zero_apply, Op.tensor_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← Finset.mul_sum]
    change A x y * B.trace = 0; rw [hB, mul_zero]
  have htr₁ : (Matrix.of fun x y : Fin 3 => ∑ z : Fin 3, Op.tensor ![A, B] ![z, x] ![z, y]) = 0 := by
    ext x y
    simp only [Matrix.of_apply, Matrix.zero_apply, Op.tensor_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← Finset.sum_mul]
    change A.trace * B x y = 0; rw [hA, zero_mul]
  have htr : (Op.tensor ![A, B]).trace = 0 := by rw [trace_t2', hA, zero_mul]
  have hsite0 : Op.site (0 : Site) (0 : Fin 2) = 0 := by
    ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
  have hsite1 : Op.site (0 : Site) (1 : Fin 2) = 0 := by
    ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
  rw [strictPart, htr₂, htr₁, htr, hsite0, hsite1]; simp

private theorem strictPart_site0 (A : Site) : strictPart (Op.site A (0 : Fin 2)) = 0 := by
  have htr : (Op.site A (0 : Fin 2)).trace = 3 * A.trace := by
    have h1 : Op.site A (0 : Fin 2) = Op.tensor ![A, 1] := by
      ext u v; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
    rw [h1, trace_t2', Matrix.trace_one, Fintype.card_fin]; ring
  have h2 : ∀ x y : Fin 3, (∑ z : Fin 3, Op.site A (0 : Fin 2) ![x, z] ![y, z]) = 3 * A x y := by
    intro x y
    simp only [Op.site, Op.tensor_apply, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_eq, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h1 : ∀ x y : Fin 3, (∑ z : Fin 3, Op.site A (0 : Fin 2) ![z, x] ![z, y]) =
      if x = y then A.trace else 0 := by
    intro x y
    simp only [Op.site, Op.tensor_apply, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
      Matrix.cons_val_one]
    by_cases hxy : x = y
    · subst hxy; simp [Matrix.trace, Matrix.diag_apply]
    · simp [hxy]
  have htr2 : Matrix.of (fun x y : Fin 3 => ∑ z : Fin 3, Op.site A (0 : Fin 2) ![x, z] ![y, z]) =
      (3 : ℂ) • A := by
    ext x y; simp [h2]
  have htr1 : Matrix.of (fun x y : Fin 3 => ∑ z : Fin 3, Op.site A (0 : Fin 2) ![z, x] ![z, y]) =
      A.trace • (1 : Site) := by
    ext x y; simp [h1, Matrix.one_apply]
  simp only [strictPart]
  rw [htr, htr2, htr1]
  ext s t
  have hst : s = t ↔ s 0 = t 0 ∧ s 1 = t 1 :=
    ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩,
     fun ⟨h0, h1⟩ => funext fun i => by fin_cases i <;> assumption⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.one_apply, Matrix.zero_apply]
  by_cases h0 : s 0 = t 0 <;> by_cases h1 : s 1 = t 1 <;> simp [hst, h0, h1]; ring

private theorem strictPart_canonDens (p : Parameters) :
    strictPart (canonDens p) = bondDensity p := by
  rw [canonDens, strictPart_add', strictPart_site0, add_zero]
  unfold bondDensity
  rw [strictPart_sum']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [strictPart_sum']
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [strictPart_smul', strictPart_t2_traceless _ _ (gen_trace a) (gen_trace b)]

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

private theorem bondDensity_chiralPotts_ne_zero {p : Parameters} (hp : chiralPotts p) :
    bondDensity p ≠ 0 := by
  obtain ⟨t, l, _, b, ht, hl, _, hK, _⟩ := hp
  intro hz
  have h01 := congrArg (fun M : Op (Fin 3) (Fin 2) => M ![0, 1] ![1, 0]) hz
  rw [bondDensity_chiralPotts hK] at h01
  have hP01 : axis clockP 0 1 = 1 / ((Real.sqrt 2 : ℝ) : ℂ) := by
    norm_num [axis, clockP, Fin.sum_univ_eight, generator, Spin.sx, Spin.lowering_apply,
      Spin.raising, Spin.Level]; field_simp [sqrt2_ne_zero]; norm_num [sqrt2_sq]
  have hP10 : axis clockP 1 0 = 1 / ((Real.sqrt 2 : ℝ) : ℂ) := by
    norm_num [axis, clockP, Fin.sum_univ_eight, generator, Spin.sx, Spin.lowering_apply,
      Spin.raising, Spin.Level]; field_simp [sqrt2_ne_zero]; norm_num [sqrt2_sq]
  have hQ01 : axis clockQ 0 1 = -Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) := by
    norm_num [axis, clockQ, Fin.sum_univ_eight, generator, Spin.sy, Spin.lowering_apply,
      Spin.raising, Spin.Level]; field_simp [sqrt2_ne_zero]; norm_num [sqrt2_sq]
  have hQ10 : axis clockQ 1 0 = Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) := by
    norm_num [axis, clockQ, Fin.sum_univ_eight, generator, Spin.sy, Spin.lowering_apply,
      Spin.raising, Spin.Level]; field_simp [sqrt2_ne_zero]; norm_num [sqrt2_sq]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
    Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.zero_apply, hP01, hP10, hQ01, hQ10] at h01
  have hval : ((-(2 * t * l / Real.sqrt 3) : ℝ) : ℂ) *
      ((Real.cos (b / 3) : ℂ) - Complex.I * (Real.sin (b / 3) : ℂ)) = 0 := by
    have hsimp :
        ((Real.cos (b / 3) : ℂ) * (1 / ↑(Real.sqrt 2) * (1 / ↑(Real.sqrt 2)) +
          -Complex.I / ↑(Real.sqrt 2) * (Complex.I / ↑(Real.sqrt 2))) +
        (Real.sin (b / 3) : ℂ) * (-Complex.I / ↑(Real.sqrt 2) * (1 / ↑(Real.sqrt 2)) -
          1 / ↑(Real.sqrt 2) * (Complex.I / ↑(Real.sqrt 2)))) =
        (Real.cos (b / 3) : ℂ) - Complex.I * (Real.sin (b / 3) : ℂ) := by
      field_simp [sqrt2_ne_zero]
      ring_nf
      norm_num [sqrt2_sq, Complex.I_sq]
      ring
    rw [← hsimp]; exact h01
  have hc0 : ((-(2 * t * l / Real.sqrt 3) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht) (ne_of_gt hl)) hs3)
  have htrig : (Real.cos (b / 3) : ℂ) - Complex.I * (Real.sin (b / 3) : ℂ) = 0 :=
    (mul_eq_zero.mp hval).resolve_left hc0
  have hre : Real.cos (b / 3) = 0 := by
    have h1 := congrArg Complex.re htrig
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at h1
    linarith
  have him : Real.sin (b / 3) = 0 := by
    have h1 := congrArg Complex.im htrig
    rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_im] at h1
    linarith
  have hcs := Real.cos_sq_add_sin_sq (b / 3)
  rw [hre, him] at hcs
  norm_num at hcs

private theorem leftBond_t2 (A B : Site) :
    leftBond (Op.tensor ![A, B]) = Op.tensor ![A, B, 1] := by
  ext s t
  simp only [leftBond, Op.embed_apply, Op.tensor_apply, Fin.prod_univ_three, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Function.comp_apply]
  split_ifs with h
  · have h2 : s 2 = t 2 := h 2 (by intro j; fin_cases j <;> decide)
    simp only [Chain.shift_apply, Chain.offset, Fin.val_zero, Fin.val_one, add_zero, zero_add]
    change A (s 0) (t 0) * B (s 1) (t 1) = A (s 0) (t 0) * B (s 1) (t 1) * (1 : Site) (s 2) (t 2)
    rw [h2, Matrix.one_apply_eq, mul_one]
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    have hi2 : i = 2 := by
      fin_cases i
      · exact absurd (hi 0) (by decide)
      · exact absurd (hi 1) (by decide)
      · rfl
    subst hi2; simp [Matrix.one_apply_ne hne]

private theorem rightBond_t2 (A B : Site) :
    rightBond (Op.tensor ![A, B]) = Op.tensor ![1, A, B] := by
  ext s t
  simp only [rightBond, Op.embed_apply, Op.tensor_apply, Fin.prod_univ_three, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Function.comp_apply]
  split_ifs with h
  · have h0 : s 0 = t 0 := h 0 (by intro j; fin_cases j <;> decide)
    simp only [Chain.shift_apply, Chain.offset, Fin.val_zero, Fin.val_one]
    change A (s 1) (t 1) * B (s 2) (t 2) = (1 : Site) (s 0) (t 0) * A (s 1) (t 1) * B (s 2) (t 2)
    rw [h0, Matrix.one_apply_eq, one_mul]
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    have hi0 : i = 0 := by
      fin_cases i
      · rfl
      · exact absurd (hi 0) (by decide)
      · exact absurd (hi 1) (by decide)
    subst hi0; simp [Matrix.one_apply_ne hne]

private theorem commute_left_right_t2 {A B C D : Site} (hBC : Commute B C) :
    Commute (leftBond (Op.tensor ![A, B])) (rightBond (Op.tensor ![C, D])) := by
  rw [leftBond_t2, rightBond_t2, Commute, SemiconjBy, Op.tensor_mul, Op.tensor_mul]
  congr 1; funext i; fin_cases i
  · simp
  · simpa using hBC.eq
  · simp

private theorem leftBond_add (X Y : Op (Fin 3) (Fin 2)) :
    leftBond (X + Y) = leftBond X + leftBond Y := Op.embed_add _ X Y

private theorem leftBond_sub (X Y : Op (Fin 3) (Fin 2)) :
    leftBond (X - Y) = leftBond X - leftBond Y := Op.embed_sub _ X Y

private theorem leftBond_smul (c : ℂ) (X : Op (Fin 3) (Fin 2)) :
    leftBond (c • X) = c • leftBond X := Op.embed_smul _ c X

private theorem rightBond_add (X Y : Op (Fin 3) (Fin 2)) :
    rightBond (X + Y) = rightBond X + rightBond Y := Op.embed_add _ X Y

private theorem rightBond_sub (X Y : Op (Fin 3) (Fin 2)) :
    rightBond (X - Y) = rightBond X - rightBond Y := Op.embed_sub _ X Y

private theorem rightBond_smul (c : ℂ) (X : Op (Fin 3) (Fin 2)) :
    rightBond (c • X) = c • rightBond X := Op.embed_smul _ c X

private theorem lie_left_right_chiralPotts {p : Parameters} (hp : chiralPotts p) :
    ⁅leftBond (bondDensity p), rightBond (bondDensity p)⁆ = 0 := by
  obtain ⟨t, l, _, b, _, _, _, hK, _⟩ := hp
  have hcomm : Commute (leftBond (bondDensity p)) (rightBond (bondDensity p)) := by
    rw [bondDensity_chiralPotts hK]
    simp only [leftBond_smul, leftBond_add, leftBond_sub, rightBond_smul, rightBond_add, rightBond_sub]
    have hP : ∀ C D : Site, (C = axis clockP ∨ C = axis clockQ) →
        Commute (leftBond (Op.tensor ![axis clockP, axis clockP]) + leftBond (Op.tensor ![axis clockQ, axis clockQ]))
          (rightBond (Op.tensor ![C, D])) := fun C D hC => by
      rcases hC with rfl | rfl
      · exact (commute_left_right_t2 (Commute.refl _)).add_left (commute_left_right_t2 clockP_comm_clockQ.symm)
      · exact (commute_left_right_t2 clockP_comm_clockQ).add_left (commute_left_right_t2 (Commute.refl _))
    have hS : ∀ C D : Site, (C = axis clockP ∨ C = axis clockQ) →
        Commute (leftBond (Op.tensor ![axis clockQ, axis clockP]) - leftBond (Op.tensor ![axis clockP, axis clockQ]))
          (rightBond (Op.tensor ![C, D])) := fun C D hC => by
      rcases hC with rfl | rfl
      · exact (commute_left_right_t2 (Commute.refl _)).sub_left (commute_left_right_t2 clockP_comm_clockQ.symm)
      · exact (commute_left_right_t2 clockP_comm_clockQ).sub_left (commute_left_right_t2 (Commute.refl _))
    have hL : ∀ C D : Site, (C = axis clockP ∨ C = axis clockQ) →
        Commute ((Real.cos (b / 3) : ℂ) • (leftBond (Op.tensor ![axis clockP, axis clockP]) +
            leftBond (Op.tensor ![axis clockQ, axis clockQ])) +
          (Real.sin (b / 3) : ℂ) • (leftBond (Op.tensor ![axis clockQ, axis clockP]) -
            leftBond (Op.tensor ![axis clockP, axis clockQ])))
          (rightBond (Op.tensor ![C, D])) := fun C D hC =>
      ((hP C D hC).smul_left _).add_left ((hS C D hC).smul_left _)
    exact (((((hL _ _ (Or.inl rfl)).add_right (hL _ _ (Or.inr rfl))).smul_right _).add_right
      (((hL _ _ (Or.inr rfl)).sub_right (hL _ _ (Or.inl rfl))).smul_right _)).smul_left _).smul_right _
  rw [Ring.lie_def, hcomm.eq, sub_self]

public theorem periodicChiralPotts :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.chiralPotts where
  nonempty := by
    refine ⟨⟨(-(2 * 1 * 1 / Real.sqrt 3)) • (Real.cos (0 / 3) • clockSymm + Real.sin (0 / 3) • clockSkew),
      diagonalField (-2 * 1 * Real.sin (0 / 3)) (2 * 1 / Real.sqrt 3 * Real.cos (0 / 3))⟩,
      1, 1, 0, 0, one_ne_zero, zero_lt_one, by simp, rfl, rfl⟩
  applicable p hp := by
    refine ⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩, ?_,
      canonDens p, canonDens_isBondDensity p, ?_⟩
    · intro N hN
      refine ⟨hamiltonian_isHermitian .periodic p N, ?_⟩
      rw [← (canonDens_isBondDensity p).2 N hN (show 2 ≤ N from hN)]
      exact translationInvariant_sum _ _
    · change strictPart (canonDens p) ≠ 0
      rw [strictPart_canonDens p]
      exact bondDensity_chiralPotts_ne_zero hp
  satisfies p hp hSat := by
    obtain ⟨A, _, B, h6, hcharge⟩ := hSat (canonDens p) (canonDens_isBondDensity p)
    have hBmem : B ∈ (periodic.family p).sizes := show 2 ≤ B by omega
    obtain ⟨_, hnot2, _⟩ := hcharge B hBmem le_rfl
    apply hnot2
    change charge ((by decide : 3 ≤ 6).trans h6) (strictPart (canonDens p)) A ∈
      Chain.rangeLE (Fin 3) .periodic B 2
    rw [strictPart_canonDens p]
    unfold charge
    rw [lie_left_right_chiralPotts hp]
    have hts0 : Chain.translationSum .periodic ((by decide : 3 ≤ 6).trans h6) (0 : Op (Fin 3) (Fin 3)) = 0 := by
      simp [Chain.translationSum, Op.embed_zero]
    rw [hts0, smul_zero, zero_add]
    exact Chain.translationSum_mem_rangeLE _ le_rfl A

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition
