module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.HokkyoNonintegrability
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability.Directed
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.SplitBond
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Translation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.CommutatorRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hokkyo nonintegrability for the six axial dipole-active spin-one patterns

Every `axialTR` bond with nonzero longitudinal dipole coupling `a = K 2 2` and
nonzero transverse dipole block `B = K 0 0 + i K 0 1` spans the dipole frame at
both endpoints (`Both`), yielding endpoint injectivity and two-local uniqueness
through `Directed.lean`. Together with local three-site `delta` obstructions
covering the three cases `E = 0` (`sw1`, `sw4`, `sw6`), `D = 0 ∧ E ≠ 0`
(`sw2`, `sw5`), and `c = 0 ∧ E ≠ 0` (`sw3`), this proves
`HokkyoNonintegrability` across all six patterns.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability.ActiveDipoles

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.HokkyoNonintegrability
  (Applicable IsStrictPart Orthogonal Satisfies TwoLocalUnique translationInvariant_sum)
open Lean4QIntegrability.ReshetikhinCondition
  (IsBondDensity leftBond rightBond leftBond_apply rightBond_apply)
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
  (Two Three splitBond splitBond_generates split_entry)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
  (ket ket_apply)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
  (Bond Triple Site Lower Short Access Spanning block cut cut_access scalar_access
   dipole dipole_rigid lower_strict strict growth cubic Obstructed average internal)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability.AxialTR
  (Both)
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open LocalCoordinates Highest PhysicalStrings FiniteReduction
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
  (embed_site site_mem_rangeLE_one)
open Complex (I)
open scoped Matrix

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

/-! ### 1. Bridge from `Both` and `Obstructed` to `HokkyoNonintegrability` -/

private theorem trace_tensor {N : ℕ} (X : Fin N → Site) :
    (Op.tensor X).trace = ∏ i : Fin N, (X i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Op.tensor_apply]
  exact (Fintype.prod_sum fun i j => X i j j).symm

private theorem site_one_eq_one {N : ℕ} (j : Fin N) :
    Op.site (1 : Site) j = (1 : Op (Fin 3) (Fin N)) := by
  rw [Op.site, Function.update_eq_self_iff.mpr rfl]
  ext s t
  simp only [Op.tensor_apply, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst; simp
  · rw [ite_eq_right hst]
    have hex : ∃ k, s k ≠ t k := by
      by_contra h
      push Not at h
      exact hst (funext h)
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

private theorem embed_tensor_site {N : ℕ} (h₂ : 2 ≤ N) (j : Fin N) (A : Fin 2 → Site) :
    Op.embed (Chain.shift j h₂) (Op.tensor A) =
      Op.tensor (fun k : Fin N =>
        if k = j then A 0 else if k = Chain.offset j 1 then A 1 else 1) := by
  have hjne : j ≠ Chain.offset j 1 := by
    intro eq
    have h0 : Chain.shift j h₂ (0 : Fin 2) = j := by
      simp [Chain.shift_apply, Chain.offset_zero]
    have h1 : Chain.shift j h₂ (1 : Fin 2) = Chain.offset j 1 := rfl
    exact absurd ((Chain.shift j h₂).injective (h0.trans (eq.trans h1.symm))) (by decide)
  ext s t
  simp only [Op.embed_apply, Op.tensor_apply]
  by_cases hrest : ∀ i : Fin N, (∀ a : Fin 2, Chain.shift j h₂ a ≠ i) → s i = t i
  · rw [ite_eq_left hrest]
    have hprod : ∀ k : Fin N, k ≠ j → k ≠ Chain.offset j 1 →
        (if k = j then A 0 else if k = Chain.offset j 1 then A 1 else (1 : Site)) (s k) (t k) = 1 := by
      intro k hkj hkj1
      simp only [ite_eq_right hkj, ite_eq_right hkj1, Matrix.one_apply]
      exact ite_eq_left (hrest k fun a => by
        fin_cases a
        · simpa [Chain.shift_apply, Chain.offset_zero] using hkj.symm
        · exact hkj1.symm)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hmem1 : Chain.offset j 1 ∈ (Finset.univ.erase j : Finset (Fin N)) :=
      Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem1]
    have hrest1 : ∏ k ∈ (Finset.univ.erase j).erase (Chain.offset j 1),
        (if k = j then A 0 else if k = Chain.offset j 1 then A 1 else (1 : Site)) (s k) (t k) = 1 :=
      Finset.prod_eq_one fun k hk =>
        hprod k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
    rw [hrest1, mul_one, ite_eq_left rfl, ite_eq_right hjne.symm, ite_eq_left rfl, Fin.prod_univ_two]
    simp [Chain.shift_apply, Chain.offset_zero]
  · rw [ite_eq_right hrest]
    push Not at hrest
    obtain ⟨k, hk, hne⟩ := hrest
    have hkj : k ≠ j := by
      simpa [Chain.shift_apply, Chain.offset_zero] using (hk 0).symm
    have hkj1 : k ≠ Chain.offset j 1 := (hk 1).symm
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp [hkj, hkj1, hne]

private theorem trace_strict_embed_mul {N : ℕ} (h₂ : 2 ≤ N) (j : Fin N)
    {h u : Bond} (hu : IsStrictPart h u) (Y : Op (Fin 3) (Fin N))
    (hY : Y ∈ Chain.rangeLE (Fin 3) .periodic N 1) :
    Orthogonal Y (Op.embed (Chain.shift j h₂) u) := by
  have hjne : j ≠ Chain.offset j 1 := by
    intro eq
    have h0 : Chain.shift j h₂ (0 : Fin 2) = j := by
      simp [Chain.shift_apply, Chain.offset_zero]
    have h1 : Chain.shift j h₂ (1 : Fin 2) = Chain.offset j 1 := rfl
    exact absurd ((Chain.shift j h₂).injective (h0.trans (eq.trans h1.symm))) (by decide)
  have hterm : ∀ (w : Fin 2 → Letter 3), w 0 ≠ .inl () → w 1 ≠ .inl () →
      ∀ (M : Site) (l : Fin N),
        ((Op.site M l).conjTranspose *
          Op.embed (Chain.shift j h₂) (word (siteBasis (by decide : 0 < 3)) w)).trace = 0 := by
    intro w hw0 hw1 M l
    have htr0 : (siteBasis (by decide : 0 < 3) (w 0)).trace = 0 := by
      cases h0 : w 0 with
      | inl _ => exact absurd h0 hw0
      | inr a0 => rw [siteBasis_strict]; exact (strictBasis 3 a0).property
    have htr1 : (siteBasis (by decide : 0 < 3) (w 1)).trace = 0 := by
      cases h1 : w 1 with
      | inl _ => exact absurd h1 hw1
      | inr a1 => rw [siteBasis_strict]; exact (strictBasis 3 a1).property
    rw [word, embed_tensor_site, Op.site, Op.tensor_conjTranspose, Op.tensor_mul, trace_tensor]
    by_cases hlj : l = j
    · refine Finset.prod_eq_zero (Finset.mem_univ (Chain.offset j 1)) ?_
      have hne1 : Chain.offset j 1 ≠ l := hlj ▸ hjne.symm
      simp [Function.update_of_ne hne1, hjne.symm, htr1]
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [Function.update_of_ne (Ne.symm hlj), htr0]
  have hsite : ∀ (M : Site) (l : Fin N),
      Orthogonal (Op.site M l) (Op.embed (Chain.shift j h₂) u) := by
    intro M l
    rw [Orthogonal, ← reconstruct (siteBasis (by decide : 0 < 3)) u,
      Op.embed_sum, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [Op.embed_smul, Matrix.mul_smul, Matrix.trace_smul]
    by_cases hw0 : w 0 = .inl ()
    · rw [strict_coeff_unit (by decide : 0 < 3) hu w 0 hw0, zero_smul]
    · by_cases hw1 : w 1 = .inl ()
      · rw [strict_coeff_unit (by decide : 0 < 3) hu w 1 hw1, zero_smul]
      · rw [hterm w hw0 hw1 M l, smul_zero]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
  · rintro Q (rfl | ⟨m, hm, hm1, l, _, A, rfl⟩)
    · rw [← site_one_eq_one j]
      exact hsite 1 j
    · match m with
      | 0 =>
        have hconst : Op.embed (Chain.shift l hm) A =
            (A Fin.elim0 Fin.elim0) • (1 : Op (Fin 3) (Fin N)) := by
          ext s t
          simp only [Op.embed_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
            mul_one, mul_zero]
          by_cases hst : s = t
          · subst hst
            simp only [implies_true, ↓reduceIte]
            congr 1 <;> funext a <;> exact a.elim0
          · have hc : ¬ ∀ i : Fin N, (∀ a : Fin 0, Chain.shift l hm a ≠ i) → s i = t i :=
              fun h' => hst (funext fun i => h' i fun a => a.elim0)
            simp only [hc, hst, ↓reduceIte]
        rw [hconst, ← site_one_eq_one j, Orthogonal, Matrix.conjTranspose_smul, Matrix.smul_mul,
          Matrix.trace_smul]
        exact smul_eq_zero_of_right _ (hsite 1 j)
      | 1 =>
        let M : Site := Matrix.of fun x y => A (fun _ => x) (fun _ => y)
        have hM : Op.embed (Chain.shift l hm) A = Op.site M l := by
          ext s t
          simp only [Op.embed_apply, Op.site, Op.tensor_apply]
          by_cases hrest : ∀ i : Fin N, (∀ a : Fin 1, Chain.shift l hm a ≠ i) → s i = t i
          · rw [ite_eq_left hrest]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
            have h1 : ∏ k ∈ Finset.univ.erase l,
                (Function.update (fun _ => (1 : Site)) l M k) (s k) (t k) = 1 :=
              Finset.prod_eq_one fun k hk => by
                have hkl := (Finset.mem_erase.mp hk).1
                simp [Function.update_of_ne hkl,
                  hrest k fun a => by fin_cases a; simpa [Chain.shift_apply, Chain.offset_zero] using hkl.symm]
            rw [h1, mul_one, Function.update_self]
            simp only [M, Matrix.of_apply]
            congr 1 <;> funext a <;> fin_cases a <;> simp [Chain.shift_apply, Chain.offset_zero]
          · rw [ite_eq_right hrest]
            push Not at hrest
            obtain ⟨k, hk, hne⟩ := hrest
            have hkl : k ≠ l := by
              simpa [Chain.shift_apply, Chain.offset_zero] using (hk 0).symm
            symm
            refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
            simp [Function.update_of_ne hkl, hne]
        rw [hM]
        exact hsite M l
      | m + 2 => omega
  · simp [Orthogonal]
  · intro x y _ _ hx hy
    rw [Orthogonal] at hx hy ⊢
    rw [Matrix.conjTranspose_add, add_mul, Matrix.trace_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [Orthogonal] at hx ⊢
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, hx, smul_zero]

private theorem strict_sum_orthogonal {N : ℕ} (h₂ : 2 ≤ N) {h u : Bond} (hu : IsStrictPart h u)
    {Y : Op (Fin 3) (Fin N)} (hY : Y ∈ Chain.rangeLE (Fin 3) .periodic N 1) :
    Orthogonal Y (Chain.translationSum .periodic h₂ u) := by
  rw [Orthogonal, Chain.translationSum, Boundary.starts, Finset.mul_sum, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun j _ => trace_strict_embed_mul h₂ j hu Y hY

private theorem sum_sub_strict_mem_one {N : ℕ} (h₂ : 2 ≤ N) (h : Bond) :
    Chain.translationSum .periodic h₂ h - Chain.translationSum .periodic h₂ (strictPart h) ∈
      Chain.rangeLE (Fin 3) .periodic N 1 := by
  obtain ⟨X, Y, hXY⟩ := lower_strict h
  have hsub : Chain.translationSum .periodic h₂ h -
      Chain.translationSum .periodic h₂ (strictPart h) =
      ∑ j : Fin N, (Op.site X j + Op.site Y (Chain.offset j 1)) := by
    simp only [Chain.translationSum, Boundary.starts, ← Finset.sum_sub_distrib, ← Op.embed_sub, hXY]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Op.embed (Chain.shift j h₂) (Op.site X 0 + Op.site Y 1) = _
    rw [Op.embed_add, embed_site, embed_site, Chain.shift_apply, Fin.val_zero, Chain.offset_zero]
    rfl
  rw [hsub]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.add_mem _ (site_mem_rangeLE_one .periodic X j)
      (site_mem_rangeLE_one .periodic Y (Chain.offset j 1))

private theorem eq_zero_of_trace_conjTranspose_mul_self {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (h : (M.conjTranspose * M).trace = 0) : M = 0 := by
  have hcm (z : ℂ) : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  have hsum : (∑ i : ι, ∑ j : ι, Complex.normSq (M j i)) = 0 := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, hcm] using h
  ext j i
  have h1 : (∑ j' : ι, Complex.normSq (M j' i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp hsum i (Finset.mem_univ i)
  have h2 : Complex.normSq (M j i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _).mp h1 j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp h2

private theorem nonzero_base_of_both {h : Bond} {N : ℕ} (span : Both h) (obs : Obstructed h)
    (room : 6 ≤ N) :
    (insertions (N := N) h (by decide : 0 < 3) (strict h) (span.injective)).base ≠ 0 := by
  let hd : 0 < 3 := by decide
  let inj := span.injective
  let T := physicalExtensions N hd (strict h) inj
  let F := insertions (N := N) h hd (strict h) inj
  let W : Density 3 N 3 := fun _ => internalBracket h (string h 1)
  have cls : (T.corrections 0).mkQ (read hd W) = F.base := by
    simpa only [T, F, W, Fin.val_zero, Fin.val_one, Nat.reduceAdd, Fin.sum_univ_two,
      Extensions.Insertions.base] using internal_class (N := N) h hd (strict h) inj 0
  intro zero
  have rhs : read hd W ∈ T.corrections 0 :=
    (Submodule.Quotient.mk_eq_zero _).mp (cls.trans zero)
  obtain ⟨X, hX⟩ := rhs
  let A := realize hd X
  have eq : T.difference 0 (read hd A) = read hd W := by
    rw [show read hd A = X from read_realize hd X]
    exact hX
  have low := (cancel_iff hd (strict h) inj (n := 0) room A W).mpr eq
  have e : W = fun _ => cubic h := funext fun _ => internal h
  rw [e] at low
  obtain ⟨D, d⟩ := average (by omega) h A
    (Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.growth_of_mem
      room h A (cubic h) low)
  exact obs D d

theorem applicable_of_both (p : Parameters) (span : Both (splitBond p)) :
    Applicable (periodic.family p) := by
  let h := splitBond p
  let u := strictPart h
  have hdens : IsBondDensity (periodic.family p) h := splitBond_generates p
  refine ⟨Nat.le_succ 2, fun m => ⟨max m 2, show 2 ≤ max m 2 from le_max_right _ _, le_max_left _ _⟩,
    ?_, h, u, hdens, strict h, span.injective, ?_⟩
  · intro N hN
    refine ⟨hamiltonian_isHermitian .periodic p N, ?_⟩
    rw [← hdens.2 N hN (show 2 ≤ N from hN)]
    exact translationInvariant_sum _ _
  · refine ⟨6, le_rfl, fun N hN h₆ X => ?_⟩
    change Op (Fin 3) (Fin N) at X
    have h₂ : 2 ≤ N := (by decide : 2 ≤ 6).trans h₆
    let B := Chain.translationSum .periodic h₂ u
    let H := Chain.translationSum .periodic h₂ h
    have hH : hamiltonian .periodic p N = H := (hdens.2 N hN h₂).symm
    change (X ∈ Chain.rangeLE (Fin 3) .periodic N 2 ∧
      (∀ Y ∈ Chain.rangeLE (Fin 3) .periodic N 1, Orthogonal Y X) ∧
      ⁅hamiltonian .periodic p N, X⁆ ∈ Chain.rangeLE (Fin 3) .periodic N 2) ↔
      ∃ c : ℂ, X = c • B
    constructor
    · rintro ⟨hX2, hXorth, hcomm⟩
      rw [hH] at hcomm
      obtain ⟨c, hc⟩ := AxialTR.two_test span h₆ X hX2 hcomm
      have hL : H - B ∈ Chain.rangeLE (Fin 3) .periodic N 1 := sum_sub_strict_mem_one h₂ h
      let R := X - c • B
      have hR1 : R ∈ Chain.rangeLE (Fin 3) .periodic N 1 := by
        have hreq : R = (X - c • H) + c • (H - B) := by simp only [R, smul_sub]; abel
        rw [hreq]
        exact Submodule.add_mem _ hc (Submodule.smul_mem _ c hL)
      have hRX : (R.conjTranspose * X).trace = 0 := hXorth R hR1
      have hRB : (R.conjTranspose * B).trace = 0 := strict_sum_orthogonal h₂ (strict h) hR1
      have hRR : (R.conjTranspose * R).trace = 0 := by
        change (R.conjTranspose * (X - c • B)).trace = 0
        rw [mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, hRX, hRB, smul_zero, sub_zero]
      exact ⟨c, sub_eq_zero.mp (eq_zero_of_trace_conjTranspose_mul_self hRR)⟩
    · rintro ⟨c, rfl⟩
      refine ⟨Submodule.smul_mem _ c (Chain.translationSum_mem_rangeLE h₂ le_rfl u), ?_, ?_⟩
      · intro Y hY
        rw [Orthogonal, Matrix.mul_smul, Matrix.trace_smul,
          strict_sum_orthogonal h₂ (strict h) hY, smul_zero]
      · rw [hH]
        have hsplit : H = B + (H - B) := (add_sub_cancel B H).symm
        rw [hsplit, lie_smul, add_lie, lie_self, zero_add, ← lie_skew (H - B) B]
        exact Submodule.smul_mem _ c (Submodule.neg_mem _
          (bond_sum_lie_mem h₂ u (sum_sub_strict_mem_one h₂ h)))

theorem satisfies_of_both_obstructed (p : Parameters)
    (span : Both (splitBond p)) (obs : Obstructed (splitBond p)) :
    Satisfies (periodic.family p) := by
  let h := splitBond p
  let hd : 0 < 3 := by decide
  let inj := span.injective
  refine ⟨8, by decide, fun N hN h₈ Q hQ3 hcomm => ?_⟩
  change Op (Fin 3) (Fin N) at Q
  change Q ∈ Chain.rangeLE (Fin 3) .periodic N 3 at hQ3
  change ⁅hamiltonian .periodic p N, Q⁆ ∈ Chain.rangeLE (Fin 3) .periodic N 2 at hcomm
  change Q ∈ Chain.rangeLE (Fin 3) .periodic N 2
  have h₆ : 6 ≤ N := by omega
  have h₂ : 2 ≤ N := by omega
  have h₃ : 3 ≤ N := by omega
  have hH : hamiltonian .periodic p N = Chain.translationSum .periodic h₂ h :=
    ((splitBond_generates p).2 N hN h₂).symm
  rw [hH] at hcomm
  let T := physicalExtensions N hd (strict h) inj
  let H := Chain.translationSum .periodic h₂ h
  let W : Density 3 N 3 := fun _ => internalBracket h (string h 1)
  let C := charge h 1 h₃
  obtain ⟨A, rfl⟩ := (mem_range_iff_assemble (by omega) h₃ Q).mp hQ3
  have bounded : ⁅H, assemble h₃ A⁆ ∈ localSpace 3 N 3 :=
    Chain.rangeLE_mono (by decide : 2 ≤ 3) hcomm
  have eq := (leading_iff hd (strict h) inj (n := 1) (by omega) A).mp bounded
  obtain ⟨c, hc⟩ := T.leading_multiple (top h hd 0) (AxialTR.unique span h₆) 1 (read hd A) eq
  rw [← top_iterated h hd (strict h) inj] at hc
  let B : Density 3 N 3 := A - c • (fun _ => string h 1)
  have topB : read hd B = 0 := by
    change read hd (A - _) = 0
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr hc
  have small := (assemble_lower hd (n := 1) (by omega) B).mpr topB
  obtain ⟨D, hD⟩ := (mem_range_iff_assemble (by omega) h₂ _).mp small
  have split : assemble h₃ A = c • C + assemble h₂ D := by
    rw [hD]
    change assemble h₃ A = c • assemble h₃ _ + assemble h₃ (A - _)
    rw [map_sub, map_smul, add_sub_cancel]
  have hlow : assemble h₃ (c • W) + ⁅H, assemble h₂ D⁆ ∈ localSpace 3 N 2 := by
    rw [map_smul, ← show ⁅H, C⁆ = assemble h₃ W from charge_lie h 1 (by omega),
      ← lie_smul, ← lie_add, ← split]
    exact hcomm
  have correction := (cancel_iff hd (strict h) inj (n := 0) h₆ D (c • W)).mp hlow
  have quotient : (T.corrections 0).mkQ (read hd (c • W)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨read hd D, correction⟩
  rw [map_smul, map_smul] at quotient
  have cZero := (smul_eq_zero.mp quotient).resolve_right
    (internal_nonzero hd (strict h) inj (nonzero_base_of_both span obs h₆) 0)
  rw [split, cZero, zero_smul, zero_add]
  exact assemble_mem_range h₂ D

/-! ### 2. Scalar shift invariance for `Both` and `Obstructed` -/

private theorem cut_add_scalar (h : Bond) (s : ℂ) (i j : Fin 3) :
    cut (h + s • (1 : Bond)) i j = cut h i j := by
  have hb : ∀ a b : Fin 3, block (h + s • (1 : Bond)) a b =
      block h a b + if a = b then s • (1 : Site) else 0 := by
    intro a b; ext x y
    by_cases hab : a = b <;> by_cases hxy : x = y <;>
      simp [block, hab, hxy, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [cut, hb]
  · simp [cut, hij, hb]

private theorem mirror_add_scalar (h : Bond) (s : ℂ) :
    Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.mirror
        (h + s • (1 : Bond)) =
      Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.mirror h +
        s • (1 : Bond) := by
  ext x y
  simp only [Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.mirror,
    Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have iff : (![x 1, x 0] : Fin 2 → Fin 3) = ![y 1, y 0] ↔ x = y := by
    constructor
    · intro h; funext i; fin_cases i
      · exact congrFun h 1
      · exact congrFun h 0
    · rintro rfl; rfl
  simp [iff]

theorem both_add_scalar {h : Bond} (span : Both h) (s : ℂ) : Both (h + s • (1 : Bond)) := by
  have acc : ∀ {A : Bond} {G : Site}, Access A G → Access (A + s • (1 : Bond)) G := by
    intro A G hA X
    obtain ⟨U, hU⟩ := hA X
    exact ⟨U, fun Q V f => hU Q V fun i j => by simpa [cut_add_scalar] using f i j⟩
  refine ⟨⟨dipole_rigid, fun i => acc (span.left.read i)⟩,
    ⟨dipole_rigid, fun i => ?_⟩⟩
  rw [mirror_add_scalar]
  exact acc (span.right.read i)

private theorem lie_add_scalar_left (X Y : Triple) (s : ℂ) :
    ⁅X + s • (1 : Triple), Y⁆ = ⁅X, Y⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

private theorem lie_add_scalar_right (X Y : Triple) (s : ℂ) :
    ⁅X, Y + s • (1 : Triple)⁆ = ⁅X, Y⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

theorem obstructed_add_scalar {h : Bond} (obs : Obstructed h) (s : ℂ) :
    Obstructed (h + s • (1 : Bond)) := by
  intro D low
  have hl : leftBond (h + s • (1 : Bond)) = leftBond h + s • (1 : Triple) := by
    simp [leftBond, Op.embed_add, Op.embed_smul, Op.embed_one]
  have hr : rightBond (h + s • (1 : Bond)) = rightBond h + s • (1 : Triple) := by
    simp [rightBond, Op.embed_add, Op.embed_smul, Op.embed_one]
  have hcub : cubic (h + s • (1 : Bond)) = cubic h := by
    unfold cubic
    rw [hl, hr, lie_add_scalar_left, lie_add_scalar_right]
    have hsum : leftBond h + s • (1 : Triple) + (rightBond h + s • (1 : Triple)) =
        (leftBond h + rightBond h) + (2 * s) • (1 : Triple) := by module
    rw [hsum, lie_add_scalar_left]
  have hgro : growth (h + s • (1 : Bond)) D D = growth h D D := by
    unfold growth
    rw [hl, hr, lie_add_scalar_left, lie_add_scalar_right]
  rw [hcub, hgro] at low
  exact obs D low

/-! ### 3. General `axialTR` complex six-parameter bond form -/

structure Weights where
  a : ℝ
  c : ℝ
  hv : ℝ
  r : ℂ
  q : ℂ
  e : ℂ

namespace Weights

def α (w : Weights) : ℂ := (w.a : ℂ) + 3 * (w.c : ℂ) + 3 * (w.hv : ℂ) / 2
def β (w : Weights) : ℂ := -(w.a : ℂ) + 3 * (w.c : ℂ) + 3 * (w.hv : ℂ) / 2
def δ (w : Weights) : ℂ := 6 * (w.c : ℂ) - 3 * (w.hv : ℂ) / 2

/-- Column action of the complex `axialTR` bond matrix (after subtracting `(-2c - h/2) • 1`). -/
def act (w : Weights) {X : Type} [Add X] [SMul ℂ X] (v : Fin 3 → Fin 3 → X) :
    Fin 3 → Fin 3 → X
  | 0, 0 => w.α • v 0 0
  | 0, 1 => star w.r • v 1 0
  | 0, 2 => w.β • v 0 2 + star w.q • v 1 1 + star w.e • v 2 0
  | 1, 0 => w.r • v 0 1
  | 1, 1 => w.q • v 0 2 + w.δ • v 1 1 + star w.q • v 2 0
  | 1, 2 => star w.r • v 2 1
  | 2, 0 => w.e • v 0 2 + w.q • v 1 1 + w.β • v 2 0
  | 2, 1 => w.r • v 1 2
  | 2, 2 => w.α • v 2 2

def bond (w : Weights) : Bond :=
  Matrix.of fun s t =>
    w.act (fun i j => if s 0 = i ∧ s 1 = j then (1 : ℂ) else 0) (t 0) (t 1)

def conj (w : Weights) : Weights :=
  ⟨w.a, w.c, w.hv, star w.r, star w.q, star w.e⟩

theorem mirror_bond (w : Weights) :
    Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.mirror w.bond =
      w.conj.bond := by
  ext s t
  simp only [Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.mirror,
    Matrix.of_apply, bond, conj]
  generalize s 0 = i, s 1 = j, t 0 = k, t 1 = l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [act, α, β, δ]

theorem left_act (w : Weights) (i j k : Fin 3) :
    leftBond w.bond *ᵥ ket i j k = w.act (fun x y => ket x y k) i j := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply]
  fin_cases i <;> fin_cases j <;> by_cases h : s 2 = k <;>
    simp [bond, act, ket_apply, h]

theorem right_act (w : Weights) (i j k : Fin 3) :
    rightBond w.bond *ᵥ ket i j k = w.act (ket i) j k := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply]
  fin_cases j <;> fin_cases k <;> by_cases h : s 0 = i <;>
    simp [bond, act, ket_apply, h]

theorem spanning (w : Weights) (ha : w.a ≠ 0) (hB : w.r + w.q ≠ 0) :
    Spanning w.bond dipole := by
  have c := cut_access w.bond
  have hBs : star w.r + star w.q ≠ 0 := by
    rw [← star_add]
    exact star_ne_zero.mpr hB
  have ha2 : (2 * (w.a : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha)
  refine ⟨dipole_rigid, fun i => ?_⟩
  fin_cases i
  · apply ((c 1 0).add (c 2 1)).normalize hBs
    ext x y
    fin_cases x <;> fin_cases y <;> simp [cut, block, bond, act, dipole]
    ring
  · apply ((c 0 1).add (c 1 2)).normalize hB
    ext x y
    fin_cases x <;> fin_cases y <;> simp [cut, block, bond, act, dipole]
    ring
  · apply (c 0 0).normalize ha2
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [cut, block, bond, act, dipole]
    · simp only [α, β]; ring
    · simp only [α, β]; ring
  · exact scalar_access _ ⟨0, by simp [dipole]⟩
  · exact scalar_access _ ⟨0, by simp [dipole]⟩

theorem both (w : Weights) (ha : w.a ≠ 0) (hB : w.r + w.q ≠ 0) : Both w.bond := by
  refine ⟨w.spanning ha hB, ?_⟩
  rw [mirror_bond]
  exact w.conj.spanning ha (by simpa [conj, ← star_add] using star_ne_zero.mpr hB)

/-! ### 4. Exact zero-`D` `delta` equations and universal obstructions -/

def value (w : Weights) (D : Bond) (i j k l m n : Fin 3) : ℂ :=
  ((cubic w.bond) *ᵥ ket l m n) ![i, j, k] +
    (⁅block w.bond i l, block (Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.mirror D) k n⁆ j m -
      ⁅block D i l, block (Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.mirror w.bond) k n⁆ j m)

def delta (w : Weights) (D : Bond) (i j k l m n : Fin 3) : ℂ :=
  w.value D i j k l m n -
    (if i = l then w.value D 2 j k 2 m n else 0) -
    (if k = n then w.value D i j 2 l m 2 else 0) +
    (if i = l ∧ k = n then w.value D 2 j 2 2 m 2 else 0)

theorem difference (w : Weights) (D : Bond)
    (low : Short (cubic w.bond + growth w.bond D D)) (i j k l m n : Fin 3) :
    w.delta D i j k l m n = 0 := by
  obtain ⟨U, V, eq⟩ := low
  have ev (i j k l m n : Fin 3) :
      w.value D i j k l m n =
        (if k = n then U ![i, j] ![l, m] else 0) + (if i = l then V ![j, k] ![m, n] else 0) := by
    have e := congrFun (congrFun eq ![i, j, k]) ![l, m, n]
    rw [Matrix.add_apply, growth, Matrix.sub_apply,
      Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.middle,
      Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.middle] at e
    rw [value, ket, Matrix.mulVec_single_one, Matrix.col_apply, e, Matrix.add_apply]
    simp [leftBond_apply, rightBond_apply]
    rfl
  by_cases a : i = l <;> by_cases b : k = n <;> simp [delta, ev, a, b]
  ring

private theorem eq1 (w : Weights) (D : Bond)
    (low : Short (cubic w.bond + growth w.bond D D)) :
    4 * (w.a : ℂ) * w.e * star w.e + 2 * (w.a : ℂ) * w.q * star w.q -
      4 * (w.a : ℂ) * w.r * star w.r + 18 * (w.c : ℂ) * w.q * star w.q = 0 := by
  have h1 := w.difference D low 0 0 1 0 0 1
  simp only [delta, value, ↓reduceIte, cubic, Ring.lie_def,
    Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, left_act, right_act, act] at h1
  simp only [ket_apply, Matrix.sub_apply, Matrix.mul_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, block,
    Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.mirror,
    Matrix.of_apply, bond, act, α, β, δ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, and_self, and_false,
    false_and, ↓reduceIte] at h1
  linear_combination h1

private theorem eq2 (w : Weights) (D : Bond)
    (low : Short (cubic w.bond + growth w.bond D D)) :
    2 * (w.a : ℂ) * w.e * w.q + 6 * (w.c : ℂ) * w.e * w.q + 12 * w.e * (w.hv : ℂ) * w.q -
      2 * w.e ^ 2 * star w.q - 4 * w.q * w.r ^ 2 + 2 * w.q ^ 3 = 0 := by
  have h1 := w.difference D low 0 2 2 2 1 1
  have h2 := w.difference D low 0 0 2 1 1 0
  simp only [delta, value, ↓reduceIte, Fin.reduceEq, sub_zero, cubic, Ring.lie_def,
    Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, left_act, right_act, act] at h1 h2
  simp only [ket_apply, Matrix.sub_apply, Matrix.mul_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, block,
    Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.mirror,
    Matrix.of_apply, bond, act, α, β, δ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, and_self, and_false,
    false_and, ↓reduceIte] at h1 h2
  linear_combination h1 - h2

private theorem eq3 (w : Weights) (D : Bond)
    (low : Short (cubic w.bond + growth w.bond D D)) :
    36 * (w.a : ℂ) * (w.c : ℂ) * w.q * w.r - 4 * (w.a : ℂ) * w.e * w.q * star w.r +
      8 * (w.a : ℂ) * w.e * star w.q * w.r + 4 * (w.a : ℂ) ^ 2 * w.q * w.r +
      2 * w.q ^ 2 * star w.q * w.r - 2 * star w.q * w.r ^ 3 = 0 := by
  have h1 := w.difference D low 0 0 1 0 1 0
  have h2 := w.difference D low 0 0 2 0 1 1
  have h3 := w.difference D low 0 0 2 1 0 1
  simp only [delta, value, ↓reduceIte, Fin.reduceEq, sub_zero, cubic, Ring.lie_def,
    Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, left_act, right_act, act] at h1 h2 h3
  simp only [ket_apply, Matrix.sub_apply, Matrix.mul_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, block,
    Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.mirror,
    Matrix.of_apply, bond, act, α, β, δ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, and_self, and_false,
    false_and, ↓reduceIte] at h1 h2 h3
  linear_combination w.q * h1 - w.r * h2 - 2 * (w.a : ℂ) * h3

private theorem eq4 (w : Weights) (D : Bond)
    (low : Short (cubic w.bond + growth w.bond D D)) :
    -2 * (w.a : ℂ) * w.q ^ 2 * w.r - 18 * (w.c : ℂ) * w.q ^ 2 * w.r -
      2 * w.e * w.r ^ 2 * star w.r + 2 * w.e ^ 2 * star w.e * w.r = 0 := by
  have h1 := w.difference D low 0 1 2 0 2 1
  have h2 := w.difference D low 0 2 1 2 0 1
  have h3 := w.difference D low 0 1 2 2 0 1
  simp only [delta, value, ↓reduceIte, Fin.reduceEq, sub_zero, cubic, Ring.lie_def,
    Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, left_act, right_act, act] at h1 h2 h3
  simp only [ket_apply, Matrix.sub_apply, Matrix.mul_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, block,
    Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.mirror,
    Matrix.of_apply, bond, act, α, β, δ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, and_self, and_false,
    false_and, ↓reduceIte] at h1 h2 h3
  linear_combination w.e * h1 + w.r * h2 + 2 * (w.a : ℂ) * h3

private theorem eq5 (w : Weights) (D : Bond)
    (low : Short (cubic w.bond + growth w.bond D D)) :
    -36 * (w.a : ℂ) * (w.c : ℂ) * w.q * w.r + 2 * (w.a : ℂ) * w.e * w.q * star w.r -
      4 * (w.a : ℂ) * w.e * star w.q * w.r - 2 * (w.a : ℂ) ^ 2 * w.q * w.r +
      18 * (w.c : ℂ) * w.e * w.q * star w.r - 162 * (w.c : ℂ) ^ 2 * w.q * w.r +
      2 * w.q * w.r ^ 2 * star w.r - 2 * w.q ^ 3 * star w.r = 0 := by
  have h1 := w.difference D low 1 1 2 1 2 1
  have h2 := w.difference D low 0 2 1 1 1 1
  have h3 := w.difference D low 0 2 2 1 2 1
  simp only [delta, value, ↓reduceIte, Fin.reduceEq, sub_zero, cubic, Ring.lie_def,
    Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, left_act, right_act, act] at h1 h2 h3
  simp only [ket_apply, Matrix.sub_apply, Matrix.mul_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, block,
    Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.mirror,
    Matrix.of_apply, bond, act, α, β, δ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, and_self, and_false,
    false_and, ↓reduceIte] at h1 h2 h3
  linear_combination w.q * h1 + w.r * h2 - ((w.a : ℂ) + 9 * (w.c : ℂ)) * h3

private theorem eq13_c0_q0 (w : Weights) (hc : w.c = 0) (hq : w.q = 0) (D : Bond)
    (low : Short (cubic w.bond + growth w.bond D D)) :
    2 * (w.r * star w.r) * (2 * (w.a : ℂ) ^ 2 + w.e * star w.e) = 0 := by
  have h1 := w.difference D low 1 2 1 2 1 1
  have h2 := w.difference D low 1 2 0 2 1 0
  have h3 := w.difference D low 2 1 1 1 2 1
  have h4 := w.difference D low 2 1 0 1 2 0
  simp only [delta, value, ↓reduceIte, Fin.reduceEq, sub_zero, cubic, Ring.lie_def,
    Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, left_act, right_act, act] at h1 h2 h3 h4
  simp only [ket_apply, Matrix.sub_apply, Matrix.mul_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, block,
    Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial.mirror,
    Matrix.of_apply, bond, act, α, β, δ, hc, hq, star_zero, Complex.ofReal_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] at h1 h2 h3 h4
  linear_combination star w.r * (2 * h1 - h2) + w.r * (2 * h3 - h4)

/-- Obstruction covering `sw1`, `sw4`, and `sw6` (`e = 0`). -/
theorem obstructed_of_e_zero (w : Weights) (ha : w.a ≠ 0) (hB : w.r + w.q ≠ 0) (he : w.e = 0) :
    Obstructed w.bond := by
  intro D low
  have e1 := w.eq1 D low
  have e2 := w.eq2 D low
  have e4 := w.eq4 D low
  simp only [he, star_zero] at e1 e2 e4
  have haC : (w.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hr : w.r ≠ 0 := by
    intro hr0
    rw [hr0] at e2 hB
    have hq3 : w.q ^ 3 = 0 := by linear_combination e2 / 2
    have hq0 : w.q = 0 := by
      by_contra hqne
      exact pow_ne_zero 3 hqne hq3
    exact hB (by simp [hq0])
  have hq : w.q ≠ 0 := by
    intro hq0
    rw [hq0, star_zero] at e1
    have hrr : (w.a : ℂ) * (w.r * star w.r) = 0 := by linear_combination -e1 / 4
    have hprod : w.r * star w.r = 0 := (mul_eq_zero.mp hrr).resolve_left haC
    exact hr ((mul_eq_zero.mp hprod).resolve_right (star_ne_zero.mpr hr))
  have hac : ((w.a : ℂ) + 9 * (w.c : ℂ)) * (w.q ^ 2 * w.r) = 0 := by linear_combination -e4 / 2
  have hac0 : (w.a : ℂ) + 9 * (w.c : ℂ) = 0 :=
    (mul_eq_zero.mp hac).resolve_right (mul_ne_zero (pow_ne_zero 2 hq) hr)
  have hrr : (w.a : ℂ) * (w.r * star w.r) = 0 := by
    linear_combination -e1 / 4 + w.q * star w.q * hac0 / 2
  have hprod : w.r * star w.r = 0 := (mul_eq_zero.mp hrr).resolve_left haC
  exact hr ((mul_eq_zero.mp hprod).resolve_right (star_ne_zero.mpr hr))

/-- Obstruction covering `sw2` and `sw5` (`q = r ≠ 0`, `e ≠ 0`). -/
theorem obstructed_of_q_eq_r (w : Weights) (ha : w.a ≠ 0) (hr : w.r ≠ 0)
    (hqr : w.q = w.r) (he : w.e ≠ 0) : Obstructed w.bond := by
  intro D low
  have e3 := w.eq3 D low
  have e4 := w.eq4 D low
  rw [hqr] at e3 e4
  have hprod : 4 * (w.a : ℂ) * w.r * (w.e ^ 2 * star w.e) = 0 := by
    linear_combination w.r * e3 + 2 * (w.a : ℂ) * e4
  have haC : (w.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hne : 4 * (w.a : ℂ) * w.r * (w.e ^ 2 * star w.e) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) haC) hr)
      (mul_ne_zero (pow_ne_zero 2 he) (star_ne_zero.mpr he))
  exact hne hprod

/-- Obstruction covering `sw3` (`c = 0`, `e ≠ 0`). -/
theorem obstructed_of_c_zero (w : Weights) (ha : w.a ≠ 0) (hc : w.c = 0) (he : w.e ≠ 0) :
    Obstructed w.bond := by
  intro D low
  have haC : (w.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have e1 := w.eq1 D low
  rw [hc, Complex.ofReal_zero] at e1
  have hnorm : 2 * (w.r * star w.r) = 2 * (w.e * star w.e) + w.q * star w.q := by
    have hmul : 2 * (w.a : ℂ) * (2 * (w.r * star w.r) - (2 * (w.e * star w.e) + w.q * star w.q)) = 0 := by
      linear_combination -e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) haC))
  have hnormR : 2 * Complex.normSq w.r = 2 * Complex.normSq w.e + Complex.normSq w.q := by
    have hc' : ((2 * Complex.normSq w.r : ℝ) : ℂ) =
        ((2 * Complex.normSq w.e + Complex.normSq w.q : ℝ) : ℂ) := by
      push_cast
      simpa only [Complex.star_def, Complex.mul_conj] using hnorm
    exact Complex.ofReal_injective hc'
  have hr : w.r ≠ 0 := by
    intro hr0
    rw [hr0, Complex.normSq_zero] at hnormR
    have hepos : 0 < Complex.normSq w.e := Complex.normSq_pos.mpr he
    have hqnn : 0 ≤ Complex.normSq w.q := Complex.normSq_nonneg w.q
    linarith
  by_cases hq : w.q = 0
  · have h13 := w.eq13_c0_q0 hc hq D low
    have hpos : (2 * (w.a : ℂ) ^ 2 + w.e * star w.e) ≠ 0 := by
      have heq : 2 * (w.a : ℂ) ^ 2 + w.e * star w.e =
          ((2 * w.a ^ 2 + Complex.normSq w.e : ℝ) : ℂ) := by
        push_cast; rw [Complex.star_def, Complex.mul_conj]
      rw [heq]
      have ha2 : 0 < w.a ^ 2 := sq_pos_of_ne_zero ha
      have henn : 0 ≤ Complex.normSq w.e := Complex.normSq_nonneg w.e
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    have hne : 2 * (w.r * star w.r) * (2 * (w.a : ℂ) ^ 2 + w.e * star w.e) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hr (star_ne_zero.mpr hr))) hpos
    exact hne h13
  · have e3 := w.eq3 D low
    have e4 := w.eq4 D low
    have e5 := w.eq5 D low
    rw [hc, Complex.ofReal_zero] at e3 e4 e5
    have hqeq : w.e * star w.q = -2 * (w.a : ℂ) * w.q := by
      have hm : w.r * w.q * (w.e * star w.q + 2 * (w.a : ℂ) * w.q) = 0 := by
        linear_combination -e4 - w.e * w.r * hnorm
      have hz := (mul_eq_zero.mp hm).resolve_left (mul_ne_zero hr hq)
      linear_combination hz
    have hqeq_conj : star w.e * w.q = -2 * (w.a : ℂ) * star w.q := by
      have hst := congrArg star hqeq
      simpa [star_mul, Complex.star_def, mul_comm, mul_left_comm, mul_assoc] using hst
    have he4a : w.e * star w.e = 4 * (w.a : ℂ) ^ 2 := by
      have hm : (w.q * star w.q) * (w.e * star w.e - 4 * (w.a : ℂ) ^ 2) = 0 := by
        linear_combination (star w.e * w.q) * hqeq - 2 * (w.a : ℂ) * w.q * hqeq_conj
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left
        (mul_ne_zero hq (star_ne_zero.mpr hq)))
    have hfact : 2 * (w.q ^ 2 - w.r ^ 2) * (star w.q * w.r - 2 * w.q * star w.r) = 0 := by
      linear_combination e3 + 2 * e5
    have hqr_ne : star w.q * w.r - 2 * w.q * star w.r ≠ 0 := by
      intro hz
      have h1 : star w.q * w.r = 2 * w.q * star w.r := sub_eq_zero.mp hz
      have h2 := congrArg star h1
      simp only [star_mul, star_star, star_ofNat] at h2
      have h3 : 3 * (star w.q * w.r) = 0 := by linear_combination -(2 * h2 + h1)
      exact (mul_ne_zero (by norm_num) (mul_ne_zero (star_ne_zero.mpr hq) hr)) h3
    have hq2r2 : w.q ^ 2 = w.r ^ 2 := by
      have hm := (mul_eq_zero.mp hfact).resolve_right hqr_ne
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (by norm_num))
    have hreq : w.e * star w.r = -3 * (w.a : ℂ) * w.r := by
      have hm : 4 * (w.a : ℂ) * w.q * (w.e * star w.r + 3 * (w.a : ℂ) * w.r) = 0 := by
        linear_combination -e3 + 8 * (w.a : ℂ) * w.r * hqeq + 2 * star w.q * w.r * hq2r2
      have hz := (mul_eq_zero.mp hm).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) haC) hq)
      linear_combination hz
    have hreq_conj : star w.e * w.r = -3 * (w.a : ℂ) * star w.r := by
      have hst := congrArg star hreq
      simpa [star_mul, Complex.star_def, mul_comm, mul_left_comm, mul_assoc] using hst
    have he9a : w.e * star w.e = 9 * (w.a : ℂ) ^ 2 := by
      have hm : (w.r * star w.r) * (w.e * star w.e - 9 * (w.a : ℂ) ^ 2) = 0 := by
        linear_combination (star w.e * w.r) * hreq - 3 * (w.a : ℂ) * w.r * hreq_conj
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left
        (mul_ne_zero hr (star_ne_zero.mpr hr)))
    have ha0 : 5 * (w.a : ℂ) ^ 2 = 0 := by linear_combination he4a - he9a
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 haC) ha0

end Weights

/-! ### 5. Identification of `splitBond p` on `axialTR p` -/

private def axialTRMatrix (a b0 b1 c d0 d1 e0 e1 : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![b0,  b1, 0,   0, 0,  0,  0,   0;
    -b1,  b0, 0,   0, 0,  0,  0,   0;
      0,   0, a,   0, 0,  0,  0,   0;
      0,   0, 0,  e0, 0, e1,  0,   0;
      0,   0, 0,   0, c,  0,  0,   0;
      0,   0, 0, -e1, 0, e0,  0,   0;
      0,   0, 0,   0, 0,  0, d0, -d1;
      0,   0, 0,   0, 0,  0, d1,  d0]

private theorem axialTR_eq_matrix {p : Parameters} (hp : axialTR p) :
    p.K = axialTRMatrix (p.K 2 2) (p.K 0 0) (p.K 0 1) (p.K 4 4)
      (p.K 7 7) (p.K 7 6) (p.K 3 3) (p.K 3 5) := by
  obtain ⟨h01, h76, h35, hoff, _⟩ := hp
  have hK11 : p.K 1 1 = p.K 0 0 := (Prod.mk.inj h01).1.symm
  have hK10 : p.K 1 0 = -p.K 0 1 := by linarith [(Prod.mk.inj h01).2]
  have hK66 : p.K 6 6 = p.K 7 7 := (Prod.mk.inj h76).1.symm
  have hK67 : p.K 6 7 = -p.K 7 6 := by linarith [(Prod.mk.inj h76).2]
  have hK55 : p.K 5 5 = p.K 3 3 := (Prod.mk.inj h35).1.symm
  have hK53 : p.K 5 3 = -p.K 3 5 := by linarith [(Prod.mk.inj h35).2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
    | exact hoff _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | simp [axialTRMatrix, hK11, hK10, hK66, hK67, hK55, hK53]

def ofParams (p : Parameters) : Weights :=
  let B : ℂ := (p.K 0 0 : ℂ) + I * (p.K 0 1 : ℂ)
  let D : ℂ := (p.K 7 7 : ℂ) + I * (p.K 7 6 : ℂ)
  let E : ℂ := (p.K 3 3 : ℂ) + I * (p.K 3 5 : ℂ)
  ⟨p.K 2 2, p.K 4 4, p.v 4, B + D, B - D, 2 * E⟩

theorem splitBond_eq_ofParams {p : Parameters} (hp : axialTR p) :
    splitBond p = (ofParams p).bond +
      (-2 * (p.K 4 4 : ℂ) - (p.v 4 : ℂ) / 2) • (1 : Bond) := by
  have hK := axialTR_eq_matrix hp
  have hv : p.v = diagonalField 0 (p.v 4) := by
    funext i
    by_cases hi : i = 4
    · subst hi; rfl
    · rw [hp.2.2.2.2 i hi]; fin_cases i <;> first | rfl | contradiction
  have sq : spinAmplitude ^ 2 = (1 / 2 : ℂ) := by
    rw [spinAmplitude, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext s u
  have eq : s = u ↔ s 0 = u 0 ∧ s 1 = u 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h₀, h₁⟩; funext i; fin_cases i <;> assumption
  rw [split_entry, hK, hv, bondCoeff_rows, spinEntry_table]
  simp only [Weights.bond, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
    smul_eq_mul, eq]
  generalize s 0 = i, s 1 = k, u 0 = j, u 1 = l
  fin_cases i <;> fin_cases j <;>
    norm_num [siteCoeff, spinEntry_table, axialTRMatrix, diagonalField] <;>
    fin_cases k <;> fin_cases l <;>
    simp [ofParams, Weights.act, Weights.α, Weights.β, Weights.δ] <;>
    ring_nf <;> norm_num [sq, Complex.I_sq] <;> ring

theorem pair_ne_zero_iff_complex (x y : ℝ) :
    (x, y) ≠ (0, 0) ↔ ((x : ℂ) + I * (y : ℂ)) ≠ 0 := by
  constructor
  · intro h hz
    apply h
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
    exact Prod.ext (by linarith) (by linarith)
  · intro h hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact h (by simp)

theorem both_of_activeDipoles {p : Parameters} (hp : activeDipoles p) :
    Both (splitBond p) := by
  obtain ⟨hax, ha, hB⟩ := hp
  rw [splitBond_eq_ofParams hax]
  refine both_add_scalar (Weights.both (ofParams p) ha ?_) _
  have hBc : ((p.K 0 0 : ℂ) + I * (p.K 0 1 : ℂ)) ≠ 0 :=
    (pair_ne_zero_iff_complex _ _).mp hB
  change ((p.K 0 0 : ℂ) + I * (p.K 0 1 : ℂ) + ((p.K 7 7 : ℂ) + I * (p.K 7 6 : ℂ))) +
    ((p.K 0 0 : ℂ) + I * (p.K 0 1 : ℂ) - ((p.K 7 7 : ℂ) + I * (p.K 7 6 : ℂ))) ≠ 0
  have heq : ((p.K 0 0 : ℂ) + I * (p.K 0 1 : ℂ) + ((p.K 7 7 : ℂ) + I * (p.K 7 6 : ℂ))) +
      ((p.K 0 0 : ℂ) + I * (p.K 0 1 : ℂ) - ((p.K 7 7 : ℂ) + I * (p.K 7 6 : ℂ))) =
      2 * ((p.K 0 0 : ℂ) + I * (p.K 0 1 : ℂ)) := by ring
  rw [heq]
  exact mul_ne_zero (by norm_num) hBc

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability.ActiveDipoles
