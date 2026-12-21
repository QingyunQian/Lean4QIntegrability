module

public import Lean4QIntegrability.Tasks.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition
import Lean4QIntegrability.Results.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition.Telescoping
import Lean4QIntegrability.Results.Relations.GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity.Basic
-- Reuse the strict projection and the self-adjointness of the candidate charge.
import all Lean4QIntegrability.Results.Relations.GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity.Basic
-- Reuse the comparison of a density with its strict part at the marked words.
import all Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.KernelRank
-- Reuse the nonvanishing top of the bond commutator.
import all Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.FiniteReduction

/-! Under Hokkyo's two structural assumptions every conserved operator of exact range
three is a multiple of the bond commutator sum plus a two-site correction. Translation
averaging on one long ring gives a single correction, and the same correction works on
every ring because conservation is the vanishing of a translation sum. -/

namespace Lean4QIntegrability.Results.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition

open HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Highest
open HokkyoNonintegrabilityImpliesNoHigherLocalCharges.PhysicalStrings
open HokkyoNonintegrabilityImpliesNoHigherLocalCharges.FiniteReduction
open HokkyoNonintegrabilityImpliesNoHigherLocalCharges.LocalCoordinates
open GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity
  (isStrictPart_strictPart strictPart_isHermitian charge_isHermitian)
open HokkyoNonintegrability (IsStrictPart InjectiveInteraction)
open GeneralizedReshetikhinCondition (strictPart)
open ReshetikhinCondition (leftBond rightBond)
open Subwindow (within embed_within)
attribute [local instance] LieRing.ofAssociativeRing

variable {d N : ℕ}

/-- Two densities with the same coefficients at the words marked on both sites have
the same strict part. -/
private theorem strict_unique (hd : 0 < d) {h h' u u' : Op (Fin d) (Fin 2)}
    (strict : IsStrictPart h u) (strict' : IsStrictPart h' u')
    (same : ∀ w : Fin 2 → Letter d, w 0 ≠ .inl () → w 1 ≠ .inl () →
      coeff (siteBasis hd) w h = coeff (siteBasis hd) w h') : u = u' := by
  rw [← reconstruct (siteBasis hd) u, ← reconstruct (siteBasis hd) u']
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  by_cases h0 : w 0 = .inl ()
  · rw [strict_coeff_unit hd strict w 0 h0, strict_coeff_unit hd strict' w 0 h0]
  by_cases h1 : w 1 = .inl ()
  · rw [strict_coeff_unit hd strict w 1 h1, strict_coeff_unit hd strict' w 1 h1]
  rw [top_same hd strict w h0 h1, top_same hd strict' w h0 h1, same w h0 h1]

/-- Two densities with the same periodic sum on a ring of at least four sites have the
same coefficients at the words marked on both sites. -/
private theorem marked_coeff_eq (hd : 0 < d) (room : 4 ≤ N) {h h' : Op (Fin d) (Fin 2)}
    (eq : Chain.translationSum .periodic (by omega : 2 ≤ N) h =
      Chain.translationSum .periodic (by omega : 2 ≤ N) h')
    (w : Fin 2 → Letter d) (h0 : w 0 ≠ .inl ()) (h1 : w 1 ≠ .inl ()) :
    coeff (siteBasis hd) w h = coeff (siteBasis hd) w h' := by
  have zero : assemble (by omega : 1 + 1 ≤ N) (fun _ : Fin N => h - h') = 0 := by
    simp only [assemble, LinearMap.coe_mk, AddHom.coe_mk, Op.embed_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr eq
  have top := (assemble_lower_iff (siteBasis hd) (siteBasis_unit hd) (k := 1) (by omega) _).mp
    (zero ▸ Submodule.zero_mem _) ⟨0, by omega⟩ w h0 h1
  rw [map_sub] at top
  exact sub_eq_zero.mp top

/-- On one sufficiently long ring a conserved operator of range at most three is a
multiple of the bond commutator sum plus a site-dependent two-site correction. -/
private theorem boost_form {h u : Op (Fin d) (Fin 2)} (hd : 0 < d)
    (strict : IsStrictPart h u) (inj : InjectiveInteraction u) (room : 8 ≤ N)
    (unique : ∀ X : Highest d N 0, (physicalExtensions N hd strict inj).right 0 X =
      (physicalExtensions N hd strict inj).left 0 X → ∃ c : ℂ, X = c • top h hd 0)
    (Q : Op (Fin d) (Fin N)) (localQ : Q ∈ localSpace d N 3)
    (conserved : ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h, Q⁆ = 0) :
    ∃ (c : ℂ) (D : Density d N 2),
      Q = c • PhysicalStrings.charge h 1 (by omega : 1 + 2 ≤ N) +
        assemble (by omega : 2 ≤ N) D := by
  let T := physicalExtensions N hd strict inj
  let fits : 3 ≤ N := by omega
  obtain ⟨A, rfl⟩ := (mem_range_iff_assemble (by omega) fits Q).mp localQ
  have bounded : ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h, assemble fits A⁆ ∈
      localSpace d N 3 := conserved ▸ Submodule.zero_mem _
  have eq := (leading_iff hd strict inj (n := 1) (by omega) A).mp bounded
  obtain ⟨c, hc⟩ := T.leading_multiple (top h hd 0) unique 1 (read hd A) eq
  rw [← top_iterated h hd strict inj] at hc
  let B : Density d N 3 := A - c • (fun _ => string h 1)
  have topB : read hd B = 0 := by
    change read hd (A - _) = 0
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr hc
  have small := (assemble_lower hd (n := 1) (by omega) B).mpr topB
  obtain ⟨D, hD⟩ := (mem_range_iff_assemble (by omega) (by omega : 2 ≤ N) _).mp small
  refine ⟨c, D, ?_⟩
  rw [hD]
  change assemble fits A = c • assemble fits _ + assemble fits (A - _)
  rw [map_sub, map_smul, add_sub_cancel]

/-- What the commutator with the bond sum contributes on three sites for a two-site
density: the two end extensions and the internal bond. -/
private noncomputable def flux (h : Op (Fin d) (Fin 2)) :
    Op (Fin d) (Fin 2) →ₗ[ℂ] Op (Fin d) (Fin 3) where
  toFun X := growLeft h X - growRight h X +
    Op.embed (within 0 (by omega : 0 + 2 ≤ 3)) (internalBracket h X)
  map_add' X Y := by
    simp only [growLeft, growRight, internalBracket, Op.embed_add, lie_add, add_lie,
      Finset.sum_add_distrib]
    abel
  map_smul' c X := by
    simp only [growLeft, growRight, internalBracket, Op.embed_smul, lie_smul, smul_lie,
      ← Finset.smul_sum, RingHom.id_apply, smul_sub, smul_add]

/-- The commutator of the bond sum with a candidate is the sum of a three-site density. -/
private theorem lie_candidate (room : 4 ≤ N) (h : Op (Fin d) (Fin 2)) (c : ℂ)
    (D : Density d N 2) :
    ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h,
        c • PhysicalStrings.charge h 1 (by omega : 1 + 2 ≤ N) + assemble (by omega : 2 ≤ N) D⁆ =
      assemble (by omega : 3 ≤ N) (fun j => c • internalBracket h (string h 1) +
        (growLeft h (D (next N j)) - growRight h (D j) +
          Op.embed (within 0 (by omega : 0 + 2 ≤ 3)) (internalBracket h (D j)))) := by
  rw [lie_add, lie_smul, charge_lie h 1 (by omega),
    hamiltonian_lie_assemble (n := 1) (by omega) h D,
    ← assemble_within_zero (by omega : 2 + 1 ≤ N) (fun j => internalBracket h (D j)),
    ← map_smul, ← map_add, ← map_add]
  rfl

/-- Summing the conservation equation of one ring over all starts gives a single
two-site correction, and it is conserved on every ring of at least four sites. -/
private theorem uniform_correction (hd : 0 < d) {N₀ : ℕ} (room : 6 ≤ N₀)
    (h : Op (Fin d) (Fin 2)) {c : ℂ} (hc : c ≠ 0) (D : Density d N₀ 2)
    (conserved : ⁅Chain.translationSum .periodic (by omega : 2 ≤ N₀) h,
      c • PhysicalStrings.charge h 1 (by omega : 1 + 2 ≤ N₀) +
        assemble (by omega : 2 ≤ N₀) D⁆ = 0) :
    ∃ A : Op (Fin d) (Fin 2), ∀ {N : ℕ} (large : 4 ≤ N),
      ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h,
        PhysicalStrings.charge h 1 (by omega : 1 + 2 ≤ N) +
          Chain.translationSum .periodic (by omega : 2 ≤ N) A⁆ = 0 := by
  let W := internalBracket h (string h 1)
  have scale : (N₀ : ℂ) * c ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (by omega : N₀ ≠ 0)) hc
  let A := ((N₀ : ℂ) * c)⁻¹ • ∑ s, D s
  refine ⟨A, fun {N} large => ?_⟩
  rw [lie_candidate (by omega) h c D] at conserved
  have total := translationSum_total_eq_zero hd (siteBasis_unit hd) 3 (by omega) (by omega) _
    conserved (by omega : 3 ≤ N)
  have sum : (∑ s, (c • W + (growLeft h (D (next N₀ s)) - growRight h (D s) +
      Op.embed (within 0 (by omega : 0 + 2 ≤ 3)) (internalBracket h (D s))))) =
      ((N₀ : ℂ) * c) • (W + flux h A) := by
    rw [smul_add, ← map_smul, smul_smul, mul_inv_cancel₀ scale, one_smul, map_sum,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_smul,
      Nat.cast_smul_eq_nsmul]
    congr 1
    simp only [flux, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [(next N₀).sum_comp fun s => growLeft h (D s)]
  rw [sum, translationSum_smul] at total
  have zero := (smul_eq_zero.mp total).resolve_left scale
  have key := lie_candidate large h 1 (fun _ => A)
  rw [one_smul] at key
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · rw [← zero]
    simp only [flux, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
    rfl

/-- Replacing the density by its strict part changes the bond commutator sum by the sum
of a fixed two-site operator. -/
private theorem cubic_strict (hd : 0 < d) {h u : Op (Fin d) (Fin 2)}
    (strict : IsStrictPart h u) :
    ∃ G : Op (Fin d) (Fin 2), ∀ {N : ℕ} (fits : 3 ≤ N),
      PhysicalStrings.charge h 1 (by omega : 1 + 2 ≤ N) =
        Chain.translationSum .periodic fits (string u 1) +
          Chain.translationSum .periodic (by omega : 2 ≤ N) G := by
  let X := string h 1 - string u 1
  have low (w : Fin 2 → Letter d) (h0 : w 0 ≠ .inl ()) (h1 : w 1 ≠ .inl ()) :
      coeff (siteBasis hd) w (h - u) = 0 := by
    rw [map_sub, top_same hd strict w h0 h1, sub_self]
  have form : X = growLeft h (h - u) + growRight u (h - u) := by
    simp only [X, ← string_left h 0, ← string_left u 0, string_zero, growLeft, growRight,
      Op.embed_sub, lie_sub, sub_lie]
    abel
  have top (v : Fin 3 → Letter d) (first : v 0 ≠ .inl ()) (last : v (Fin.last 2) ≠ .inl ()) :
      coeff (siteBasis hd) v X = 0 := by
    cases ha : v 0 with
    | inl a => exact (first ha).elim
    | inr a =>
      cases hb : v (Fin.last 2) with
      | inl b => exact (last hb).elim
      | inr b =>
        rw [← labels_eq ha hb, form, map_add, left_coeff, right_coeff]
        have left (c : StrictIndex d) :
            coeff (siteBasis hd) (labels c (Fin.tail (Fin.init (Fin.tail v))) b) (h - u) = 0 :=
          low _ (by simp) fun e => absurd ((labels_last c _ b).symm.trans e) (by simp)
        have right (c : StrictIndex d) :
            coeff (siteBasis hd) (labels a (Fin.init (Fin.init (Fin.tail v))) c) (h - u) = 0 :=
          low _ (by simp) fun e => absurd ((labels_last a _ c).symm.trans e) (by simp)
        simp [left, right]
  refine ⟨dropFirst (siteBasis hd) (.inl ()) X + dropLast (siteBasis hd) (.inl ()) X,
    fun {N} fits => ?_⟩
  have parts := split (siteBasis_unit hd) X top
  rw [translationSum_add, ← translationSum_within_one fits, ← translationSum_within_zero fits,
    ← translationSum_add, ← parts, ← translationSum_add, add_sub_cancel]
  rfl

/-- The bond commutator of the criterion is the first physical string. -/
private theorem string_one (u : Op (Fin d) (Fin 2)) :
    string u 1 = ⁅leftBond u, rightBond u⁆ := by
  rw [← string_right u 0, string_zero, growRight, leftBond, rightBond]
  congr 2 <;> ext i <;> fin_cases i <;> rfl

private theorem translationSum_conjTranspose {k : ℕ} (fits : k ≤ N) (X : Op (Fin d) (Fin k)) :
    (Chain.translationSum .periodic fits X).conjTranspose =
      Chain.translationSum .periodic fits X.conjTranspose := by
  simp only [Chain.translationSum, Matrix.conjTranspose_sum, Op.embed_conjTranspose]

/-- Under Hokkyo's structural assumptions, a periodic chain family with a self-adjoint
conserved quantity of exact range three on every long allowed ring satisfies the
generalized Reshetikhin condition. -/
public theorem periodic :
    Tasks.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition.periodic := by
  rintro H ⟨-, scope⟩ applicable ⟨B₃, -, charges⟩
  refine ⟨(GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity.periodic).2
    H trivial applicable, ?_⟩
  obtain ⟨B₂, -, twoTest⟩ := twoLocalQuotient_iff scope
  obtain ⟨dim, unbounded, symm, h₀, u₀, density₀, strict₀, inj₀, -⟩ := scope
  have hd : 0 < H.dim := by omega
  intro h density
  let u := strictPart h
  have strict : IsStrictPart h u := isStrictPart_strictPart dim h
  obtain ⟨N₀, allowed, large⟩ := unbounded (max (max B₂ B₃) 8)
  have sum₀ := density.2 N₀ allowed (by omega)
  have same : u₀ = u := strict_unique hd strict₀ strict
    (marked_coeff_eq hd (by omega) ((density₀.2 N₀ allowed (by omega)).trans sum₀.symm))
  have inj : InjectiveInteraction u := same ▸ inj₀
  obtain ⟨Q, -, ⟨localQ, comm⟩, exact⟩ := charges N₀ allowed (by omega)
  have unique := base_unique hd strict inj (N := N₀) (by omega) (by
    intro X low bounded
    rw [sum₀] at bounded ⊢
    exact ((twoTest N₀ allowed (by omega) X).mp ⟨low, bounded⟩).exists)
  obtain ⟨c, D, form⟩ := boost_form hd strict inj (by omega) unique Q localQ
    (by rw [sum₀]; exact comm.lie_eq)
  have hc : c ≠ 0 := by
    rintro rfl
    apply exact
    rw [form, zero_smul, zero_add]
    exact assemble_mem_range _ D
  obtain ⟨A₁, correction⟩ := uniform_correction hd (by omega) h hc D
    (by rw [← form, sum₀]; exact comm.lie_eq)
  obtain ⟨G, cubic⟩ := cubic_strict hd strict
  let A₂ := Complex.I • (G + A₁)
  refine ⟨(2 : ℂ)⁻¹ • (A₂ + A₂.conjTranspose), ?_, 6, le_rfl, fun N hN hB => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    simp
  · intro Q
    have three : 3 ≤ N := by omega
    have two : 2 ≤ N := by omega
    have sumN := density.2 N hN two
    let S := Chain.translationSum .periodic three ⁅leftBond u, rightBond u⁆
    let X := Complex.I • S + Chain.translationSum .periodic two A₂
    have eqX : X = Complex.I • (PhysicalStrings.charge h 1 (by omega : 1 + 2 ≤ N) +
        Chain.translationSum .periodic two A₁) := by
      simp only [X, S, A₂]
      rw [cubic three, string_one, translationSum_smul, translationSum_add, smul_add, smul_add,
        smul_add]
      abel
    have commX : Commute (H.hamiltonian N hN) X := by
      rw [commute_iff_lie_eq, eqX, lie_smul, ← sumN, correction (by omega), smul_zero]
    have hermH := (symm N hN).1
    have hermS : (Complex.I • S).conjTranspose = Complex.I • S := by
      have zero := charge_isHermitian three (strictPart_isHermitian density.1)
        (Matrix.isHermitian_zero (α := ℂ) (n := Fin 2 → Fin H.dim))
      simpa [GeneralizedReshetikhinCondition.charge, Chain.translationSum, S] using zero.eq
    have adjX : X.conjTranspose =
        Complex.I • S + Chain.translationSum .periodic two A₂.conjTranspose := by
      rw [Matrix.conjTranspose_add, hermS, translationSum_conjTranspose]
    have commXh : Commute (H.hamiltonian N hN) X.conjTranspose := by
      have e := congrArg Matrix.conjTranspose commX.eq
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hermH.eq] at e
      exact e.symm
    have eqQ : Q = (2 : ℂ)⁻¹ • (X + X.conjTranspose) := by
      rw [adjX]
      simp only [Q, X, S, GeneralizedReshetikhinCondition.charge, translationSum_smul,
        translationSum_add]
      module
    refine ⟨?_, ?_, ?_⟩
    · exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Chain.translationSum_mem_rangeLE three le_rfl _))
        (Chain.rangeLE_mono (by decide : 2 ≤ 3) (Chain.translationSum_mem_rangeLE _ le_rfl _))
    · intro mem
      have top : Complex.I • S ∈ Chain.rangeLE (Fin H.dim) .periodic N 2 :=
        (Submodule.add_mem_iff_left _ (Chain.translationSum_mem_rangeLE _ le_rfl _)).mp mem
      have low : S ∈ Chain.rangeLE (Fin H.dim) .periodic N 2 := by
        simpa [smul_smul] using Submodule.smul_mem _ (-Complex.I) top
      have strictU : IsStrictPart u u :=
        ⟨by rw [sub_self]; exact Submodule.zero_mem _, strict.2⟩
      apply FiniteReduction.top_one_nonzero hd strictU inj dim (N := N) (by omega)
      apply (assemble_lower hd (n := 1) (by omega) (fun _ => string u 1)).mp
      rw [string_one]
      exact low
    · rw [eqQ]
      exact (commX.add_right commXh).smul_right _

end Lean4QIntegrability.Results.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition
