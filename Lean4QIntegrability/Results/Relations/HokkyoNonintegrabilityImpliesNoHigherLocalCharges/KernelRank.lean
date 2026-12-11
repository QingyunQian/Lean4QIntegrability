module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.MarkedGrowth
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The strict-bond injectivity assumption gives a left inverse for the
vertically stacked left boundary matrices and a right inverse for the
horizontal right boundary matrices of the full generating density. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Highest

open LocalCoordinates EndWords EndpointTables
attribute [local instance] LieRing.ofAssociativeRing
variable {d : ℕ} {h u : Op (Fin d) (Fin 2)}

private theorem top_same (hd : 0 < d) (strict : HokkyoNonintegrability.IsStrictPart h u)
    (w : Fin 2 → Letter d) (h0 : w 0 ≠ .inl ()) (h1 : w 1 ≠ .inl ()) :
    coeff (siteBasis hd) w u = coeff (siteBasis hd) w h := by
  have low := (mem_range_iff (siteBasis hd) (siteBasis_unit hd) (h - u) 1).mp strict.1
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply low
  rintro (all | ⟨j, fits⟩)
  · exact h0 (all 0)
  · obtain ⟨p,hp,ep⟩ := fits 0 h0
    obtain ⟨q,hq,eq⟩ := fits 1 h1
    have epq : p = q := by omega
    exact (by decide : (0 : Fin 2) ≠ 1) (ep.trans ((epq ▸ eq).symm))

private theorem left_expansion (hd : 0 < d) (H : Op (Fin d) (Fin 2)) (M : Site d) (a z : Letter d) :
    coeff (siteBasis hd) (pair a z) (leftPair H M) =
      ∑ w : Fin 2 → Letter d, coeff (siteBasis hd) w H *
        ((siteBasis hd).repr (siteBasis hd (w 0)) a *
         (siteBasis hd).repr (siteBasis hd (w 1) * M - M * siteBasis hd (w 1)) z) := by
  conv_lhs => rw [← reconstruct (siteBasis hd) H]
  simp only [leftPair_eq, sum_lie, smul_lie, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [← leftPair_eq, word, leftPair_coeff]

private theorem right_expansion (hd : 0 < d) (H : Op (Fin d) (Fin 2)) (M : Site d) (z a : Letter d) :
    coeff (siteBasis hd) (pair z a) (rightPair H M) =
      ∑ w : Fin 2 → Letter d, coeff (siteBasis hd) w H *
        ((siteBasis hd).repr (M * siteBasis hd (w 0) - siteBasis hd (w 0) * M) z *
         (siteBasis hd).repr (siteBasis hd (w 1)) a) := by
  conv_lhs => rw [← reconstruct (siteBasis hd) H]
  simp only [rightPair_eq, lie_sum, lie_smul, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [← rightPair_eq, word, rightPair_coeff]

private theorem left_filtered (hd : 0 < d) (strict : HokkyoNonintegrability.IsStrictPart h u)
    (M : Site d) (x z : Letter d) :
    coeff (siteBasis hd) (pair x z) (leftPair u M) =
      if x = .inl () then 0 else coeff (siteBasis hd) (pair x z) (leftPair h M) := by
  classical
  by_cases unit : x = .inl ()
  · subst x
    rw [ite_eq_left rfl, left_expansion]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : w 0 = .inl ()
    · rw [strict_coeff_unit hd strict w 0 hw, zero_mul]
    · simp [hw]
  · rw [ite_eq_right unit, left_expansion, left_expansion]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h0 : w 0 = x
    · by_cases h1 : w 1 = .inl ()
      · simp [h1]
      · rw [top_same hd strict w (h0 ▸ unit) h1]
    · simp [h0]

private theorem right_filtered (hd : 0 < d) (strict : HokkyoNonintegrability.IsStrictPart h u)
    (M : Site d) (z x : Letter d) :
    coeff (siteBasis hd) (pair z x) (rightPair u M) =
      if x = .inl () then 0 else coeff (siteBasis hd) (pair z x) (rightPair h M) := by
  classical
  by_cases unit : x = .inl ()
  · subst x
    rw [ite_eq_left rfl, right_expansion]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : w 1 = .inl ()
    · rw [strict_coeff_unit hd strict w 1 hw, zero_mul]
    · simp [hw]
  · rw [ite_eq_right unit, right_expansion, right_expansion]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h1 : w 1 = x
    · by_cases h0 : w 0 = .inl ()
      · simp [h0]
      · rw [top_same hd strict w h0 (h1 ▸ unit)]
    · simp [h1]

private noncomputable def accumulate (v : StrictIndex d → ℂ) : Traceless d := ∑ j, v j • strictBasis d j

private theorem eq_zero_of_accumulate {v : StrictIndex d → ℂ} (e : accumulate v = 0) : v = 0 := by
  funext j
  have eq := congrArg ((strictBasis d).coord j) e
  simpa [accumulate, Module.Basis.coord_apply, Finset.sum_apply, Finsupp.single_apply] using eq

private theorem leftPair_accumulate (hd : 0 < d) (v : StrictIndex d → ℂ) :
    leftPair h (accumulate v).val = ∑ j, v j • leftPair h (siteBasis hd (.inr j)) := by
  simp only [leftPair_eq, siteBasis_strict]
  change endpointMap h 1 (∑ j, v j • strictBasis d j) = _
  rw [map_sum]
  simp only [map_smul]
  rfl

private theorem rightPair_accumulate (hd : 0 < d) (v : StrictIndex d → ℂ) :
    rightPair h (accumulate v).val = ∑ j, v j • rightPair h (siteBasis hd (.inr j)) := by
  have reverse (X : Traceless d) : rightPair h X.val = -endpointMap h 0 X := by
    rw [rightPair_eq, ← lie_skew]; rfl
  simp only [siteBasis_strict, reverse, smul_neg, Finset.sum_neg_distrib, accumulate,
    map_sum, map_smul]

private theorem pair_ext_zero (hd : 0 < d) (A : Op (Fin d) (Fin 2))
    (eq : ∀ a b, coeff (siteBasis hd) (pair a b) A = 0) : A = 0 := by
  rw [← reconstruct (siteBasis hd) A]
  apply Finset.sum_eq_zero
  intro w _
  have split : w = pair (w 0) (w 1) := by funext i; fin_cases i <;> rfl
  rw [split, eq, zero_smul]

theorem left_inverse (hd : 0 < d) (strict : HokkyoNonintegrability.IsStrictPart h u)
    (inj : HokkyoNonintegrability.InjectiveInteraction u) :
    ∃ U : Matrix (StrictIndex d) (Letter d × StrictIndex d) ℂ, U * vertical (leftKernel hd h) = 1 := by
  let L := vertical (leftKernel hd h)
  have ker (v : StrictIndex d → ℂ) (zero : L.mulVec v = 0) : v = 0 := by
    apply eq_zero_of_accumulate
    apply (endpointMap_injective inj 1)
    rw [map_zero]
    change ⁅u,Op.site (accumulate v).val 1⁆ = 0
    rw [← leftPair_eq]
    apply pair_ext_zero hd
    intro x z
    rw [left_filtered hd strict]
    cases x with
    | inl a => cases a; rfl
    | inr i =>
      simp only [reduceCtorEq, ite_false, leftPair_accumulate hd, map_sum, map_smul, smul_eq_mul]
      simpa only [L, Matrix.mulVec, dotProduct, vertical, leftKernel, Pi.zero_apply, mul_comm] using congrFun zero (z,i)
  have full : Function.Injective L.mulVec := by
    intro x y he
    exact sub_eq_zero.mp (ker (x-y) (by rw [Matrix.mulVec_sub, he, sub_self]))
  exact Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.mulVec_injective_iff.mp full).vecMul_surjective

theorem right_inverse (hd : 0 < d) (strict : HokkyoNonintegrability.IsStrictPart h u)
    (inj : HokkyoNonintegrability.InjectiveInteraction u) :
    ∃ V : Matrix (Letter d × StrictIndex d) (StrictIndex d) ℂ, horizontal (rightKernel hd h) * V = 1 := by
  let R := horizontal (rightKernel hd h)
  have ker (v : StrictIndex d → ℂ) (zero : R.vecMul v = 0) : v = 0 := by
    apply eq_zero_of_accumulate
    apply (endpointMap_injective inj 0)
    rw [map_zero]
    have vanish : rightPair u (accumulate v).val = 0 := by
      apply pair_ext_zero hd
      intro z x
      rw [right_filtered hd strict]
      cases x with
      | inl a => cases a; rfl
      | inr i =>
        simp only [reduceCtorEq, ite_false, rightPair_accumulate hd, map_sum, map_smul, smul_eq_mul]
        exact congrFun zero (z,i)
    rw [rightPair_eq, ← lie_skew, neg_eq_zero] at vanish
    exact vanish
  have full : Function.Injective R.vecMul := by
    intro x y he
    change Matrix.vecMul x R = Matrix.vecMul y R at he
    exact sub_eq_zero.mp (ker (x-y) (by rw [Matrix.sub_vecMul, he, sub_self]))
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.vecMul_injective_iff.mp full).mulVec_surjective

noncomputable def physicalExtensions (N : ℕ) (hd : 0 < d) (strict : HokkyoNonintegrability.IsStrictPart h u)
    (inj : HokkyoNonintegrability.InjectiveInteraction u) : Extensions (Highest d N) :=
  extensions (next N) (leftKernel hd h) (rightKernel hd h) (left_inverse hd strict inj) (right_inverse hd strict inj)

theorem physical_left_injective (N : ℕ) (hd : 0 < d) (strict : HokkyoNonintegrability.IsStrictPart h u)
    (inj : HokkyoNonintegrability.InjectiveInteraction u) (n : ℕ) :
    Function.Injective ((physicalExtensions N hd strict inj).left n) := by
  obtain ⟨U, inv⟩ := left_inverse hd strict inj
  intro X Y eq
  funext s m
  have sliced (z : Letter d) : leftKernel hd h z * X s m = leftKernel hd h z * Y s m := by
    have e := congrFun (congrFun eq ((next N).symm s)) (cons z m)
    change leftKernel hd h z * X (next N ((next N).symm s)) (Fin.tail (cons z m)) =
      leftKernel hd h z * Y (next N ((next N).symm s)) (Fin.tail (cons z m)) at e
    simpa [cons] using e
  have stacked : vertical (leftKernel hd h) * X s m = vertical (leftKernel hd h) * Y s m := by
    ext ⟨z,i⟩ j
    exact congrArg (fun M : Slice (StrictIndex d) => M i j) (sliced z)
  have e := congrArg (U * ·) stacked
  simpa only [← Matrix.mul_assoc, inv, Matrix.one_mul] using e

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Highest
