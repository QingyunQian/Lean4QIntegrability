module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The seventeen leaves of the uniform spin-half nearest-neighbor classification
partition the complete space of real exchange matrices and uniform fields. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.Classification

open Lean4QIntegrability.SpinHalfNearestNeighbor

/-- The catalog's leaf subdomains, in order of exchange rank on each symmetry stratum. -/
inductive Domain where
  | freeSpins | isingLongitudinal | isingTransverse | isingMixed
  | xyNormalField | xyInPlaneComponent | xxx | xxzAxialField | xxzOffAxisField
  | xyzZeroField | xyzNonzeroField
  | chiralPlanarNormalField | chiralRankOneInPlaneField | rankTwoDifferentKernels
  | chiralRankTwoInPlaneField | chiralFullRankAxial | chiralFullRankNonaxial
  deriving DecidableEq

/-- Membership uses the predicates of the registered Lean model. -/
def Domain.Contains : Domain → Parameters → Prop
  | .freeSpins => Lean4QIntegrability.SpinHalfNearestNeighbor.freeSpins
  | .isingLongitudinal => Lean4QIntegrability.SpinHalfNearestNeighbor.isingLongitudinal
  | .isingTransverse => Lean4QIntegrability.SpinHalfNearestNeighbor.isingTransverse
  | .isingMixed => Lean4QIntegrability.SpinHalfNearestNeighbor.isingMixed
  | .xyNormalField => Lean4QIntegrability.SpinHalfNearestNeighbor.xyNormalField
  | .xyInPlaneComponent => Lean4QIntegrability.SpinHalfNearestNeighbor.xyInPlaneComponent
  | .xxx => Lean4QIntegrability.SpinHalfNearestNeighbor.xxx
  | .xxzAxialField => Lean4QIntegrability.SpinHalfNearestNeighbor.xxzAxialField
  | .xxzOffAxisField => Lean4QIntegrability.SpinHalfNearestNeighbor.xxzOffAxisField
  | .xyzZeroField => Lean4QIntegrability.SpinHalfNearestNeighbor.xyzZeroField
  | .xyzNonzeroField => Lean4QIntegrability.SpinHalfNearestNeighbor.xyzNonzeroField
  | .chiralPlanarNormalField => Lean4QIntegrability.SpinHalfNearestNeighbor.chiralPlanarNormalField
  | .chiralRankOneInPlaneField => Lean4QIntegrability.SpinHalfNearestNeighbor.chiralRankOneInPlaneField
  | .rankTwoDifferentKernels => Lean4QIntegrability.SpinHalfNearestNeighbor.rankTwoDifferentKernels
  | .chiralRankTwoInPlaneField => Lean4QIntegrability.SpinHalfNearestNeighbor.chiralRankTwoInPlaneField
  | .chiralFullRankAxial => Lean4QIntegrability.SpinHalfNearestNeighbor.chiralFullRankAxial
  | .chiralFullRankNonaxial => Lean4QIntegrability.SpinHalfNearestNeighbor.chiralFullRankNonaxial

private abbrev Matrix3 := Matrix (Fin 3) (Fin 3) ℝ

private theorem rank_nullity (A : Matrix3) :
    A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 3 := by
  simpa [Matrix.rank] using A.mulVecLin.finrank_range_add_finrank_ker

/-- Two null planes in real three-space meet in a nonzero vector, including when
the field vanishes and cannot serve as the common normal. -/
private theorem common_null_of_rank_one {A : Matrix3} (h : A.rank = 1) :
    ∃ n ≠ 0, A.mulVec n = 0 ∧ A.transpose.mulVec n = 0 := by
  let K := LinearMap.ker A.mulVecLin
  let L := LinearMap.ker A.transpose.mulVecLin
  have dk : Module.finrank ℝ K = 2 := by
    have d : A.rank + Module.finrank ℝ K = 3 := rank_nullity A
    omega
  have dl : Module.finrank ℝ L = 2 := by
    have d : A.transpose.rank + Module.finrank ℝ L = 3 := rank_nullity A.transpose
    rw [Matrix.rank_transpose] at d
    omega
  have sum := Submodule.finrank_sup_add_finrank_inf_eq K L
  have bound : Module.finrank ℝ ↥(K ⊔ L) ≤ 3 := by
    simpa using (Submodule.finrank_le (K ⊔ L))
  have ne : K ⊓ L ≠ ⊥ := by
    intro eq
    rw [eq, finrank_bot] at sum
    omega
  obtain ⟨n, hn, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨n, nz, hn.1, hn.2⟩

/-- Equality of the right and left exchange kernels. -/
def SameKernels (A : Matrix (Fin 3) (Fin 3) ℝ) :=
  ∀ v, A.mulVec v = 0 ↔ A.transpose.mulVec v = 0

/-- At rank two a shared nonzero null vector spans the null space on both sides. -/
private theorem same_kernels_of_rank_two {A : Matrix3} (h : A.rank = 2)
    {n : Fin 3 → ℝ} (nz : n ≠ 0) (hn : A.mulVec n = 0) (ht : A.transpose.mulVec n = 0) :
    SameKernels A := by
  have line (B : Matrix3) (rankB : B.rank = 2) (nullN : B.mulVec n = 0)
      (v : Fin 3 → ℝ) (hv : B.mulVec v = 0) : ∃ t : ℝ, t • n = v := by
    let K := LinearMap.ker B.mulVecLin
    have dim : Module.finrank ℝ K = 1 := by
      have d : B.rank + Module.finrank ℝ K = 3 := rank_nullity B
      omega
    obtain ⟨t, eq⟩ := exists_smul_eq_of_finrank_eq_one dim
      (x := (⟨n, nullN⟩ : K)) (fun hz => nz (congrArg Subtype.val hz)) (⟨v, hv⟩ : K)
    exact ⟨t, congrArg Subtype.val eq⟩
  intro v
  constructor
  · intro hv
    obtain ⟨t, rfl⟩ := line A h hn v hv
    simp [Matrix.mulVec_smul, ht]
  · intro hv
    obtain ⟨t, rfl⟩ := line A.transpose (by simpa using h) ht v hv
    simp [Matrix.mulVec_smul, hn]

private theorem zero_rank_iff (p : Parameters) : p.J.rank = 0 ↔ freeSpins p := by
  constructor
  · intro rank
    apply Matrix.ext
    intro i j
    by_contra ne
    have := rank_pos_iff_entry.mpr ⟨i, j, ne⟩
    omega
  · intro h
    change p.J = 0 at h
    simp [h]

private theorem in_image_of_zero {p : Parameters} (zero : p.b = 0) : fieldInImage p :=
  ⟨0, by simp [zero]⟩

private theorem field_zero_of_in_perp {p : Parameters} (inside : fieldInImage p)
    (perp : fieldPerpImage p) : p.b = 0 := by
  obtain ⟨v, hv⟩ := inside
  have orth := perp v
  rw [hv] at orth
  exact dotProduct_self_eq_zero.mp orth

private theorem nonsymmetric_of_different {p : Parameters} (h : ¬ SameKernels p.J) :
    nonsymmetricExchange p := by
  intro symm
  exact h (fun v => by rw [show p.J.transpose = p.J from symm])

private theorem planar_iff {p : Parameters} (ns : nonsymmetricExchange p) :
    chiralPlanarNormalField p ↔
      (p.J.rank = 1 ∧ p.J.mulVec p.b = 0 ∧ p.J.transpose.mulVec p.b = 0) ∨
      (p.J.rank = 2 ∧ SameKernels p.J ∧ p.J.mulVec p.b = 0) := by
  constructor
  · rintro ⟨_, n, nz, hn, ht, t, b⟩
    have notZero : p.J.rank ≠ 0 := by
      intro r
      have zero := (zero_rank_iff p).mp r
      change p.J = 0 at zero
      exact ns (by simp [symmetricExchange, zero])
    have notFull : p.J.rank ≠ 3 := fun full =>
      rank_three_iff_det_ne_zero.mp full (Matrix.exists_mulVec_eq_zero_iff.mp ⟨n, nz, hn⟩)
    have bound : p.J.rank ≤ 3 := p.J.rank_le_card_width
    rcases (by omega : p.J.rank = 1 ∨ p.J.rank = 2) with one | two
    · exact Or.inl ⟨one, by simp [b, Matrix.mulVec_smul, hn], by simp [b, Matrix.mulVec_smul, ht]⟩
    · exact Or.inr ⟨two, same_kernels_of_rank_two two nz hn ht, by simp [b, Matrix.mulVec_smul, hn]⟩
  · intro h
    refine ⟨ns, ?_⟩
    have both : p.J.mulVec p.b = 0 ∧ p.J.transpose.mulVec p.b = 0 := by
      rcases h with ⟨_, left, right⟩ | ⟨_, same, left⟩
      · exact ⟨left, right⟩
      · exact ⟨left, (same p.b).mp left⟩
    by_cases zero : p.b = 0
    · obtain ⟨n, nz, hn, ht⟩ : ∃ n ≠ 0, p.J.mulVec n = 0 ∧ p.J.transpose.mulVec n = 0 := by
        rcases h with ⟨one, _⟩ | ⟨two, same, _⟩
        · exact common_null_of_rank_one one
        · have det : p.J.det = 0 := (rank_two_iff_minor_and_det.mp two).2
          obtain ⟨n, nz, hn⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
          exact ⟨n, nz, hn, (same n).mp hn⟩
      exact ⟨n, nz, hn, ht, 0, by simp [zero]⟩
    · exact ⟨p.b, zero, both.1, both.2, 1, by simp⟩

/-- Assign a unique catalog leaf using the real exchange rank, spectrum and field. -/
noncomputable def classify (p : Parameters) : Domain := by
  classical
  exact if symmetricExchange p then
    if p.J.rank = 0 then .freeSpins
    else if p.J.rank = 1 then
      if fieldInImage p then .isingLongitudinal
      else if fieldPerpImage p then .isingTransverse else .isingMixed
    else if p.J.rank = 2 then
      if p.J.mulVec p.b = 0 then .xyNormalField else .xyInPlaneComponent
    else if distinctEigenvalues p = 1 then .xxx
    else if distinctEigenvalues p = 2 then
      if fieldOnSimpleAxis p then .xxzAxialField else .xxzOffAxisField
    else if p.b = 0 then .xyzZeroField else .xyzNonzeroField
  else if p.J.rank = 3 then
    if p.J * p.J.transpose = p.J.transpose * p.J ∧ (p.J - p.J.transpose).mulVec p.b = 0 then
      .chiralFullRankAxial else .chiralFullRankNonaxial
  else if p.J.rank = 1 then
    if p.J.mulVec p.b = 0 ∧ p.J.transpose.mulVec p.b = 0 then
      .chiralPlanarNormalField else .chiralRankOneInPlaneField
  else if SameKernels p.J then
    if p.J.mulVec p.b = 0 then .chiralPlanarNormalField else .chiralRankTwoInPlaneField
  else .rankTwoDifferentKernels

private theorem spectrum_bounds {p : Parameters} (symm : symmetricExchange p) :
    0 < distinctEigenvalues p ∧ distinctEigenvalues p ≤ 3 := by
  have herm := Matrix.isHermitian_iff_isSymm.mpr symm
  rw [distinctEigenvalues, roots_eq_image p herm]
  exact ⟨Finset.card_pos.mpr (Finset.univ_nonempty.image _), Finset.card_image_le⟩

/-- The selected leaf holds for every parameter, including singular zero-field cases. -/
theorem classify_contains (p : Parameters) : (classify p).Contains p := by
  classical
  have bound : p.J.rank ≤ 3 := p.J.rank_le_card_width
  have zero := zero_rank_iff p
  have full := rank_three_iff_det_ne_zero (A := p.J)
  by_cases symm : symmetricExchange p
  · have spectrum := spectrum_bounds symm
    have field := in_image_of_zero (p := p)
    simp only [classify, ite_eq_left symm]
    split_ifs <;> simp only [Domain.Contains, isingLongitudinal, isingTransverse, isingMixed,
      xyNormalField, xyInPlaneComponent, xxx, xxzAxialField, xxzOffAxisField, xyzZeroField, xyzNonzeroField] <;> grind
  · have nonzero : p.J.rank ≠ 0 := by
      intro r
      have eq : p.J = 0 := zero.mp r
      exact symm (by simp [symmetricExchange, eq])
    have planar := planar_iff (p := p) symm
    simp only [classify, ite_eq_right symm]
    split_ifs <;> simp only [Domain.Contains, chiralFullRankAxial, chiralFullRankNonaxial,
      chiralRankOneInPlaneField, chiralRankTwoInPlaneField, rankTwoDifferentKernels,
      nonsymmetricExchange] <;> grind [SameKernels]

/-- Membership in any registered leaf determines the value of the classifier. -/
theorem classify_eq_of_contains {p : Parameters} {d : Domain} (h : d.Contains p) :
    classify p = d := by
  classical
  cases d with
  | freeSpins =>
    have zero := (zero_rank_iff p).mpr h
    change p.J = 0 at h
    have symm : symmetricExchange p := by simp [symmetricExchange, h]
    simp [classify, symm, zero]
  | isingLongitudinal | isingMixed | xyNormalField | xyInPlaneComponent | xxx |
    xxzAxialField | xxzOffAxisField | xyzZeroField | xyzNonzeroField =>
    simp only [Domain.Contains, isingLongitudinal, isingMixed, xyNormalField, xyInPlaneComponent,
      xxx, xxzAxialField, xxzOffAxisField, xyzZeroField, xyzNonzeroField] at h
    obtain ⟨symm, r, h⟩ := h
    simp_all [classify]
  | isingTransverse =>
    obtain ⟨symm, r, perp, nz⟩ := h
    have outside : ¬ fieldInImage p := fun inside => nz (field_zero_of_in_perp inside perp)
    simp [classify, symm, r, perp, outside]
  | chiralFullRankAxial | chiralFullRankNonaxial =>
    simp only [Domain.Contains, chiralFullRankAxial, chiralFullRankNonaxial,
      nonsymmetricExchange] at h
    obtain ⟨ns, det, h⟩ := h
    have r := rank_three_iff_det_ne_zero.mpr det
    simp only [classify, ite_eq_right ns, ite_eq_left r]
    split_ifs <;> grind
  | chiralPlanarNormalField =>
    have ns : ¬ symmetricExchange p := h.1
    rcases (planar_iff ns).mp h with ⟨r, left, right⟩ | ⟨r, same, left⟩ <;> simp_all [classify]
  | chiralRankOneInPlaneField =>
    obtain ⟨ns, r, field⟩ := h
    change ¬ symmetricExchange p at ns
    simp only [classify, ite_eq_right ns, r]
    split_ifs <;> grind
  | chiralRankTwoInPlaneField =>
    obtain ⟨ns, r, same, field⟩ := h
    change ¬ symmetricExchange p at ns
    change SameKernels p.J at same
    simp [classify, ns, r, same, field]
  | rankTwoDifferentKernels =>
    obtain ⟨r, diff⟩ := h
    change ¬ SameKernels p.J at diff
    have ns : ¬ symmetricExchange p := nonsymmetric_of_different diff
    simp [classify, ns, r, diff]

/-- Every real exchange matrix and uniform field belong to exactly one catalog leaf. -/
theorem existsUnique_domain (p : Parameters) : ∃! d : Domain, d.Contains p :=
  ⟨classify p, classify_contains p, fun _ h => (classify_eq_of_contains h).symm⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.Classification
