module

public import Lean4QIntegrability.Core.Blockade.HSFiber
public import Lean4QIntegrability.Core.Blockade.RingCharges
public import Lean4QIntegrability.Core.Quasilocal.Energy
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # Thermodynamic independence on a single blockade ring

For an unbounded set of allowed lengths and Hermitian families that
are eventually translation sums of fixed densities, one ring of length
`2 * maxWidth + 1` tests all real directions simultaneously. The test
ring uses the densities, so it need not belong to the allowed sizes.
Independence holds precisely when the centered real Gram determinant
there is nonzero. -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Matrix Physical Filter

variable {n L : ℕ}

namespace Blockade

/-- No nonzero real coefficient vector produces a scalar operator. -/
def IndependentModScalars (X : Fin n → Phys .periodic L) : Prop :=
  ∀ v : Fin n → ℝ, v ≠ 0 → ∀ z : ℂ, ∑ a, (v a : ℂ) • X a ≠ z • 1

/-- Gram matrix for the real, normalized Hilbert–Schmidt inner product
after removal of the scalar part. There is no division by the length. -/
def centeredGram (X : Fin n → Phys .periodic L) : Matrix (Fin n) (Fin n) ℝ :=
  letI : InnerProductSpace ℝ (HSFiber L) := InnerProductSpace.complexToReal
  Matrix.gram ℝ (fun a => hsVector (centered (X a)))

theorem centeredGram_apply (X : Fin n → Phys .periodic L) (a b : Fin n) :
    centeredGram X a b = (normalizedTrace ((centered (X a))ᴴ * centered (X b))).re := by
  rw [← inner_hsVector]
  rfl

private theorem combination_zero_iff (X : Fin n → Phys .periodic L) (v : Fin n → ℝ) :
    (∑ a, v a • hsVector (centered (X a))) = 0 ↔
      ∃ z : ℂ, (∑ a, (v a : ℂ) • X a) = z • 1 := by
  let : Nonempty (Basis .periodic L) := ⟨⟨fun _ => 0, fun _ _ => Or.inl rfl⟩⟩
  let C : Phys .periodic L →ₗ[ℂ] Phys .periodic L :=
    { toFun := centered
      map_add' := by
        intro A B
        rw [centered, normalizedTrace, Matrix.trace_add, add_div, add_smul,
          centered, centered, normalizedTrace, normalizedTrace, add_sub_add_comm]
      map_smul' := centered_smul }
  have eq : ∑ a, v a • hsVector (centered (X a)) =
      hsVectorEquiv L (C (∑ a, (v a : ℂ) • X a)) := by
    simp only [map_sum, map_smul]
    simp only [Complex.coe_smul]
    rfl
  rw [eq, map_eq_zero_iff _ (hsVectorEquiv L).injective]
  change centered _ = 0 ↔ _
  constructor
  · intro h
    exact ⟨_, sub_eq_zero.mp h⟩
  · rintro ⟨z, eq⟩
    rw [eq, centered_scalar]

theorem independentModScalars_iff_linearIndependent (X : Fin n → Phys .periodic L) :
    IndependentModScalars X ↔ LinearIndependent ℝ (fun a => hsVector (centered (X a))) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h v eq a
    obtain ⟨z, hz⟩ := (combination_zero_iff X v).mp eq
    by_contra nz
    exact h v (fun e => nz (congrFun e a)) z hz
  · intro h v nv z hz
    exact nv (funext (h v ((combination_zero_iff X v).mpr ⟨z, hz⟩)))

theorem independentModScalars_iff_posDef (X : Fin n → Phys .periodic L) :
    IndependentModScalars X ↔ (centeredGram X).PosDef := by
  let : InnerProductSpace ℝ (HSFiber L) := InnerProductSpace.complexToReal
  exact (independentModScalars_iff_linearIndependent X).trans
    Matrix.posDef_gram_iff_linearIndependent.symm

theorem independentModScalars_iff_det (X : Fin n → Phys .periodic L) :
    IndependentModScalars X ↔ (centeredGram X).det ≠ 0 := by
  let : InnerProductSpace ℝ (HSFiber L) := InnerProductSpace.complexToReal
  exact (independentModScalars_iff_linearIndependent X).trans
    Matrix.det_gram_ne_zero_iff_linearIndependent.symm

variable {k : Fin n → ℕ}

/-- Evaluate the given densities on a common test ring, independently
of any choice of allowed lengths or of small-size exceptions. -/
def ringSamples (D : ∀ a, Op (Fin 2) (Fin (k a))) (fit : Finset.univ.sup k ≤ L)
    (a : Fin n) : Phys .periodic L :=
  ringSum ((Finset.le_sup (f := k) (Finset.mem_univ a)).trans fit) (D a)

private theorem combine_samples (D : ∀ a, Op (Fin 2) (Fin (k a)))
    (fit : Finset.univ.sup k ≤ L) (v : Fin n → ℝ) :
    (∑ a, (v a : ℂ) • ringSamples D fit a) =
      ringSum fit (∑ a, (v a : ℂ) • Op.embed
        (Fin.castLEEmb (Finset.le_sup (f := k) (Finset.mem_univ a))) (D a)) := by
  let T : Op (Fin 2) (Fin (Finset.univ.sup k)) →ₗ[ℂ] Phys .periodic L :=
    { toFun := ringSum fit
      map_add' := ringSum_add fit
      map_smul' := ringSum_smul fit }
  change _ = T _
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  exact congrArg ((v a : ℂ) • ·)
    (ringSum_pad (Finset.le_sup (f := k) (Finset.mem_univ a)) fit (D a)).symm

/-- The kernel modulo scalars stabilizes at the same length for all
real directions, even if the individual densities have different widths. -/
theorem ringSamples_scalar_iff {N : ℕ} (D : ∀ a, Op (Fin 2) (Fin (k a)))
    (hl : 2 * Finset.univ.sup k + 1 ≤ L) (hn : 2 * Finset.univ.sup k + 1 ≤ N)
    (v : Fin n → ℝ) :
    (∃ z : ℂ, (∑ a, (v a : ℂ) • ringSamples D (show Finset.univ.sup k ≤ L by omega) a) =
      z • 1) ↔
    ∃ z : ℂ, (∑ a, (v a : ℂ) • ringSamples D (show Finset.univ.sup k ≤ N by omega) a) =
      z • 1 := by
  rw [combine_samples, combine_samples]
  exact ringSum_scalar_iff _ hl hn

end Blockade

namespace BlockadeFamily

open Blockade

variable {H : BlockadeFamily .periodic} {Q : Fin n → H.toPhysical.OperatorFamily}
    {k : Fin n → ℕ}

private theorem sample_together (D : ∀ a, Op (Fin 2) (Fin (k a)))
    (fixed : ∀ a, ∀ᶠ N : H.toPhysical.sizes in H.toPhysical.lengthFilter, ∃ h : k a ≤ N.val,
      Q a N.val N.property = ringSum (L := N.val) h (D a)) :
    ∀ᶠ N : H.toPhysical.sizes in H.toPhysical.lengthFilter, ∃ h : 2 * Finset.univ.sup k + 1 ≤ N.val,
      (fun a => Q a N.val N.property) =
        ringSamples (L := N.val) D (show Finset.univ.sup k ≤ N.val by omega) := by
  have large : ∀ᶠ N in H.toPhysical.lengthFilter, 2 * Finset.univ.sup k + 1 ≤ N.val :=
    (H.toPhysical.eventually_length_iff _).mpr ⟨_, fun _ _ h => h⟩
  filter_upwards [large, eventually_all.mpr fixed] with N hN eq
  refine ⟨hN, ?_⟩
  funext a
  exact (eq a).choose_spec

/-- One common circumference suffices to test every real direction at
once. It may be outside the allowed sizes. Each of the given densities
need only represent its family eventually, with an individual threshold. -/
theorem independent_iff_ringSums
    (unbounded : ∀ M : ℕ, ∃ N ∈ H.sizes, M ≤ N)
    (herm : ∀ a N hN, (Q a N hN).IsHermitian)
    (D : ∀ a, Op (Fin 2) (Fin (k a)))
    (fixed : ∀ a, ∀ᶠ N : H.toPhysical.sizes in H.toPhysical.lengthFilter, ∃ h : k a ≤ N.val,
      Q a N.val N.property = ringSum (L := N.val) h (D a))
    (large : 2 * Finset.univ.sup k + 1 ≤ L) :
    H.toPhysical.Independent Q ↔
      IndependentModScalars (ringSamples D (show Finset.univ.sup k ≤ L by omega)) := by
  let : H.toPhysical.lengthFilter.NeBot := H.toPhysical.lengthFilter_neBot unbounded
  have sums (a) : H.EventuallyRingSum (Q a) := ⟨k a, D a, fixed a⟩
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  rw [((EventuallyRingSum.realCombination sums v).positiveVariance_iff unbounded
    (PhysicalChainFamily.realCombination_hermitian herm v))]
  refine (eventually_congr ?_).trans eventually_const
  filter_upwards [sample_together D fixed] with N test
  obtain ⟨hN, eq⟩ := test
  rw [← not_exists, ← not_exists]
  apply not_congr
  have value :
      H.toPhysical.realCombination Q v N.val N.property =
        ∑ a, (v a : ℂ) • ringSamples D (show Finset.univ.sup k ≤ N.val by omega) a := by
    rw [← eq]
    rfl
  rw [value]
  exact ringSamples_scalar_iff D hN large v

/-- The determinant at precisely `2 * maxWidth + 1` tests every nonzero
real combination, without separate thermodynamic limits to compute. -/
theorem independent_iff_ringGram_det
    (unbounded : ∀ M : ℕ, ∃ N ∈ H.sizes, M ≤ N)
    (herm : ∀ a N hN, (Q a N hN).IsHermitian)
    (D : ∀ a, Op (Fin 2) (Fin (k a)))
    (fixed : ∀ a, ∀ᶠ N : H.toPhysical.sizes in H.toPhysical.lengthFilter, ∃ h : k a ≤ N.val,
      Q a N.val N.property = ringSum (L := N.val) h (D a)) :
    H.toPhysical.Independent Q ↔
      (centeredGram (ringSamples (L := 2 * Finset.univ.sup k + 1) D (by omega))).det ≠ 0 :=
  (independent_iff_ringSums unbounded herm D fixed le_rfl).trans
    (independentModScalars_iff_det _)

/-- When the densities are existential, one threshold still works for
all directions at once. On each allowed ring beyond it one may test the
actual matrices of the family instead of their density presentations. -/
theorem eventually_independent_iff_modScalars
    (unbounded : ∀ M : ℕ, ∃ N ∈ H.sizes, M ≤ N)
    (herm : ∀ a N hN, (Q a N hN).IsHermitian)
    (fixed : ∀ a, H.EventuallyRingSum (Q a)) :
    ∀ᶠ N : H.toPhysical.sizes in H.toPhysical.lengthFilter,
      H.toPhysical.Independent Q ↔
        IndependentModScalars (L := N.val) (fun a => Q a N.val N.property) := by
  unfold EventuallyRingSum at fixed
  choose widths D valid using fixed
  filter_upwards [sample_together D valid] with N test
  obtain ⟨large, eq⟩ := test
  rw [eq]
  exact independent_iff_ringSums unbounded herm D valid large

theorem independent_iff_eventually_modScalars
    (unbounded : ∀ M : ℕ, ∃ N ∈ H.sizes, M ≤ N)
    (herm : ∀ a N hN, (Q a N hN).IsHermitian)
    (fixed : ∀ a, H.EventuallyRingSum (Q a)) :
    H.toPhysical.Independent Q ↔
      ∀ᶠ N : H.toPhysical.sizes in H.toPhysical.lengthFilter,
        IndependentModScalars (L := N.val) (fun a => Q a N.val N.property) := by
  let : H.toPhysical.lengthFilter.NeBot := H.toPhysical.lengthFilter_neBot unbounded
  exact eventually_const.symm.trans
    (eventually_congr (eventually_independent_iff_modScalars unbounded herm fixed))

end BlockadeFamily

end
end Lean4QIntegrability
