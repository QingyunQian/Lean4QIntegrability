import Lean4QIntegrability.Criteria.ThreeLocalConservedQuantity.Examples
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Strings
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open Lean4QIntegrability Lean4QIntegrability.ThreeLocalConservedQuantity
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse
open HokkyoNonintegrability (IsStrictPart Orthogonal TranslationInvariant)
open scoped MatrixOrder ComplexOrder
namespace ReviewChecks

def refApplicable : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic =>
  2 ≤ H.dim ∧
  (∀ (M : ℕ), ∃ (N : ℕ), N ∈ H.sizes ∧ M ≤ N) ∧
  (∀ (N : ℕ) (hN : N ∈ H.sizes),
    (H.hamiltonian N hN).IsHermitian ∧
    (∀ (a : Fin N), Op.embed (Chain.shift a (le_refl N)) (H.hamiltonian N hN) = H.hamiltonian N hN) ∧
    H.hamiltonian N hN ∈ Chain.rangeLE (Fin H.dim) .periodic N 2) ∧
  (∃ (h : Op (Fin H.dim) (Fin 2)),
    h.IsHermitian ∧
    (∀ (N : ℕ) (hN : N ∈ H.sizes) (h₂ : 2 ≤ N),
      H.hamiltonian N hN = Chain.translationSum .periodic h₂ h) ∧
    h ∉ Chain.rangeLE (Fin H.dim) .periodic 2 1)

def refProperty : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic =>
  ∃ (B : ℕ), 6 ≤ B ∧
    ∀ (N : ℕ) (hN : N ∈ H.sizes) (_ : B ≤ N),
      ∃ (Q : Op (Fin H.dim) (Fin N)),
        Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 3 ∧
        Q ∉ Chain.rangeLE (Fin H.dim) .periodic N 2 ∧
        Q.IsHermitian ∧ Commute (H.hamiltonian N hN) Q

private theorem strictIff {d : ℕ} (h : Op (Fin d) (Fin 2)) :
    (∃ u, IsStrictPart h u ∧ u ≠ 0) ↔ h ∉ Chain.rangeLE (Fin d) .periodic 2 1 := by
  classical
  let V := Fin 2 → Fin d
  let S := Chain.rangeLE (Fin d) .periodic 2 1
  constructor
  · rintro ⟨u, ⟨res, perp⟩, nz⟩ mem
    have hu : u ∈ S := by simpa using S.sub_mem mem res
    exact nz (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (perp u hu))
  · intro hn
    let _ : NormedAddCommGroup (Matrix V V ℂ) :=
      (1 : Matrix V V ℂ).toMatrixNormedAddCommGroup V Matrix.PosDef.one
    let _ : InnerProductSpace ℂ (Matrix V V ℂ) :=
      (1 : Matrix V V ℂ).toMatrixInnerProductSpace V Matrix.PosSemidef.one
    let p : S := S.orthogonalProjectionOnto h
    refine ⟨h - p, ⟨?_, ?_⟩, ?_⟩
    · simp
    · intro T hT
      have per := S.sub_starProjection_mem_orthogonal h
      have ortho := (Submodule.mem_orthogonal _ _).mp per T hT
      change ((h - p) * 1 * T.conjTranspose).trace = 0 at ortho
      rw [Matrix.mul_one, Matrix.trace_mul_comm] at ortho
      exact ortho
    · intro same
      exact hn (sub_eq_zero.mp same ▸ p.property)

private theorem rangeAtOne {d : ℕ} (X : Op (Fin d) (Fin 1)) :
    X ∈ Chain.rangeLE (Fin d) .periodic 1 2 := by
  let e := Chain.shift (0 : Fin 1) (le_refl 1)
  have he := embed_eq_self e (fun i => Subsingleton.elim _ _) X
  rw [← he]
  exact Chain.embed_shift_mem_rangeLE (le_refl 1) (by decide)
    (show (0 : Fin 1) ∈ Boundary.periodic.starts 1 1 by simp [Boundary.starts]) X

/-- A rotation permutes the starting sites of the bonds in the translation sum. -/
private theorem bondSumFixed {d N : ℕ} (hN : 2 ≤ N) (h : Op (Fin d) (Fin 2)) (k : ℕ) :
    Op.embed (rot N k) (Chain.translationSum .periodic hN h) =
      Chain.translationSum .periodic hN h := by
  let ρ := rot N k
  let f := fun j : Fin N => Op.embed (Chain.shift j hN) h
  let perm := Equiv.ofBijective ρ ⟨ρ.injective, Finite.surjective_of_injective ρ.injective⟩
  have entry (j : Fin N) : Op.embed ρ (f j) = f (ρ j) := by
    change Op.embed (rot N k) (Op.embed (Chain.shift j hN) h) =
      Op.embed (Chain.shift (Chain.offset j k) hN) h
    rw [Op.embed_embed, shift_trans_rot]
  change Op.embed ρ (∑ j, f j) = ∑ j, f j
  rw [Op.embed_sum]
  simp only [entry]
  exact Equiv.sum_comp perm f

private theorem fixedImpliesInvariant {d N : ℕ} (A : Op (Fin d) (Fin N))
    (fixed : Op.embed (rot N 1) A = A) : TranslationInvariant A := by
  let ρ := rot N 1
  have surj : Function.Surjective ρ := Finite.surjective_of_injective ρ.injective
  intro s t
  change A (s ∘ ρ) (t ∘ ρ) = A s t
  change Op.embed ρ A = A at fixed
  have entry := congrArg (fun X : Op (Fin d) (Fin N) => X s t) fixed
  simpa only [Op.embed_apply, ite_eq_left (show ∀ i, (∀ a, ρ a ≠ i) → s i = t i from
    fun i hi => by obtain ⟨a, ha⟩ := surj i; exact (hi a ha).elim)] using entry

private theorem shift_eq_rot {N : ℕ} (a : Fin N) : Chain.shift a (le_refl N) = rot N a.val :=
  Function.Embedding.ext fun i => Fin.ext (by simp [Chain.offset, Nat.add_comm])

private def zWord (k : ℕ) : PauliWord k := fun _ => .Z

private theorem zzAbove : (zWord 2).matrix ∉ Chain.rangeLE (Fin 2) .periodic 2 1 := by
  intro small
  have above : ¬ (zWord 2).Within 1 := by
    rintro (zero | ⟨j, covering⟩)
    · exact (by decide : (zWord 2) 0 ≠ .I) (zero 0)
    · have eq (i : Fin 2) : i = j := by
        obtain ⟨a, ha, e⟩ := covering i (by decide : Pauli.Z ≠ .I)
        obtain rfl : a = 0 := by omega
        simpa using e
      exact (by decide : (0 : Fin 2) ≠ 1) ((eq 0).trans (eq 1).symm)
  have impossible := PauliWord.coeff_eq_zero_of_not_within small (zWord 2) above
  simp at impossible

private theorem zCommute {N m k : ℕ} (a b : Fin N) :
    Commute (placed a (zWord m)).matrix (placed b (zWord k)).matrix := by
  let u := placed a (zWord m)
  let v := placed b (zWord k)
  change u.matrix * v.matrix = v.matrix * u.matrix
  rw [PauliWord.matrix_mul, PauliWord.matrix_mul]
  have phase (i : Fin N) : (u i).phase (v i) = (v i).phase (u i) := by
    simp only [u, v, placed, zWord]
    split_ifs <;> rfl
  have combine (i : Fin N) : (u i).combine (v i) = (v i).combine (u i) := by
    simp only [u, v, placed, zWord]
    split_ifs <;> rfl
  rw [show u.phase v = v.phase u from Finset.prod_congr rfl fun i _ => phase i,
    show u.combine v = v.combine u from funext combine]

/-- The common density of the independent audit's family is Z ⊗ Z. -/
private noncomputable def zzFamily : ChainFamily .periodic where
  dim := 2
  sizes := {N | 2 ≤ N}
  positive _ large := by change 2 ≤ _ at large; omega
  hamiltonian _ large := Chain.translationSum .periodic large (zWord 2).matrix

private theorem zzSum {N : ℕ} (hN : 2 ≤ N) : zzFamily.hamiltonian N hN =
    ∑ j : Fin N, (placed j (zWord 2)).matrix := by
  simp [zzFamily, Chain.translationSum, Boundary.starts, embed_shift_matrix]

theorem zzCandidate : criterion.applicable zzFamily ∧ criterion.property zzFamily := by
  constructor
  · obtain ⟨u, strict, nz⟩ := (strictIff _).mpr zzAbove
    refine ⟨le_rfl, fun M => ⟨M + 2, by change 2 ≤ M + 2; omega, by omega⟩,
      ?_, (zWord 2).matrix, u, ⟨PauliString.toOp_isHermitian _, fun _ _ _ => rfl⟩, strict, nz⟩
    intro N hN
    refine ⟨?_, fixedImpliesInvariant _ (bondSumFixed hN (zWord 2).matrix 1)⟩
    rw [zzSum hN]
    exact Finset.sum_induction _ Matrix.IsHermitian (fun _ _ ha hb => ha.add hb)
      Matrix.isHermitian_zero fun j _ => PauliString.toOp_isHermitian _
  · refine ⟨6, le_rfl, ?_⟩
    intro N hN large
    let j : Fin N := ⟨0, by omega⟩
    let w := zWord 3
    let Q := (placed j w).matrix
    refine ⟨Q, PauliString.toOp_isHermitian _, ⟨?_, ?_⟩, ?_⟩
    · change Q ∈ Chain.rangeLE (Fin 2) .periodic N 3
      rw [show Q = Op.embed (Chain.shift j (by omega : 3 ≤ N)) w.matrix from
        (embed_shift_matrix j _ w).symm]
      exact Chain.embed_shift_mem_rangeLE (by omega) le_rfl (Finset.mem_univ j) w.matrix
    · rw [zzSum hN]
      exact Commute.sum_left _ _ _ fun i _ => zCommute i j
    · intro small
      have short : ¬ OpenWithin w 2 := fun fit => by
        exact (by decide : ¬ (2 : Fin 3).val < (0 : Fin 3).val + 2)
          (fit 0 2 (by decide) (by decide))
      have zero := coeff_placed_zero small j w (by omega) short
      simp [Q] at zero

theorem applicableIff (H : ChainFamily .periodic) : criterion.applicable H ↔ refApplicable H := by
  constructor
  · rintro ⟨dim, unbounded, symm, h, u, ⟨herm, sums⟩, strict, nz⟩
    refine ⟨dim, unbounded, ?_, h, herm, fun N hN h₂ => (sums N hN h₂).symm,
      (strictIff h).mp ⟨u, strict, nz⟩⟩
    intro N hN
    refine ⟨(symm N hN).1, ?_⟩
    by_cases h₂ : 2 ≤ N
    · rw [← sums N hN h₂]
      exact ⟨fun a => shift_eq_rot a ▸ bondSumFixed h₂ h a.val,
        Chain.translationSum_mem_rangeLE h₂ (le_refl 2) h⟩
    · have hp := H.positive N hN
      obtain rfl : N = 1 := by omega
      exact ⟨fun a => embed_eq_self _ (fun i => Subsingleton.elim _ _) _, rangeAtOne _⟩
  · rintro ⟨dim, unbounded, symm, h, herm, sums, above⟩
    obtain ⟨u, strict, nz⟩ := (strictIff h).mpr above
    refine ⟨dim, unbounded, ?_, h, u, ⟨herm, fun N hN h₂ => (sums N hN h₂).symm⟩, strict, nz⟩
    intro N hN
    refine ⟨(symm N hN).1, fixedImpliesInvariant _ ?_⟩
    by_cases h₂ : 2 ≤ N
    · rw [sums N hN h₂]
      exact bondSumFixed h₂ h 1
    · have hp := H.positive N hN
      obtain rfl : N = 1 := by omega
      exact embed_eq_self _ (fun i => Subsingleton.elim _ _) _

theorem propertyIff (H : ChainFamily .periodic) : criterion.property H ↔ refProperty H := by
  constructor
  · rintro ⟨B, bound, charges⟩
    refine ⟨B, bound, fun N hN hB => ?_⟩
    obtain ⟨Q, herm, ⟨small, commutes⟩, above⟩ := charges N hN hB
    exact ⟨Q, small, above, herm, commutes⟩
  · rintro ⟨B, bound, charges⟩
    refine ⟨B, bound, fun N hN hB => ?_⟩
    obtain ⟨Q, small, above, herm, commutes⟩ := charges N hN hB
    exact ⟨Q, herm, ⟨small, commutes⟩, above⟩

theorem finiteExceptions {H : ChainFamily .periodic} (finite : (exceptionalSizes H).Finite) :
    criterion.property H := of_finite_exceptions finite

theorem cofinalExceptions {H : ChainFamily .periodic} (cofinal : ∀ M : ℕ, ∃ N ∈ exceptionalSizes H, M ≤ N) :
    ¬ criterion.property H := not_of_cofinal_exceptions cofinal

end ReviewChecks
