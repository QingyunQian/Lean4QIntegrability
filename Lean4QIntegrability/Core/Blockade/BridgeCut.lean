module

public import Lean4QIntegrability.Core.Blockade.BridgeProjection
public import Lean4QIntegrability.Core.Blockade.FlipExponential

/-! # Removing at most four sites to preserve an orthogonal radius block -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Matrix MatrixPath NormedSpace
open scoped Matrix.Norms.L2Operator

namespace MatrixPath

/-- An invariant subspace of a Hermitian matrix reduces that matrix. -/
theorem hproj_commute_of_maps {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Submodule ℂ (Matrix ι ι ℂ)} {T : Matrix (ι × ι) (ι × ι) ℂ} (herm : T.IsHermitian)
    (maps : ∀ X ∈ V, ∃ Y ∈ V, T *ᵥ X.vec = Y.vec) : Commute (hproj V) T := by
  have image := hproj_mul_of_maps maps
  have adj := congrArg Matrix.conjTranspose image
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (hproj_hermitian _).eq, herm.eq, ← Matrix.mul_assoc, image] at adj
  exact adj.symm

end MatrixPath

namespace Blockade

variable {L m r : ℕ} {Q : Phys .periodic L}

/-- For each cumulative space only the two endpoints can be problematic.
Scalars and the full algebra need no cuts. -/
def centeredBoundary (L : ℕ) : ℕ → Finset (Fin L)
  | 0 => ∅
  | k + 1 => if hr : k + 1 < L / 2 then
      let i := centeredStart (L := L) (by omega) (k + 1)
      {i, Chain.offset i (2 * k + 1 + 1)}
    else ∅

theorem centeredBoundary_card (L r : ℕ) : (centeredBoundary L r).card ≤ 2 := by
  cases r with
  | zero => simp [centeredBoundary]
  | succ k =>
    rw [centeredBoundary]
    split
    · exact Finset.card_le_two
    simp

/-- To preserve a difference of consecutive projections, preserve the
two corresponding cumulative spaces. -/
def bridgeBlockCut (L r : ℕ) : Finset (Fin L) :=
  centeredBoundary L r ∪ centeredBoundary L (r - 1)

theorem bridgeBlockCut_card (L r : ℕ) : (bridgeBlockCut L r).card ≤ 4 :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (centeredBoundary_card _ _)
    (centeredBoundary_card _ _))

/-- A single gate away from both marked endpoints preserves the whole
segment algebra, whether the gate is inside or outside the interval. -/
theorem bridgeAlgebra_conjugate_away (h : m + 2 ≤ L) (i : Fin L)
    (hq : Q ∈ bridgeAlgebra h i) (p : Fin L)
    (away : p ∉ ({i, Chain.offset i (m + 1)} : Finset (Fin L))) (t : ℝ) :
    flipFactor .periodic t p * Q * (flipFactor .periodic t p)⁻¹ ∈ bridgeAlgebra h i := by
  rw [flipFactor_inv]
  by_cases interior : ∃ j : Fin m, Chain.offset i (j.val + 1) = p
  · obtain ⟨j, rfl⟩ := interior
    exact bridgeAlgebra_conjugate_inside h i hq j t
  have off : ∀ j, Chain.shift i h j ≠ p := by
    intro j eq
    apply away
    rw [← eq]
    cases j using Fin.lastCases with
    | last => exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    | cast k =>
      cases k using Fin.cases with
      | zero =>
        have zero : Chain.shift i h (Fin.castSucc 0) = i :=
          Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
        rw [zero]
        exact Finset.mem_insert_self _ _
      | succ k => exact False.elim (interior ⟨k, eq⟩)
  rw [bridgeAlgebra_conjugate_outside h i hq p off t]
  exact hq

private theorem centered_keep_one (hq : Q ∈ centeredBridgeAlgebra L r) (p : Fin L)
    (away : p ∉ centeredBoundary L r) (t : ℝ) :
    flipFactor .periodic t p * Q * (flipFactor .periodic t p)⁻¹ ∈ centeredBridgeAlgebra L r := by
  by_cases final : L / 2 ≤ r
  · rw [centeredBridgeAlgebra_terminal final]
    exact trivial
  cases r with
  | zero =>
    rw [centeredBridgeAlgebra_zero (by omega), StarSubalgebra.mem_bot] at hq
    obtain ⟨z, rfl⟩ := hq
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      flipFactor_inv, flipFactor_mul_neg]
    exact (centeredBridgeAlgebra L 0).smul_mem (centeredBridgeAlgebra L 0).one_mem z
  | succ k =>
    rw [centeredBridgeAlgebra_succ (by omega)] at hq ⊢
    rw [centeredBoundary, dite_eq_left (by omega)] at away
    exact bridgeAlgebra_conjugate_away _ _ hq p away t

/-- Any layer avoiding the two endpoints preserves the cumulative space. -/
theorem centeredBridge_conjugate_kept (hq : Q ∈ centeredBridgeAlgebra L r)
    (s : Finset (Fin L)) (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q)
    (away : ∀ p ∈ s, p ∉ centeredBoundary L r) (t : ℝ) :
    flipExponential s t * Q * (flipExponential s t)⁻¹ ∈ centeredBridgeAlgebra L r := by
  let gate := flipFactor (L := L) .periodic t
  have stable (xs : List (Fin L)) (hx : ∀ p ∈ xs, p ∉ centeredBoundary L r) :
      (xs.map gate).prod * Q * (xs.map gate).prod⁻¹ ∈ centeredBridgeAlgebra L r := by
    induction xs with
    | nil => simpa using hq
    | cons p xs ih =>
      rw [List.map_cons, List.prod_cons, Matrix.mul_inv_rev, ← mul_assoc,
        mul_assoc (gate p), mul_assoc (gate p)]
      exact centered_keep_one (ih fun q hq => hx q (List.mem_cons_of_mem p hq)) p
        (hx p List.mem_cons_self) t
  have eq : flipExponential s t = (s.toList.map gate).prod := by
    simpa only [Finset.toList_toFinset, flipExponential, gate] using
      exp_smul_flips .periodic t s.toList s.nodup_toList (by simpa using sep)
  rw [eq]
  exact stable _ (by simpa using away)

/-- The self-adjoint conjugation action of a cut layer commutes with the
orthogonal projection onto the cumulative space. -/
theorem centeredBridgeSpace_commute_kept (r : ℕ) (s : Finset (Fin L))
    (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q)
    (away : ∀ p ∈ s, p ∉ centeredBoundary L r) (t : ℝ) :
    Commute (hproj (centeredBridgeSpace L r)) (hsAd (flipExponential s t)) := by
  apply hproj_commute_of_maps
  · rw [Matrix.IsHermitian, ← hsAd_conjTranspose, (flipExponential_hermitian _ _).eq]
  intro X hX
  exact ⟨_, centeredBridge_conjugate_kept hX s sep away t, hsAd_mulVec _ X⟩

/-- Removing the union of consecutive endpoint pairs suffices for the
difference projection, including the initial and final radius. -/
theorem centeredBridgeBlocks_commute_cut (j : Fin (L / 2 + 1)) (s : Finset (Fin L))
    (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q) (t : ℝ) :
    Commute (centeredBridgeBlocks L j)
      (hsAd (flipExponential (s \ bridgeBlockCut L j.val) t)) := by
  let kept := s \ bridgeBlockCut L j.val
  have separated : ∀ p ∈ kept, ∀ q ∈ kept, p ≠ q → Chain.offset p 1 ≠ q :=
    fun p hp q hq => sep p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1
  have away (p : Fin L) (hp : p ∈ kept) : p ∉
      centeredBoundary L j.val ∪ centeredBoundary L (j.val - 1) := (Finset.mem_sdiff.mp hp).2
  have hi := centeredBridgeSpace_commute_kept j.val kept separated
    (fun p hp h => away p hp (Finset.mem_union_left _ h)) t
  have lo := centeredBridgeSpace_commute_kept (j.val - 1) kept separated
    (fun p hp h => away p hp (Finset.mem_union_right _ h)) t
  unfold centeredBridgeBlocks hprojBlock
  split
  · rw [sub_zero]
    exact hi
  exact hi.sub_left lo

end Blockade
end
end Lean4QIntegrability
