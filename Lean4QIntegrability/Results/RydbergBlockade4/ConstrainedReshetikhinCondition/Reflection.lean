module

public import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.Hopping
public import Lean4QIntegrability.Core.Blockade.Symmetry
import Lean4QIntegrability.Core.Lattice.Tensor
import Mathlib.Tactic.FinCases

/-! A periodic three-site correction is invariant under reflection, even when
its middle matrix is complex and non-Hermitian. -/

namespace Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition

open Lean4QIntegrability.ConstrainedReshetikhinCondition
open Blockade

variable {L : ℕ} [NeZero L]

private def SymmetricSum (A : Phys .periodic L) : Prop :=
  ∀ x y, A (reflectWord L x) (reflectWord L y) = A x y

private theorem symmetric_word {s : ℕ} (h : s ≤ L) (q : Density s)
    (mirror : ∀ x y, q (x ∘ Fin.rev) (y ∘ Fin.rev) = q x y) (d : Fin L)
    (rev : ∀ (j : Fin L) (a : Fin s), -(Chain.shift j h a) = Chain.shift (-j - d) h a.rev) :
    SymmetricSum (densitySum h q) := by
  intro x y
  simp only [densitySum, compress_apply, Chain.translationSum, Boundary.starts, Matrix.sum_apply]
  let e : Equiv.Perm (Fin L) :=
    ⟨fun j => -j - d, fun j => -j - d, fun j => by simp [sub_eq_add_neg], fun j => by simp [sub_eq_add_neg]⟩
  refine Eq.trans ?_ (Equiv.sum_comp e fun j => Op.embed (Chain.shift j h) q x.val y.val)
  apply Finset.sum_congr rfl
  intro j _
  rw [Op.embed_apply, Op.embed_apply]
  have bits (z : Basis .periodic L) :
      (reflectWord L z).val ∘ Chain.shift j h = (z.val ∘ Chain.shift (e j) h) ∘ Fin.rev := by
    funext a
    exact congrArg z.val (rev j a)
  have off : (∀ i, (∀ a, Chain.shift j h a ≠ i) →
      (reflectWord L x).val i = (reflectWord L y).val i) ↔
      ∀ i, (∀ a, Chain.shift (e j) h a ≠ i) → x.val i = y.val i := by
    constructor
    · intro he i hi
      have eq := he (-i) fun a ha => hi a.rev (by rw [show e j = -j - d by rfl, ← rev, ha, neg_neg])
      change x.val (- -i) = y.val (- -i) at eq
      simpa only [neg_neg] using eq
    · intro he i hi
      apply he (-i)
      intro a ha
      apply hi a.rev
      apply neg_injective
      rw [rev, Fin.rev_rev]
      exact ha
  simp only [bits, mirror, off]
  split <;> rfl

private theorem correction_symmetric (h : 3 ≤ L) {q : Density 3} (hq : q ∈ densitySpace 3) :
    SymmetricSum (densitySum h q) := by
  rw [densitySpace] at hq
  induction hq using Submodule.span_induction with
  | mem q hq =>
    simp only [generators, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range] at hq
    rcases hq with (rfl | rfl | rfl) | ⟨A, rfl⟩
    · intro x y
      simp only [densitySum, Chain.translationSum, Op.embed_one, compress_apply, Matrix.sum_apply,
        Matrix.one_apply, (reflectWord L).injective.eq_iff, Subtype.coe_inj]
    · have pad : Op.tensor ![P, 1, 1] =
          Op.embed (Chain.shift (0 : Fin 3) (show 1 ≤ 3 by decide)) (Op.tensor ![P]) := by
        rw [Op.embed_tensor]
        congr 1
        funext i
        fin_cases i
        · exact ((Chain.shift (0 : Fin 3) (show 1 ≤ 3 by decide)).injective.extend_apply
            ![P] (fun _ => 1) 0).symm
        all_goals rw [Function.extend_apply' _ _ _ (by decide)]; rfl
      rw [pad, densitySum_pad]
      refine symmetric_word _ _ ?_ 0 ?_
      · intro x y
        simp [Fin.rev]
      · intro j a
        fin_cases a
        simp [Fin.rev, offset_zero]
    · have pad : Op.tensor ![P, P, 1] =
          Op.embed (Chain.shift (0 : Fin 3) (show 2 ≤ 3 by decide)) (Op.tensor ![P, P]) := by
        rw [Op.embed_tensor]
        congr 1
        funext i
        fin_cases i
        · exact ((Chain.shift (0 : Fin 3) (show 2 ≤ 3 by decide)).injective.extend_apply
            ![P, P] (fun _ => 1) 0).symm
        · exact ((Chain.shift (0 : Fin 3) (show 2 ≤ 3 by decide)).injective.extend_apply
            ![P, P] (fun _ => 1) 1).symm
        · rw [Function.extend_apply' _ _ _ (by decide)]
          rfl
      rw [pad, densitySum_pad]
      refine symmetric_word _ _ ?_ 1 ?_
      · intro x y
        simp [Fin.prod_univ_two, Fin.rev, mul_comm]
      · intro j a
        fin_cases a <;> simp [Fin.rev, offset_zero, offset_one]
        abel
    · refine symmetric_word _ _ ?_ (1 + 1) ?_
      · intro x y
        simp [Fin.prod_univ_three, Fin.rev, mul_comm, mul_left_comm, mul_assoc]
      · intro j a
        fin_cases a <;> simp [Fin.rev, offset_zero, offset_one, offset_two] <;> abel
  | zero =>
    intro x y
    simp [densitySum, Chain.translationSum]
  | add A B _ _ ha hb =>
    intro x y
    have add : densitySum h (A + B) = densitySum h A + densitySum h B := by
      simp [densitySum, Chain.translationSum, Op.embed_add, Finset.sum_add_distrib]
    rw [add, Matrix.add_apply, Matrix.add_apply, ha, hb]
  | smul c A _ ha =>
    intro x y
    rw [densitySum_smul, Matrix.smul_apply, Matrix.smul_apply, ha]

private theorem mul_symmetric {A B : Phys .periodic L} (ha : SymmetricSum A) (hb : SymmetricSum B) :
    SymmetricSum (A * B) := by
  intro x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Eq.trans (Equiv.sum_comp (reflectWord L) (fun z =>
    A (reflectWord L x) z * B z (reflectWord L y))).symm ?_
  exact Finset.sum_congr rfl fun z _ => by rw [ha, hb]

public theorem correction_reflected (h : 3 ≤ L) (a : ℝ) {q : Density 3} (hq : q ∈ densitySpace 3)
    (x y : Basis .periodic L) :
    let R := ⁅densitySum h (three 0 a 0), densitySum h q⁆
    R (reflectWord L x) (reflectWord L y) = R x y := by
  have mem : three 0 a 0 ∈ densitySpace 3 := by
    simp only [three, Complex.ofReal_zero, zero_smul, zero_add, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨_, rfl⟩))
  have ha := correction_symmetric h mem
  have hb := correction_symmetric h hq
  simp only [Ring.lie_def, Matrix.sub_apply, mul_symmetric ha hb x y, mul_symmetric hb ha x y]

end Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition
