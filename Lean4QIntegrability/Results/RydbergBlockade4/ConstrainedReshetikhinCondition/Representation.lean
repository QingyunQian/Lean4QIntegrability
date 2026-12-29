module

public import Lean4QIntegrability.Models.RydbergBlockade4.Conditions
public import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.ThreeEntry
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A range-three representative of the hard-boson family on the legal subspace. -/

namespace Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition

open Lean4QIntegrability.ConstrainedReshetikhinCondition
open Lean4QIntegrability.RydbergBlockade4
open Blockade (Bits Basis Phys compress_apply ChangesAt flip_entry)

noncomputable section

variable {L s : ℕ}

private def bare (p : Parameters) : Density 3 :=
  (p.u : ℂ) • Op.tensor ![n, 1, 1] + (p.v : ℂ) • Op.tensor ![n, 1, n]

private def projected (p : Parameters) : Density 3 :=
  (p.v : ℂ) • Op.tensor ![P, P, P] + ((p.u + 3 * p.v : ℝ) : ℂ) • Op.tensor ![P, n, P]

private theorem densitySum_add (h : s ≤ L) (A B : Density s) :
    densitySum h (A + B) = densitySum h A + densitySum h B := by
  simp only [densitySum, Chain.translationSum, Op.embed_add, Finset.sum_add_distrib, map_add]

private theorem pad_word (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.embed (Chain.shift (0 : Fin 4) (show 3 ≤ 4 by decide)) (Op.tensor ![A, B, C]) =
      Op.tensor ![A, B, C, 1] := by
  ext x y
  simp [Op.embed_apply, Fin.prod_univ_four, Fin.prod_univ_three, Fin.forall_fin_succ,
    Chain.offset, Matrix.one_apply, mul_ite]

private theorem model_sum {p : Parameters} (hp : hardBoson p) (h : 6 ≤ L) :
    hamiltonian p L h =
      (p.a : ℂ) • Blockade.pxp .periodic L + densitySum (show 3 ≤ L by omega) (bare p) := by
  let : NeZero L := ⟨by omega⟩
  rw [← densitySum_pxp (show 3 ≤ L by omega), ← densitySum_smul, ← densitySum_add,
    ← densitySum_pad (show 4 ≤ L by omega) (show 3 ≤ 4 by decide)]
  obtain ⟨_, hb, hw, hk⟩ := hp
  simp only [bare, Op.embed_add, Op.embed_smul, pad_word, densitySum, hamiltonian, hb, hw,
    hk, Complex.ofReal_zero, zero_div, zero_smul, add_zero, add_assoc]
  rfl

private theorem three_sum (p : Parameters) (h : 3 ≤ L) :
    densitySum h (three p.v p.a (p.u + 3 * p.v)) =
      (p.a : ℂ) • Blockade.pxp .periodic L + densitySum h (projected p) := by
  let : NeZero L := ⟨by omega⟩
  simp only [three, projected, densitySum_add, densitySum_smul, densitySum_pxp]
  rw [add_comm _ ((p.a : ℂ) • _), add_assoc]

private theorem tensor_diag {w : Fin s → Matrix (Fin 2) (Fin 2) ℂ}
    (hw : ∀ i, (w i).IsDiag) : (Op.tensor w).IsDiag := by
  intro x y h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [Op.tensor_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hw i hi)

private theorem bare_diag (p : Parameters) : (bare p).IsDiag := by
  apply Matrix.IsDiag.add <;> apply Matrix.IsDiag.smul <;> apply tensor_diag <;>
    intro i <;> fin_cases i <;> first | exact Matrix.isDiag_one | exact Matrix.isDiag_diagonal _

private theorem projected_diag (p : Parameters) : (projected p).IsDiag := by
  apply Matrix.IsDiag.add <;> apply Matrix.IsDiag.smul <;> apply tensor_diag <;>
    intro i <;> fin_cases i <;> exact Matrix.isDiag_diagonal _

private theorem two_diag {q : Density 2} (hq : q ∈ densitySpace 2) : q.IsDiag := by
  unfold densitySpace at hq
  induction hq using Submodule.span_induction with
  | mem A h =>
    simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl
    · exact Matrix.isDiag_one
    · apply tensor_diag
      intro i
      fin_cases i
      · exact Matrix.isDiag_diagonal _
      · exact Matrix.isDiag_one
    · apply tensor_diag
      intro i
      fin_cases i <;> exact Matrix.isDiag_diagonal _
  | zero => exact Matrix.isDiag_zero
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul c _ _ ha => exact ha.smul c

private theorem sum_diag (h : s ≤ L) {q : Density s} (hq : q.IsDiag) :
    (densitySum h q).IsDiag := by
  apply Matrix.IsDiag.submatrix _ Subtype.val_injective
  intro x y hxy
  rw [Chain.translationSum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Op.embed_apply]
  split
  · rename_i hoff
    apply hq
    intro heq
    apply hxy
    funext i
    by_cases hi : ∃ a, Chain.shift j h a = i
    · obtain ⟨a, rfl⟩ := hi
      exact congrFun heq a
    · exact hoff i (not_exists.mp hi)
  · rfl

private def occ (i : Fin 2) : ℂ := n i i

/-- On a legal triple, the diagonal difference is a constant plus two differences
of translated occupation numbers. -/
private theorem triple (p : Parameters) (x : Bits 3)
    (hl : x 0 = 0 ∨ x 1 = 0) (hr : x 1 = 0 ∨ x 2 = 0) :
    bare p x x - projected p x x =
      -(p.v : ℂ) + ((p.u : ℂ) + p.v) * (occ (x 0) - occ (x 1)) +
        (p.v : ℂ) * (occ (x 2) - occ (x 1)) := by
  simp only [bare, projected, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Op.tensor_apply,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  generalize x 0 = i at *
  generalize x 1 = j at *
  generalize x 2 = k at *
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [occ, n, P] at *
  ring

private theorem shift (p : Parameters) (h : 3 ≤ L) :
    densitySum h (bare p) - densitySum h (projected p) =
      ((-(L : ℝ) * p.v : ℝ) : ℂ) • 1 := by
  let : NeZero L := ⟨by omega⟩
  ext x y
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases e : x = y
  swap
  · simp [sum_diag h (bare_diag p) e, sum_diag h (projected_diag p) e, e]
  subst y
  let f := fun i => occ (x.val i)
  have step (j : Fin L) :
      Op.embed (Chain.shift j h) (bare p) x.val x.val -
        Op.embed (Chain.shift j h) (projected p) x.val x.val =
      -(p.v : ℂ) + ((p.u : ℂ) + p.v) * (f j - f (j + 1)) +
        (p.v : ℂ) * (f (j + 1 + 1) - f (j + 1)) := by
    have legal (i : Fin L) : x.val i = 0 ∨ x.val (i + 1) = 0 := by
      simpa only [offset_one] using x.property i (Finset.mem_univ _)
    have eq := triple p (x.val ∘ Chain.shift j h)
      (by simpa [offset_zero, offset_one] using legal j)
      (by simpa [offset_one, offset_two] using legal (j + 1))
    simpa [Op.embed_apply, offset_zero, offset_one, offset_two, f] using eq
  have rot (g : Fin L → ℂ) : ∑ j, g (j + 1) = ∑ j, g j :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin L)) g
  have rot₂ : ∑ j, f (j + 1 + 1) = ∑ j, f (j + 1) := rot (fun j => f (j + 1))
  simp only [densitySum, compress_apply, Chain.translationSum, Boundary.starts, Matrix.sum_apply,
    ← Finset.sum_sub_distrib, step, Matrix.one_apply_eq]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, rot₂, rot f]
  simp

private theorem hardBoson_shift {p : Parameters} (hp : hardBoson p) (h : 6 ≤ L) :
    hamiltonian p L h - densitySum (show 3 ≤ L by omega) (three p.v p.a (p.u + 3 * p.v)) =
      ((-(L : ℝ) * p.v : ℝ) : ℂ) • 1 := by
  rw [model_sum hp, three_sum, add_sub_add_left_eq_sub, shift]

private def vacuum (L : ℕ) : Basis .periodic L :=
  ⟨fun _ => 0, fun _ _ => Or.inl rfl⟩

private theorem flip_vacuum [NeZero L] (h : 2 ≤ L) :
    Blockade.pxp .periodic L (excitation h 0) (vacuum L) = 1 := by
  rw [Blockade.pxp, Matrix.sum_apply, Finset.sum_eq_single_of_mem (0 : Fin L) (Finset.mem_univ _)]
  · simp [flip_entry, ChangesAt, excitation, vacuum]
  · intro i _ hi
    simp [flip_entry, ChangesAt, excitation, vacuum, hi.symm]

/-- Every range-two density is diagonal, whereas the hard-boson Hamiltonian
has a nonzero matrix element from the vacuum to a single excitation. -/
private theorem minimal {p : Parameters} (hp : hardBoson p) (h : 6 ≤ L) :
    ¬ InRange (show 2 ≤ L by omega) (hamiltonian p L h) := by
  let : NeZero L := ⟨by omega⟩
  have h₂ : 2 ≤ L := by omega
  have ne : excitation h₂ 0 ≠ vacuum L := by
    intro e
    have eq := congrArg (fun z : Basis .periodic L => z.val 0) e
    simp [excitation, vacuum] at eq
  rintro ⟨q, hq, eq⟩
  have he := sum_diag h₂ (two_diag hq) ne
  rw [eq, model_sum hp, Matrix.add_apply, Matrix.smul_apply, flip_vacuum,
    sum_diag (show 3 ≤ L by omega) (bare_diag p) ne] at he
  exact hp.1 (by simpa using he)

/-- The bare couplings give the three-site coefficients `(v, a, u + 3v)`.
The corresponding scalar shift on the periodic chain is `-L v`. -/
public theorem hardBoson_represents {p : Parameters} (hp : hardBoson p) :
    Represents (family p) 3 (three p.v p.a (p.u + 3 * p.v)) := by
  refine ⟨⟨p.v, p.a, p.u + 3 * p.v, hp.1, rfl⟩, ?_⟩
  intro L hL _
  exact ⟨⟨-(L : ℝ) * p.v, hardBoson_shift hp hL⟩, minimal hp hL⟩

/-- The PXP specialization has no scalar shift. -/
public theorem pxp_sum {p : Parameters} (hp : pxp p) (hL : L ∈ (family p).sizes) :
    (family p).hamiltonian L hL = densitySum (show 3 ≤ L by
      change 6 ≤ L at hL
      omega) (three 0 p.a 0) := by
  have eq := hardBoson_shift hp.hardBoson (L := L) hL
  obtain ⟨_, _, hu, hv, _, _⟩ := hp
  simpa [hu, hv, sub_eq_zero, family] using eq

end

end Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition
