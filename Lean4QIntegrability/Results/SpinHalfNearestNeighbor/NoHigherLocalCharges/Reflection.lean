module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField.Field
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Rotation
public import Mathlib.Data.Fin.Rev

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.Reflection

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Chain (offset shift)
open Fin.NatCast
open LocalConservedQuantityHierarchy.IsingTransverse (embed_eq_self)
open XYZZeroField (exchange couplings)
open XXZAxialField (zeeman fieldVector hamiltonian_eq)

/-- Reversing the orientation of a bond exchanges its two spin indices. -/
def reversed (p : Parameters) : Parameters := ⟨p.J.transpose, p.b⟩

def siteMirror {N : ℕ} [NeZero N] : Fin N ↪ Fin N := ⟨Neg.neg, neg_injective⟩

/-- Site reflection of an actual many-body operator. -/
noncomputable def reflected {N : ℕ} [NeZero N] (Q : Op (Fin 2) (Fin N)) : Op (Fin 2) (Fin N) :=
  Op.embed siteMirror Q

private def reverseStart {N : ℕ} [NeZero N] (m : ℕ) (j : Fin N) : Fin N :=
  -(j + ((m - 1 : ℕ) : Fin N))

private theorem flip_shift {N m : ℕ} [NeZero N] (j : Fin N) (hm : m ≤ N) :
    (shift j hm).trans siteMirror = Fin.revPerm.toEmbedding.trans (shift (reverseStart m j) hm) := by
  apply Function.Embedding.ext
  intro i
  change -offset j i.val = offset (reverseStart m j) i.rev.val
  simp only [offset_eq_add, Fin.ofNat_eq_cast, reverseStart]
  have size : m - 1 = i.val + i.rev.val := by rw [Fin.val_rev]; have := i.isLt; omega
  rw [size, Nat.cast_add]
  abel

theorem reflected_twice {N : ℕ} [NeZero N] (Q : Op (Fin 2) (Fin N)) :
    reflected (reflected Q) = Q := by
  rw [reflected, reflected, Op.embed_embed]
  exact embed_eq_self _ (fun i => neg_neg i) _

/-- Every cyclic interval maps to an interval of the same length. -/
theorem reflected_local {N k : ℕ} [NeZero N] {Q : Op (Fin 2) (Fin N)}
    (rangeQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N k) :
    reflected Q ∈ Chain.rangeLE (Fin 2) .periodic N k := by
  induction rangeQ using Submodule.span_induction with
  | mem u hu =>
    rcases hu with h | ⟨m, hm, hk, j, _, A, rfl⟩
    · obtain rfl : u = 1 := h
      simpa [reflected] using (Chain.one_mem_rangeLE (B := Fin 2) (b := .periodic) (N := N) (k := k))
    · rw [reflected, Op.embed_embed, flip_shift, ← Op.embed_embed]
      exact Chain.embed_shift_mem_rangeLE hm hk (by simp [Boundary.starts]) _
  | zero => simp [reflected]
  | add A B _ _ ha hb => simpa only [reflected, Op.embed_add] using Submodule.add_mem _ ha hb
  | smul a A _ ha => simpa only [reflected, Op.embed_smul] using Submodule.smul_mem _ a ha

private theorem flip_sum {N m : ℕ} [NeZero N] (hm : m ≤ N) (A : Op (Fin 2) (Fin m)) :
    reflected (Chain.translationSum .periodic hm A) =
      Chain.translationSum .periodic hm (Op.embed Fin.revPerm.toEmbedding A) := by
  have twice (j : Fin N) : reverseStart m (reverseStart m j) = j := by unfold reverseStart; abel
  let e : Equiv.Perm (Fin N) := ⟨reverseStart m, reverseStart m, twice, twice⟩
  have swap (j : Fin N) : Op.embed siteMirror (Op.embed (shift j hm) A) =
      Op.embed (shift (e j) hm) (Op.embed Fin.revPerm.toEmbedding A) := by
    rw [Op.embed_embed, flip_shift, ← Op.embed_embed]
    rfl
  simp only [reflected, Chain.translationSum, Boundary.starts, Op.embed_sum, swap]
  exact Equiv.sum_comp e (fun j => Op.embed (shift j hm) (Op.embed Fin.revPerm.toEmbedding A))

private theorem perm_entry {m} (e : Equiv.Perm (Fin m)) (A : Op (Fin 2) (Fin m)) (s t : Fin m → Fin 2) :
    Op.embed e.toEmbedding A s t = A (s ∘ e) (t ∘ e) := by
  rw [Op.embed_apply, ite_eq_left (fun i h => False.elim (h (e.symm i) (e.apply_symm_apply i)))]
  rfl

private theorem flip_exchange (p : Parameters) :
    Op.embed Fin.revPerm.toEmbedding (exchange (couplings p)) = exchange (couplings (reversed p)) := by
  ext s t
  rw [perm_entry]
  simp only [exchange, couplings, reversed, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PauliWord.matrix, PauliString.toOp,
    Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  dsimp [Fin.revPerm]
  ring

theorem reflected_hamiltonian {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Parameters) :
    reflected (hamiltonian .periodic p N) = hamiltonian .periodic (reversed p) N := by
  rw [hamiltonian_eq p hN, hamiltonian_eq (reversed p) hN]
  change Op.embed siteMirror (_ + _) = _
  rw [Op.embed_add]
  change reflected _ + reflected _ = _
  rw [flip_sum, flip_sum, flip_exchange, embed_eq_self _ (fun j : Fin 1 => Subsingleton.elim _ _) _]
  rfl

theorem reflected_charge {N k : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Parameters) {Q : Op (Fin 2) (Fin N)}
    (charge : Chain.IsLocalCharge .periodic k (hamiltonian .periodic p N) Q) :
    Chain.IsLocalCharge .periodic k (hamiltonian .periodic (reversed p) N) (reflected Q) := by
  refine ⟨reflected_local charge.1, ?_⟩
  rw [← reflected_hamiltonian hN p]
  exact (Op.embed_mul siteMirror _ _).symm.trans ((congrArg (Op.embed siteMirror) charge.2.eq).trans
    (Op.embed_mul siteMirror _ _))

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.Reflection
