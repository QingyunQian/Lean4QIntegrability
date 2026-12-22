module

public import Lean4QIntegrability.Core.Blockade.Symmetry
public import Lean4QIntegrability.Core.Blockade.Word
public import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Module

/-! # Forward action of occupation products on blockade words

A number operator on an identity site fills that site with a number letter.
The resulting word is interpreted physically, so forbidden extensions vanish. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Function

variable {L : ℕ} {b : Boundary}

/-- On a gap, left multiplication inserts the occupied projector. At any
other site it reads the output bit. -/
theorem occupation_mul_atom (i : Fin L) (u v : Bits L) :
    occupation b i * atom b u v = ((u i).val : ℂ) • atom b u v +
      if u i = 0 ∧ v i = 0 then atom b (update u i 1) (update v i 1) else 0 := by
  ext x y
  rw [occupation, Matrix.diagonal_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases gap : u i = 0 ∧ v i = 0
  · rw [ite_eq_left gap, gap.1, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
    have fill : (∀ j, SiteMatch (update u i 1 j) (update v i 1 j) (x.val j) (y.val j)) ↔
        x.val i = 1 ∧ ∀ j, SiteMatch (u j) (v j) (x.val j) (y.val j) := by
      constructor
      · intro all
        have hi : 1 = x.val i ∧ 1 = y.val i := by simpa [SiteMatch] using all i
        refine ⟨hi.1.symm, fun j => ?_⟩
        by_cases e : j = i
        · subst j
          exact Or.inl ⟨gap.1, gap.2, hi.1.symm.trans hi.2⟩
        · simpa [e] using all j
      · rintro ⟨hi, all⟩ j
        by_cases e : j = i
        · subst j
          have same : x.val i = y.val i := (all i).elim (fun a => a.2.2)
            (fun a => a.1.symm.trans (gap.1.trans (gap.2.symm.trans a.2)))
          simp [SiteMatch, hi, ← same]
        · simpa [e] using all j
    simp only [atom_apply, fill]
    by_cases e : x.val i = 1
    · simp [e]
    · simp [show x.val i = 0 by omega]
  · rw [ite_eq_right gap, Matrix.zero_apply, add_zero, atom_apply]
    split
    · rename_i all
      rw [((all i).resolve_left fun a => gap ⟨a.1, a.2.1⟩).1]
    · simp

theorem atom_mul_occupation (i : Fin L) (u v : Bits L) :
    atom b u v * occupation b i = ((v i).val : ℂ) • atom b u v +
      if u i = 0 ∧ v i = 0 then atom b (update u i 1) (update v i 1) else 0 := by
  have eq := congrArg Matrix.transpose (occupation_mul_atom (b := b) i v u)
  simpa only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul, apply_ite
    Matrix.transpose, Matrix.transpose_zero, occupation, Matrix.diagonal_transpose, atom_transpose,
    and_comm] using eq

theorem occupation_atom_lie (i : Fin L) (u v : Bits L) :
    ⁅occupation b i, atom b u v⁆ = ((u i).val - (v i).val : ℂ) • atom b u v := by
  rw [Ring.lie_def, occupation_mul_atom, atom_mul_occupation, add_sub_add_right_eq_sub, sub_smul]

/-- Forward action on a single word. The two possible extensions fill a gap
at one of the chosen sites and read the signed bit difference at the other. -/
theorem occupationPair_atom_lie (i j : Fin L) (u v : Bits L) :
    ⁅occupation b i * occupation b j, atom b u v⁆ =
      (if u i = 0 ∧ v i = 0 then
        ((u j).val - (v j).val : ℂ) • atom b (update u i 1) (update v i 1) else 0) +
      (if u j = 0 ∧ v j = 0 then
        ((u i).val - (v i).val : ℂ) • atom b (update u j 1) (update v j 1) else 0) +
      ((u i).val * (u j).val - (v i).val * (v j).val : ℂ) • atom b u v := by
  have product : ⁅occupation b i * occupation b j, atom b u v⁆ =
      occupation b i * ⁅occupation b j, atom b u v⁆ +
      ⁅occupation b i, atom b u v⁆ * occupation b j := by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, sub_add_sub_cancel]
  rw [product, occupation_atom_lie, occupation_atom_lie, mul_smul_comm, smul_mul_assoc,
    occupation_mul_atom, atom_mul_occupation]
  split_ifs <;> module

end
end Lean4QIntegrability.Blockade
