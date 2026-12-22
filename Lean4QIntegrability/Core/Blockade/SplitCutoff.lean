module

public import Lean4QIntegrability.Core.Blockade.SplitTermControl
public import Lean4QIntegrability.Core.Matrix.BlockDirection

/-! # Cutoff multiplicity for the site derivatives of a split product -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath
open scoped Matrix.Norms.L2Operator

variable {L : ℕ} {u B : ℝ}

/-- The nearest radius that may interact with a site. Adjacency to a
boundary gate costs one block. -/
def splitCutoff (j : Fin L) : ℕ := min j.val (L - j.val) - 1

/-- Only the innermost cutoff can have three sites, including the origin. -/
theorem splitCutoff_card (L r : ℕ) :
    (Finset.univ.filter fun j : Fin L => splitCutoff j = r).card ≤ 3 := by
  let S := Finset.univ.filter fun j : Fin L => splitCutoff j = r
  have incl : S.image Fin.val ⊆ ({0, r + 1, L - (r + 1)} : Finset ℕ) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have e : splitCutoff j = r := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    unfold splitCutoff at e
    omega
  rw [← Finset.card_image_of_injective S Fin.val_injective]
  refine (Finset.card_le_card incl).trans ?_
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le)))

theorem SplitTermControl.blockDirection {j : Fin L}
    {R : Matrix (Basis .periodic L × Basis .periodic L)
      (Basis .periodic L × Basis .periodic L) ℂ}
    (a : SplitTermControl u j R) (bound : |u| ≤ B) :
    BlockDirection (centeredBridgeBlocks L) 3 (splitCutoff j) (Real.exp (2 * B)) R := by
  refine ⟨a.banded, a.norm_le.trans (Real.exp_le_exp.mpr (by linarith)), ?_, ?_⟩
  · intro i hi
    unfold splitCutoff at hi
    exact a.input i (by omega) (by omega)
  intro i hi
  unfold splitCutoff at hi
  exact a.output i (by omega) (by omega)

end
end Lean4QIntegrability.Blockade
