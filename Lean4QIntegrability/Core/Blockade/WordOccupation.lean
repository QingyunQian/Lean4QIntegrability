module

public import Lean4QIntegrability.Core.Blockade.Symmetry
public import Lean4QIntegrability.Core.Blockade.WordCoeff
public import Mathlib.Algebra.Ring.Commute
import Lean4QIntegrability.Core.Lattice.Tensor
import Mathlib.Tactic.Ring

/-! # Occupation commutators in blockade word coordinates

Erasing a common excitation leaves the difference between the output and input
bits unchanged. Thus every summand defining a word coefficient has the same
multiplier for any diagonal one-site field. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L : ℕ} {b : Boundary}

/-- The physical occupation is the compression of the one-site projector onto bit one. -/
theorem occupation_eq_compress_site (i : Fin L) :
    occupation b i =
      compress b L (Op.site (Matrix.diagonal fun a : Fin 2 => (a.val : ℂ)) i) := by
  ext x y
  rw [occupation, Matrix.diagonal_apply, compress_apply, Op.site, Op.tensor_apply]
  by_cases same : x = y
  · subst y
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ ji
      simp [ji]
  · rw [ite_eq_right same]
    obtain ⟨j, hj⟩ : ∃ j, x.val j ≠ y.val j :=
      not_forall.mp fun e => same (Subtype.ext (funext e))
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    by_cases ji : j = i
    · subst j
      simp [hj]
    · simp [ji, hj]

/-- The one-site tensor density placed at a chain offset is the physical occupation. -/
theorem compress_embed_occupation (i : Fin L) :
    compress b L (Op.embed (Chain.shift i i.pos)
      (Op.tensor fun _ => Matrix.diagonal fun a : Fin 2 => (a.val : ℂ))) = occupation b i := by
  rw [occupation_eq_compress_site, Op.embed_tensor, Op.site]
  apply congrArg (compress b L)
  apply congrArg Op.tensor
  funext j
  have site (a : Fin 1) : Chain.shift i i.pos a = i := by
    rw [Subsingleton.elim a 0]
    exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  by_cases hj : j ∈ Set.range (Chain.shift i i.pos)
  · obtain ⟨a, rfl⟩ := hj
    rw [(Chain.shift i i.pos).injective.extend_apply, site, Function.update_self]
  · have ne : j ≠ i := fun e => hj ⟨0, (site 0).trans e.symm⟩
    rw [Function.extend_apply' _ _ _ hj, Function.update_of_ne ne]

theorem occupation_local (i : Fin L) : occupation b i ∈ localSpace b L 1 := by
  have start : i ∈ b.starts L 1 := by cases b <;> simp [Boundary.starts]
  exact ⟨_, Chain.embed_shift_mem_rangeLE i.pos le_rfl start _, compress_embed_occupation i⟩

theorem totalOccupation_local : totalOccupation b L ∈ localSpace b L 1 :=
  Submodule.sum_mem _ fun i _ => occupation_local i

/-- The sign is output minus input, with subtraction in the complex numbers. -/
theorem wordCoeff_occupation_lie (i : Fin L) (Q : Phys b L) (U V : Basis b L) :
    wordCoeff U V ⁅occupation b i, Q⁆ =
      ((U.val i).val - (V.val i).val : ℂ) * wordCoeff U V Q := by
  rw [Ring.lie_def, occupation, wordCoeff_apply, wordCoeff_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, eraseSites_apply, eraseSites_apply]
  by_cases hi : i ∈ t
  · obtain ⟨hu, hv⟩ := mem_commonSites.mp (Finset.mem_powerset.mp ht hi)
    simp [hi, hu, hv]
  · rw [ite_eq_right hi, ite_eq_right hi]
    ring

/-- The same equation on arbitrary bit strings also covers both kinds of illegal label. -/
theorem atomCoeff_occupation_lie (i : Fin L) (Q : Phys b L) (u v : Bits L) :
    atomCoeff b u v ⁅occupation b i, Q⁆ =
      ((u i).val - (v i).val : ℂ) * atomCoeff b u v Q := by
  unfold atomCoeff
  split_ifs <;> simp [wordCoeff_occupation_lie]

/-- A field with arbitrary complex site weights acts diagonally in the word coordinates. -/
theorem wordCoeff_weightedOccupation_lie (h : Fin L → ℂ) (Q : Phys b L) (U V : Basis b L) :
    wordCoeff U V ⁅∑ i, h i • occupation b i, Q⁆ =
      (∑ i, h i * ((U.val i).val - (V.val i).val : ℂ)) * wordCoeff U V Q := by
  rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, map_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul, smul_eq_mul, ← Ring.lie_def,
    wordCoeff_occupation_lie, mul_assoc]

theorem atomCoeff_weightedOccupation_lie (h : Fin L → ℂ) (Q : Phys b L) (u v : Bits L) :
    atomCoeff b u v ⁅∑ i, h i • occupation b i, Q⁆ =
      (∑ i, h i * ((u i).val - (v i).val : ℂ)) * atomCoeff b u v Q := by
  unfold atomCoeff
  split_ifs <;> simp [wordCoeff_weightedOccupation_lie]

theorem wordCoeff_totalOccupation_lie (Q : Phys b L) (U V : Basis b L) :
    wordCoeff U V ⁅totalOccupation b L, Q⁆ =
      (∑ i, ((U.val i).val - (V.val i).val : ℂ)) * wordCoeff U V Q := by
  simpa only [one_smul, one_mul, totalOccupation] using
    wordCoeff_weightedOccupation_lie (fun _ => 1) Q U V

theorem atomCoeff_totalOccupation_lie (Q : Phys b L) (u v : Bits L) :
    atomCoeff b u v ⁅totalOccupation b L, Q⁆ =
      (∑ i, ((u i).val - (v i).val : ℂ)) * atomCoeff b u v Q := by
  simpa only [one_smul, one_mul, totalOccupation] using
    atomCoeff_weightedOccupation_lie (fun _ => 1) Q u v

end
end Lean4QIntegrability.Blockade
