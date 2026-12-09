module

public import Lean4QIntegrability.Tasks.XXZ.ReshetikhinCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Lean4QIntegrability.Results.XXZ.ReshetikhinCondition

/-- The basis state of the two-site ring with site 0 up and site 1 down. -/
private def upDown : Fin 2 → Fin 2 := ![0, 1]

/-- The basis state of the two-site ring with site 0 down and site 1 up. The one-site
translation exchanges it with `upDown`. -/
private def downUp : Fin 2 → Fin 2 := ![1, 0]

private theorem upDown_comp_shift_zero :
    upDown ∘ Chain.shift (0 : Fin 2) (le_refl 2) = upDown := by
  funext a
  fin_cases a <;> rfl

private theorem upDown_comp_shift_one :
    upDown ∘ Chain.shift (1 : Fin 2) (le_refl 2) = downUp := by
  funext a
  fin_cases a <;> rfl

private theorem downUp_comp_shift_zero :
    downUp ∘ Chain.shift (0 : Fin 2) (le_refl 2) = downUp := by
  funext a
  fin_cases a <;> rfl

private theorem downUp_comp_shift_one :
    downUp ∘ Chain.shift (1 : Fin 2) (le_refl 2) = upDown := by
  funext a
  fin_cases a <;> rfl

/-- On the two-site ring the two directed bonds are exchanged by the one-site translation, so
the sum of any two-site operator over them has the same diagonal entry at the two
antiparallel states. -/
private theorem translationSum_upDown_eq_downUp (A : Op (Fin 2) (Fin 2)) :
    Chain.translationSum .periodic (le_refl 2) A upDown upDown =
      Chain.translationSum .periodic (le_refl 2) A downUp downUp := by
  simp only [Chain.translationSum, Boundary.starts, Fin.sum_univ_two, Matrix.add_apply,
    Op.embed_apply, implies_true, ite_true, upDown_comp_shift_zero, upDown_comp_shift_one,
    downUp_comp_shift_zero, downUp_comp_shift_one]
  exact add_comm _ _

/-- The exchange terms have the same diagonal entry at the two antiparallel states of the
two-site ring. The field terms contribute the difference of the two site fields with opposite
signs. -/
private theorem hamiltonian_upDown_sub_downUp (p : XXZ.Parameters) :
    XXZ.hamiltonian .periodic p 2 upDown upDown - XXZ.hamiltonian .periodic p 2 downUp downUp =
      2 * ((p.h 2 0 : ℂ) - (p.h 2 1 : ℂ)) := by
  have zero₀ : Chain.offset (0 : Fin 2) 0 = 0 := rfl
  have zero₁ : Chain.offset (0 : Fin 2) 1 = 1 := rfl
  have one₀ : Chain.offset (1 : Fin 2) 0 = 1 := rfl
  have one₁ : Chain.offset (1 : Fin 2) 1 = 0 := rfl
  simp [XXZ.hamiltonian, Chain.productSum, Chain.productAt, Boundary.starts, Fin.sum_univ_two,
    Fin.prod_univ_two, Op.site, Op.tensor_mul, Pauli.matrix, upDown, downUp, zero₀, zero₁, one₀,
    one₁, Matrix.add_apply, Matrix.smul_apply]
  ring

/-- A Hamiltonian of the two-site ring that is a sum of one operator over both directed bonds
has equal fields on the two sites. -/
private theorem field_eq_of_translationSum (p : XXZ.Parameters) (A : Op (Fin 2) (Fin 2))
    (generates : Chain.translationSum .periodic (le_refl 2) A = XXZ.hamiltonian .periodic p 2) :
    p.h 2 0 = p.h 2 1 := by
  have differ := hamiltonian_upDown_sub_downUp p
  rw [← generates, translationSum_upDown_eq_downUp, sub_self] at differ
  have equal : (p.h 2 0 : ℂ) = (p.h 2 1 : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp differ.symm).resolve_left two_ne_zero)
  exact_mod_cast equal

/-- The periodic XXZ chain in a nonzero staggered field, on the even chain lengths, is outside
the scope of the Reshetikhin condition: no bond density represents it on the two-site ring. -/
public theorem periodicStaggeredField :
    Tasks.XXZ.ReshetikhinCondition.periodic.staggeredField := by
  refine ⟨⟨⟨1, fun _ j => (-1) ^ j.val⟩, 1, by norm_num, fun N _ _ j => by simp⟩, ?_⟩
  rintro p ⟨hs, amplitude, field⟩ ⟨-, -, b, -, generates⟩
  have equal := field_eq_of_translationSum p b
    (generates 2 ⟨(one_le_two : 1 ≤ 2), even_two⟩ (le_refl 2))
  rw [field 2 two_pos even_two 0, field 2 two_pos even_two 1] at equal
  have zero : hs = 0 := by
    norm_num at equal
    linarith
  exact amplitude (by rw [zero, zero_mul])

end Lean4QIntegrability.Results.XXZ.ReshetikhinCondition
