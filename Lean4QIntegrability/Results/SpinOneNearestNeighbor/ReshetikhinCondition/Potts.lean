module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Three-state Potts chain at the self-dual point

The two clock shifts preserve the sum of the labels modulo three. At unit
coupling the interaction is the negative sum of these shifts. For the witness
each shift acquires a factor of three plus one fourth of the product of the
two changes in the diagonal potential.
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition
open Axial (ket ket_apply all_three)
open scoped Matrix

noncomputable section

namespace Potts

private def up : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

private def down : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

private def v : Fin 3 → ℂ
  | 0 => 1
  | 1 => -2
  | 2 => 1

private def act (w : Bool) {X : Type} [Add X] [Sub X] [SMul ℂ X]
    (f : Fin 3 → Fin 3 → X) (i j : Fin 3) : X :=
  if w then
    (-(3 + (v (up i) - v i) * (v (down j) - v j) / 4)) • f (up i) (down j) -
    (3 + (v (down i) - v i) * (v (up j) - v j) / 4) • f (down i) (up j)
  else
    ((v i + v j) / 2) • f i j - f (up i) (down j) - f (down i) (up j)

private def bond (w : Bool) : Two :=
  Matrix.of fun s t =>
    act w (fun i j => if s 0 = i ∧ s 1 = j then (1 : ℂ) else 0) (t 0) (t 1)

private theorem left_act (w : Bool) (i j k : Fin 3) :
    leftBond (bond w) *ᵥ ket i j k = act w (fun a b => ket a b k) i j := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply]
  cases w <;> by_cases h : s 2 = k <;> simp [bond, act, ket_apply, h]

private theorem right_act (w : Bool) (i j k : Fin 3) :
    rightBond (bond w) *ᵥ ket i j k = act w (ket i) j k := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply]
  cases w <;> by_cases h : s 0 = i <;> simp [bond, act, ket_apply, h]

private def Column (i j k : Fin 3) : Prop :=
    ⁅leftBond (bond false) + rightBond (bond false),
      ⁅leftBond (bond false), rightBond (bond false)⁆⁆ *ᵥ ket i j k =
    (rightBond (bond true) - leftBond (bond true)) *ᵥ ket i j k

local macro "checkColumns" : tactic => `(tactic| (unfold Column; apply all_three <;> apply all_three <;>
    simp only [Ring.lie_def, Matrix.add_mulVec, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      left_act, right_act, act, Bool.false_eq_true, ↓reduceIte, up, down, v] <;>
    module))

private theorem zero : ∀ j k : Fin 3, Column 0 j k := by checkColumns
private theorem one : ∀ j k : Fin 3, Column 1 j k := by checkColumns
private theorem two : ∀ j k : Fin 3, Column 2 j k := by checkColumns

private theorem columns (i j k : Fin 3) : Column i j k :=
  all_three (p := fun a => Column a j k) (zero j k) (one j k) (two j k) i

private theorem identity : LocalIdentity (bond false) (bond true) := by
  apply Matrix.ext_of_mulVec_single
  intro s
  have hs : ![s 0, s 1, s 2] = s := by funext i; fin_cases i <;> rfl
  simpa only [Column, ket, hs] using columns (s 0) (s 1) (s 2)

private theorem density (p : Parameters) {t : ℝ} (hK : p.K = (-t) • clockSymm)
    (hv : p.v = diagonalField 0 t) : splitBond p = (t : ℂ) • bond false := by
  have sq : spinAmplitude ^ 2 = (1 / 2 : ℂ) := by
    rw [spinAmplitude, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext s u
  rw [split_entry, hK, hv, bondCoeff_rows, spinEntry_table]
  simp only [bond, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  generalize s 0 = i, s 1 = k, u 0 = j, u 1 = l
  fin_cases i <;> fin_cases j <;>
    norm_num [siteCoeff, spinEntry_table, clockSymm, clockP, clockQ, Matrix.vecMulVec,
      diagonalField, Matrix.smul_apply, spinAmplitude_inv, div_eq_mul_inv] <;>
    fin_cases k <;> fin_cases l <;>
    norm_num [act, up, down, v, spinAmplitude_inv, div_eq_mul_inv] <;>
    ring_nf <;> norm_num [sq, Complex.I_sq] <;> ring

end Potts

/-- The ordinary Reshetikhin condition for all nonzero self-dual Potts couplings. -/
public theorem periodicPotts : Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.potts where
  nonempty := ⟨⟨(-1 : ℝ) • clockSymm, diagonalField 0 1⟩, 1, one_ne_zero, rfl, rfl⟩
  applicable p _ := split_applicable p
  satisfies (p : Parameters) hp := by
    obtain ⟨t, -, hK, hv⟩ := hp
    refine ⟨splitBond p, splitBond_generates p, (t : ℂ) ^ 3 • Potts.bond true, ?_⟩
    change LocalIdentity (splitBond p) _
    rw [Potts.density p hK hv]
    simpa only [zero_smul, add_zero] using lift_identity Potts.identity (t : ℂ) 0

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
