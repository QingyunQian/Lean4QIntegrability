module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Dressing
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.SplitSolution
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.Module

/-!
# Moving a symmetric uniform potential to the first site

The undressed bond can already contain a one-site contribution. Split off
only the part that commutes with the bare solution as a total field.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Dressing

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond splitBond_generates)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField (next)
open scoped Matrix.Norms.Operator

noncomputable section

theorem hermitian_site (V : Site) (hv : V.IsHermitian) (i : Fin 2) :
    (Op.site V i).IsHermitian := by
  rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h, hv.eq]

def half (V : Site) : Bond :=
  (1 / 2 : ℂ) • (Op.site V 0 + Op.site V 1)

theorem to_first (p : Parameters) (A : Bond) (V : Site)
    (hv : V.IsHermitian) (he : splitBond p = A + half V) :
    A.IsHermitian ∧ IsBondDensity (periodic.family p) (A + Op.site V 0) := by
  have hh : (half V).IsHermitian := by
    rw [half, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      ((hermitian_site V hv 0).add (hermitian_site V hv 1)).eq]
    simp
  have ha : A.IsHermitian := by
    have hs : (splitBond p).IsHermitian := (splitBond_generates p).1
    rw [he] at hs
    simpa using hs.sub hh
  refine ⟨ha, ha.add (hermitian_site V hv 0), ?_⟩
  intro N hn hN
  have reindex : (∑ j : Fin N, Op.site V (Chain.offset j 1)) =
      ∑ j : Fin N, Op.site V j :=
    Equiv.sum_comp (next N) (fun j => Op.site V j)
  have g : Chain.translationSum .periodic hN (splitBond p) = hamiltonian .periodic p N :=
    (splitBond_generates p).2 N hn hN
  change Chain.translationSum .periodic hN (A + Op.site V 0) = hamiltonian .periodic p N
  rw [← g, he]
  simp only [half, Chain.translationSum, Boundary.starts, Op.embed_add, Op.embed_smul, embed_site,
    Chain.shift_apply, Fin.val_zero, Fin.val_one, Chain.offset_zero, Finset.sum_add_distrib,
    ← Finset.smul_sum, reindex]
  module

theorem satisfies (p : Parameters) {M : ℂ → Bond} {A : Bond} (h : Solution M A)
    {J : ℝ} (hJ : J ≠ 0) (V : Site) (hv : V.IsHermitian) (symm : Symmetry M V)
    (he : splitBond p = (J : ℂ) • A + half V)
    (s r : Fin 2 → Fin 3) (h₀ : s 0 ≠ r 0) (h₁ : s 1 ≠ r 1) (hn : A s r ≠ 0) :
    Satisfies (periodic.family p) := by
  obtain ⟨hA, gen⟩ := to_first p _ V hv he
  let C := dressed M J (Complex.I • Op.site V 0)
  have anchor : density C 0 = (J : ℂ) • A + Op.site V 0 := by
    rw [density_eq h J (Op.site V 0)]
    simp
  refine ⟨1, one_pos, C, fun z _ => analytic h J _ z, fun z _ => regular h J _ z,
    fun u _ v _ w _ => braid h J _ symm u v w,
    fun t _ => hermitian h J _ (hermitian_site V hv 0) hA t, ?_, ?_⟩
  · erw [anchor]
    exact gen
  · change GeneralizedReshetikhinCondition.strictPart (density C 0) ≠ 0
    rw [anchor]
    apply strict_ne s r h₀ h₁
    simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, h₁, hJ, hn]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Dressing
