module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.SplitSolution
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# A diagonal difference of one-site terms

Replace a split density by one differing by a multiple of Z at the
first site minus Z at the second. The sum telescopes on every allowed
ring, including the two-site ring. The replacement is Hermitian.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond splitBond_generates)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField (next)

noncomputable section

def diagonalZ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 0, -1]

def boundaryZ : Bond := Op.site diagonalZ 0 - Op.site diagonalZ 1

theorem diagonal_shift (p : Parameters) (r : ℝ) :
    IsBondDensity (periodic.family p) (splitBond p + (r : ℂ) • boundaryZ) := by
  have hZ : diagonalZ.IsHermitian := by
    rw [Matrix.IsHermitian, diagonalZ, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    fin_cases i <;> simp
  have site (j : Fin 2) : (Op.site diagonalZ j).IsHermitian := by
    rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
    congr 1
    funext i
    by_cases h : i = j <;> simp [h, hZ.eq]
  constructor
  · have hs : (splitBond p).IsHermitian := (splitBond_generates p).1
    change (splitBond p + (r : ℂ) • boundaryZ).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      hs.eq, boundaryZ, ((site 0).sub (site 1)).eq, Complex.star_def, Complex.conj_ofReal]
  · intro N hN h
    have reindex : (∑ j : Fin N, Op.site diagonalZ (Chain.offset j 1)) =
        ∑ j : Fin N, Op.site diagonalZ j :=
      Equiv.sum_comp (next N) (fun j => Op.site diagonalZ j)
    change Chain.translationSum .periodic h (splitBond p + (r : ℂ) • boundaryZ) =
      hamiltonian .periodic p N
    have gen : Chain.translationSum .periodic h (splitBond p) = hamiltonian .periodic p N :=
      (splitBond_generates p).2 N hN h
    rw [← gen]
    simp only [boundaryZ, Chain.translationSum, Boundary.starts, Op.embed_add, Op.embed_smul,
      Op.embed_sub, embed_site, Chain.shift_apply, Fin.val_zero, Fin.val_one, Chain.offset_zero,
      Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, reindex]
    module

theorem boundary_entry (s t : Fin 2 → Fin 3) :
    boundaryZ s t =
      if s = t then ![1, 0, -1] (s 0) - ![1, 0, -1] (s 1) else 0 := by
  have eq : s = t ↔ s 0 = t 0 ∧ s 1 = t 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h₀, h₁⟩
      funext i
      fin_cases i <;> assumption
  by_cases h₀ : s 0 = t 0 <;> by_cases h₁ : s 1 = t 1 <;>
    simp [boundaryZ, diagonalZ, Op.site, Op.tensor_apply, Fin.prod_univ_two, eq, h₀, h₁]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
