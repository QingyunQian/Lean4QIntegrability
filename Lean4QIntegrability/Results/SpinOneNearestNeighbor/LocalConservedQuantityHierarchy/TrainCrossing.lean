module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainExchange
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.BLBQ
import Mathlib.Tactic.FinCases

/-!
# Crossing and adjoints of the transfer

In the three-dimensional spin basis, reversing the physical legs
interchanges the identity and singlet coefficients of the checked
gate. The two singlet forms cancel between successive vertices.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open BLBQ (form singlet)
open Lean4QIntegrability.ReshetikhinCondition (swapDensity)

def combination (a b c : ℂ) : Bond :=
  a • (1 : Bond) + b • swapDensity 3 + c • singlet

theorem form_square : form * form = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [form]

theorem form_real (i j : Site) : star (form i j) = form i j := by
  fin_cases i <;> fin_cases j <;> simp [form]

private def elementary (i j : Site) : AuxC := Matrix.single i j 1

private theorem sandwich (s t i j : Site) :
    (form * elementary s t * form) i j = form i s * form t j := by
  simp [elementary, Matrix.mul_apply, Matrix.single_apply, ite_and]

private theorem expansion (a b c : ℂ) (s t : Site) :
    block (combination a b c) s t =
      a • elementary t s + (if s = t then b else 0) • (1 : AuxC) +
        c • (form * elementary s t * form) := by
  ext i j
  simp only [block, combination, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, swapDensity, singlet, Matrix.of_apply, sandwich]
  by_cases eq : s = t <;> by_cases ij : i = j <;>
    simp [elementary, Matrix.single_apply, funext_iff, Fin.forall_fin_succ, eq, ij, and_comm,
      eq_comm]

private theorem conjugate (a b c : ℂ) (s t : Site) :
    (block (combination a b c) t s).map (starRingEnd ℂ) =
      block (combination (star a) (star b) (star c)) t s := by
  ext i j
  have f (x y : Site) : (starRingEnd ℂ) (form x y) = form x y := form_real x y
  simp [block, combination, swapDensity, singlet, Matrix.one_apply, f, apply_ite (starRingEnd ℂ)]

theorem crossing (a b c : ℂ) (s t : Site) :
    (block (combination a b c) t s).map (starRingEnd ℂ) =
      form * block (combination (star c) (star b) (star a)) s t * form := by
  rw [conjugate, expansion, expansion]
  have e (X : AuxC) : form * (form * X * form) * form = X := by
    rw [← mul_assoc, ← mul_assoc, form_square, one_mul, mul_assoc, form_square, mul_one]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    form_square, e]
  simp only [eq_comm (a := t) (b := s)]
  abel

theorem star_transfer (a b c : ℂ) (N : ℕ) :
    (transfer (combination a b c) N).conjTranspose =
      transfer (combination (star c) (star b) (star a)) N := by
  have row (n : ℕ) (s t : Config n) :
      (scan (combination a b c) n t s).map (starRingEnd ℂ) =
        form * scan (combination (star c) (star b) (star a)) n s t * form := by
    induction n with
    | zero => simp [scan, Matrix.map_one, form_square]
    | succ n ih =>
      rw [scan, scan, Matrix.map_mul, crossing, ih, ← mul_assoc, ← mul_assoc,
        mul_assoc _ form form, form_square, mul_one, mul_assoc form]
  ext s t
  have e := congrArg Matrix.trace (row N s t)
  rw [Matrix.trace_mul_cycle, form_square, one_mul] at e
  simpa only [transfer, Matrix.trace, Matrix.diag, Matrix.map_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, star_sum, starRingEnd_apply] using e

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
