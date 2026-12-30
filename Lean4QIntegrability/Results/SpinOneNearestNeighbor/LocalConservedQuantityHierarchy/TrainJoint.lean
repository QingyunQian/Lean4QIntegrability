module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainFlow
import Mathlib.Analysis.Complex.Basic

/-!
# Transferring commutativity to the local charges

The logarithmic derivative is determined coefficient by coefficient.
This argument does not require dividing by a polynomial transfer.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Highest PhysicalStrings
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section


def matrixT (P : Gate) (m : ℕ) : Matrix (Config (m + 1)) (Config (m + 1)) Poly :=
  fun s t => (mono P P m s t).trace

def value (P : Gate) (m : ℕ) (u : ℂ) : Endo (m + 1) := (matrixT P m).map (Polynomial.evalRingHom u)

structure Normal (P : Gate) : Prop where
  commute : ∀ m u v, Commute (value P m u) (value P m v)
  adjoint : ∀ m u v, Commute (value P m u) (value P m v).conjTranspose

variable {P : Gate} {m : ℕ}

theorem eval_commute (K : Endo (m + 1)) (h : ∀ u, Commute (value P m u) K) (k : ℕ) :
    Commute (coeffT P m k) K := by
  ext s t
  have eq : (matrixT P m * K.map Polynomial.C) s t = (K.map Polynomial.C * matrixT P m) s t := by
    apply Polynomial.funext
    intro u
    have e := congrArg (fun A : Endo (m + 1) => A s t) (h u).eq
    simpa [value, Matrix.mul_apply, Polynomial.eval_finsetSum] using e
  simpa [coeffT, inserted, matrixT, Matrix.mul_apply, Polynomial.finsetSum_coeff] using
    congrArg (fun p => p.coeff k) eq

theorem commute_star {N : ℕ} {A B : Endo N} (h : Commute A B.conjTranspose) :
    Commute B A.conjTranspose := by
  unfold Commute SemiconjBy at *
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose h

theorem coeff_joint (h : Normal P) (j k : ℕ) : Commute (coeffT P m j) (coeffT P m k) :=
  eval_commute _ (fun u => (eval_commute _ (fun v => h.commute _ v u) k).symm) j

theorem coeff_star (h : Normal P) (j k : ℕ) :
    Commute (coeffT P m j) (coeffT P m k).conjTranspose :=
  eval_commute _ (fun u => commute_star (eval_commute _ (fun v => h.adjoint _ v u) k)) j

theorem commute_total (reg : regular P) (K : Endo (m + 1))
    (h : ∀ j, Commute (coeffT P m j) K) (k : ℕ) (fit : k + 2 ≤ m + 1) :
    Commute (localTerm P m k) K := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have left := log_derivative P reg m k fit
    have both : Commute (localTerm P m k * coeffT P m 0) K := by
      cases k with
      | zero =>
        rw [antizero, Finset.sum_singleton] at left
        exact left ▸ ((h 1).smul_left ((0 + 1 : ℕ) : ℂ))
      | succ n =>
        rw [Finset.Nat.sum_antidiagonal_succ'] at left
        have eq := (eq_sub_iff_add_eq.mpr left.symm)
        rw [show localTerm P m (n + 1) * coeffT P m 0 = _ from eq]
        apply Commute.sub_left ((h _).smul_left _)
        apply Commute.sum_left
        intro p hp
        have size := Finset.mem_antidiagonal.mp hp
        exact (ih p.1 (by omega) (by omega)).mul_left (h _)
    obtain ⟨U, hu⟩ := right_inverse P reg m
    change coeffT P m 0 * U = 1 at hu
    have e := both.eq
    rw [mul_assoc, (h 0).eq, ← mul_assoc, ← mul_assoc] at e
    unfold Commute SemiconjBy
    simpa only [mul_assoc, hu, mul_one] using congrArg (· * U) e

theorem local_joint (reg : regular P) (h : Normal P)
    {j k : ℕ} (hj : j + 2 ≤ m + 1) (hk : k + 2 ≤ m + 1) :
    Commute (localTerm P m j) (localTerm P m k) :=
  commute_total reg _ (fun i => (commute_total reg _ (fun l => coeff_joint h l i) k hk).symm) j hj

theorem local_star (reg : regular P) (h : Normal P)
    {j k : ℕ} (hj : j + 2 ≤ m + 1) (hk : k + 2 ≤ m + 1) :
    Commute (localTerm P m j) (localTerm P m k).conjTranspose :=
  commute_total reg _ (fun i =>
    commute_star (commute_total reg _ (fun l => coeff_star h l i) k hk)) j hj

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
