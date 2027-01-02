module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainReflect
import Mathlib.Tactic.Module

/-!
# Formal unitarity and the adjoint of a local charge

Conjugation by a regular gate preserves the adjoint parity up
to a scalar. This gives the mixed commutation relation without
assuming crossing symmetry.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open PowerSeries

variable {n : ℕ}

theorem cancel_regular {B X Y : Series n} (reg : coeff 0 B = 1)
    (eq : X * B = Y * B) : X = Y := by
  have t : constantCoeff B = (↑(1 : (Endo n)ˣ) : Endo n) :=
    (coeff_zero_eq_constantCoeff_apply B).symm.trans reg
  have e := congrArg (· * invOfUnit B 1) eq
  simpa only [mul_assoc, mul_invOfUnit B 1 t, mul_one] using e

theorem reflect_regular {B : Series n} (reg : coeff 0 B = 1) : coeff 0 (reflect B) = 1 := by
  rw [reflect_coeff, reg, Matrix.conjTranspose_one, pow_zero, one_smul]

theorem pass_scalar {B X Y : Series n} (reg : coeff 0 B = 1)
    (unit : ScalarSeries (B * reflect B))
    (eq : Y * B = B * X) (parity : ScalarSeries (X - reflect X)) :
    ScalarSeries (Y - reflect Y) := by
  have rev := congrArg reflect eq
  simp only [reflect_mul] at rev
  have adj : reflect Y * B = B * reflect X := by
    apply cancel_regular (reflect_regular reg)
    rw [mul_assoc, ← (unit.commutes (reflect Y)).eq, mul_assoc, rev, mul_assoc]
  have e : Y - reflect Y = X - reflect X := by
    apply cancel_regular reg
    rw [sub_mul, eq, adj, ← mul_sub, (parity.commutes B).eq]
  rwa [e]

structure Unitary (B D : Series 2) : Prop where
  unit : ScalarSeries (B * reflect B)
  tangent : ScalarSeries (D * reflect B - B * reflect D)

theorem original_parity {B D : Series 2} (reg : coeff 0 B = 1) (u : Unitary B D) :
    ScalarSeries (transport B D 0 - reflect (transport B D 0)) := by
  have eq : transport B D 0 * B = D := transport_mul reg D 0
  have rev := congrArg reflect eq
  rw [reflect_mul] at rev
  have start : coeff 0 (B * reflect B) = 1 := by
    rw [coeff_mul, antizero, Finset.sum_singleton]
    simp only [reg, reflect_regular reg, one_mul]
  apply u.unit.cancel start
  rw [sub_mul, ← mul_assoc, eq, ← (u.unit.commutes _).eq, mul_assoc B, rev]
  exact u.tangent

theorem parity {B D : Series 2} (reg : coeff 0 B = 1) (u : Unitary B D) (m : ℕ) :
    ScalarSeries (transport B D m - reflect (transport B D m)) := by
  induction m with
  | zero => exact original_parity reg u
  | succ n ih =>
    refine pass_scalar ?_ ?_ (transport_step reg D n) ?_
    · rw [coeff_map, reg, map_one]
    · unfold front
      rw [reflect_emb, ← map_mul]
      exact u.unit.embed _
    · unfold tail
      rw [reflect_emb, ← map_sub]
      exact ih.embed _

theorem density_parity {B D : Series 2} (reg : coeff 0 B = 1) (u : Unitary B D) (k : ℕ) :
    ∃ z : ℂ, density B D k - ((-1 : ℂ) ^ k) • (density B D k).conjTranspose =
      z • (1 : Endo (k + 2)) := by
  obtain ⟨z,h⟩ := parity reg u k k
  rw [map_sub, reflect_coeff] at h
  exact ⟨z,h⟩

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
