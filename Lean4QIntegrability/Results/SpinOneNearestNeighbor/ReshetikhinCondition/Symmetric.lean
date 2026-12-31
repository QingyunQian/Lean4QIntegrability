module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Reversal
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Symmetric representatives detect the ordinary Reshetikhin condition

Reversal gives both signs of the one-site gradient. Averaging the two
identities eliminates the linear terms. The quadratic term is itself the
difference of two translates of one two-site commutator.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Gauge

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition
open Results.XXZ.NoHigherLocalCharges.ZeroField (embed_lie)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site commute_site_embed)

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

private theorem average (L R U V : Three) (h : Commute U V) :
    ⁅L + U + (R + V), ⁅L + U, R + V⁆⁆ + ⁅L - U + (R - V), ⁅L - U, R - V⁆⁆ =
      (2 : ℂ) • ⁅L + R, ⁅L, R⁆⁆ + (2 : ℂ) • ⁅U + V, ⁅L, V⁆ + ⁅U, R⁆⁆ := by
  simp only [add_lie, lie_add, sub_lie, lie_sub, h.lie_eq, lie_zero, two_smul]
  abel

private theorem mixed (L R x y z : Three) (xy : Commute x y) (xz : Commute x z)
    (yz : Commute y z) (xR : Commute x R) (zL : Commute z L) :
    Commute (x - y) (y - z) ∧
    ⁅x - y + (y - z), ⁅L, y - z⁆ + ⁅x - y, R⁆⁆ =
      ⁅x, ⁅L, y⁆⁆ - ⁅y, ⁅R, z⁆⁆ := by
  have xRy : Commute x ⁅R, y⁆ :=
    (xR.mul_right xy).sub_right (xy.mul_right xR)
  have zLy : Commute z ⁅L, y⁆ :=
    (zL.mul_right yz.symm).sub_right (yz.symm.mul_right zL)
  have swap : ⁅z, ⁅R, y⁆⁆ = ⁅y, ⁅R, z⁆⁆ := by
    rw [← lie_skew R y, ← lie_skew R z, lie_neg, lie_neg]
    congr 1
    apply sub_eq_zero.mp
    rw [← lie_lie, yz.symm.lie_eq, zero_lie]
  refine ⟨(xy.sub_right xz).sub_left ((Commute.refl y).sub_right yz), ?_⟩
  rw [sub_add_sub_cancel, lie_sub, sub_lie x y R, zL.symm.lie_eq, xR.lie_eq, sub_zero, zero_sub,
    lie_skew, sub_lie, lie_add, lie_add, xRy.lie_eq, zLy.lie_eq, add_zero, zero_add, swap]

def quadratic (k : Two) (X : Site) : Two := ⁅Op.site X (0 : Fin 2), ⁅k, Op.site X (1 : Fin 2)⁆⁆

private theorem cancellation (k : Two) (X : Site) :
    Commute (leftBond (grad X)) (rightBond (grad X)) ∧
    ⁅leftBond (grad X) + rightBond (grad X),
      ⁅leftBond k, rightBond (grad X)⁆ + ⁅leftBond (grad X), rightBond k⁆⁆ =
      leftBond (quadratic k X) - rightBond (quadratic k X) := by
  have sites (i j : Fin 3) : Commute (Op.site X i) (Op.site X j) := by
    rw [Commute, SemiconjBy, Op.site, Op.site, Op.tensor_mul, Op.tensor_mul]
    congr 1
    funext a
    fin_cases i <;> fin_cases j <;> fin_cases a <;> simp
  have xR : Commute (Op.site X (0 : Fin 3)) (rightBond k) :=
    commute_site_embed _ _ _ (by decide)
  have zL : Commute (Op.site X (2 : Fin 3)) (leftBond k) :=
    commute_site_embed _ _ _ (by decide)
  simp only [grad, quadratic, leftBond, rightBond, Op.embed_sub, embed_lie, embed_site]
  exact mixed _ _ _ _ _ (sites 0 1) (sites 0 2) (sites 1 2) xR zL

theorem remove_gradient (k : Two) (X : Site) {K L : Two}
    (plus : LocalIdentity (k + grad X) K) (minus : LocalIdentity (k - grad X) L) :
    LocalIdentity k ((1 / 2 : ℂ) • (K + L) + quadratic k X) := by
  obtain ⟨comm, cross⟩ := cancellation k X
  have avg := average (leftBond k) (rightBond k) (leftBond (grad X)) (rightBond (grad X)) comm
  rw [cross] at avg
  simp only [LocalIdentity, leftBond, rightBond, Op.embed_add, Op.embed_sub, Op.embed_smul] at plus minus ⊢
  unfold leftBond rightBond at avg
  rw [plus, minus] at avg
  have eq : (1 / 2 : ℂ) •
        (rightBond K - leftBond K + (rightBond L - leftBond L)) =
      ⁅leftBond k + rightBond k, ⁅leftBond k, rightBond k⁆⁆ +
        (leftBond (quadratic k X) - rightBond (quadratic k X)) := by
    unfold leftBond rightBond
    rw [avg]
    module
  unfold leftBond rightBond at eq
  rw [eq_sub_iff_add_eq.mpr eq.symm]
  module

theorem satisfies_iff (p : Parameters) {k : Two}
    (hk : IsBondDensity (periodic.family p) k) (symm : reverseBond k = k) :
    Satisfies (periodic.family p) ↔ ∃ K : Two, LocalIdentity k K := by
  constructor
  · rintro ⟨h, hh, K, id⟩
    obtain ⟨X, hx⟩ := gradient hh hk
    have pos : LocalIdentity (k + grad X) K := hx ▸ id
    have neg := reversed pos
    rw [map_add, symm, reverse_grad, ← sub_eq_add_neg] at neg
    exact ⟨_, remove_gradient k X pos neg⟩
  · rintro ⟨K, id⟩
    exact ⟨k, hk, K, id⟩

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Gauge
