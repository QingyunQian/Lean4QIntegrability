module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.NoHigherLocalCharges.Periodic.AreaMotzkin
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.NoHigherLocalCharges.Periodic.FullMotzkin
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.MotzkinReduction
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.MotzkinEntries
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.MotzkinProbes
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Excluding higher local charges for both periodic Motzkin families -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinOneNearestNeighbor


open Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond splitBond_generates)

/-- The exclusion allows arbitrary values of the three other diagonal couplings. -/
public theorem Motzkin.exclusion (p : Parameters) {r q a b c h : ℝ}
    (hr : r ≠ 0) (hq : q ≠ 0) (ha : a ≠ 0)
    (hK : p.K = orientedBlocks (r / 2 + q / 4) (r / 2 - q / 4) (-q / 4) a 0 b c)
    (hv : p.v = diagonalField 0 h) :
    Lean4QIntegrability.NoHigherLocalCharges.Satisfies (periodic.family p) := by
  have gen := splitBond_generates p
  rw [Motzkin.standard p hK hv] at gen
  exact Motzkin.no_higher p gen (Motzkin.both hr ha)
    ((Motzkin.density r q a b c h).obstruction
      (Complex.ofReal_ne_zero.mpr hr) (Complex.ofReal_ne_zero.mpr hq))

public theorem periodicFullMotzkin :
    Tasks.SpinOneNearestNeighbor.NoHigherLocalCharges.periodic.fullMotzkin where
  nonempty := ⟨⟨_, _⟩, 1, one_ne_zero, rfl, rfl⟩
  applicable p _ := Motzkin.applicable p
  satisfies p hp := by
    obtain ⟨g, hg, hK, hv⟩ := hp
    refine Motzkin.exclusion p (r := -1) (q := -g) (a := -g / 4)
      (b := g / 12) (c := (5 * g - 8) / 36)
      (by norm_num) (neg_ne_zero.mpr hg) (div_ne_zero (neg_ne_zero.mpr hg) (by norm_num)) ?_ hv
    rw [hK]
    congr 1 <;> ring

public theorem periodicAreaMotzkin :
    Tasks.SpinOneNearestNeighbor.NoHigherLocalCharges.periodic.areaMotzkin where
  nonempty := ⟨⟨_, _⟩, 1, one_ne_zero, rfl, rfl⟩
  applicable p _ := Motzkin.applicable p
  satisfies p hp := by
    obtain ⟨t, ht, hK, hv⟩ := hp
    refine Motzkin.exclusion p (r := -t) (q := -t) (a := -1 / 4)
      (b := (2 * t ^ 2 - 1) / 12) (c := -1 / 12)
      (neg_ne_zero.mpr ht) (neg_ne_zero.mpr ht) (by norm_num) ?_ hv
    rw [hK]
    congr 1 <;> ring

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges
