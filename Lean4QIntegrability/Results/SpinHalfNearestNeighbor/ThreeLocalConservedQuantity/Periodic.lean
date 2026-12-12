module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.Relations.NoHigherLocalChargesExcludesThreeLocalConservedQuantity.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.FreeSpins
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.HokkyoDensity
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Translation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankNonaxial
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankTwoInPlaneField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZOffAxisField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYInPlaneComponent
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZNonzeroField

/-! Transfer the periodic absence results to the exact-range-three criterion.
Its scope needs nonzero strict exchange, but neither injectivity nor two-local uniqueness. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity

open Lean4QIntegrability.SpinHalfNearestNeighbor
open NoHigherLocalCharges.RankTwoDifferentKernels

/-- If the exchange density vanished, deleting the exchange would give the same
family. Independent spins have higher charges for every uniform field. -/
private theorem exchange_ne_zero (p : Parameters)
    (absent : NoHigherLocalCharges.Satisfies (periodic.family p)) : bondDensity p ≠ 0 := by
  intro zero
  let q : Parameters := ⟨0, p.b⟩
  have other : bondDensity q = 0 := by simp [bondDensity, q]
  have same : periodic.family p = periodic.family q := by
    have eq : hamiltonian .periodic p = hamiltonian .periodic q := by
      funext N
      simp only [hamiltonian, zero, other, show q.b = p.b from rfl]
    unfold periodic family
    simp only [eq]
  rw [same] at absent
  exact NoHigherLocalCharges.periodicFreeSpins.satisfies q rfl absent

private theorem exclude {P : Parameters → Prop}
    (absent : Claim periodic NoHigherLocalCharges.periodic P) :
    FailsClaim periodic ThreeLocalConservedQuantity.criterion P := by
  refine Claim.excludeOn absent
    Relations.NoHigherLocalChargesExcludesThreeLocalConservedQuantity.periodic
    (fun _ _ => trivial) ?_
  intro p hp
  have generates := hokkyoDensity_isBondDensity p
  refine ⟨le_rfl, (absent.applicable p hp).2.1, fun N hN => ?_, _, _, generates,
    hokkyoDensity_isStrictPart p, exchange_ne_zero p (absent.satisfies p hp)⟩
  refine ⟨hamiltonian_isHermitian .periodic p N, ?_⟩
  rw [← generates.2 N hN hN]
  exact HokkyoNonintegrability.translationInvariant_sum hN _

public theorem periodicIsingMixed :
    Tasks.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity.periodic.isingMixed :=
  exclude NoHigherLocalCharges.periodicIsingMixed

public theorem periodicXYInPlaneComponent :
    Tasks.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity.periodic.xyInPlaneComponent :=
  exclude NoHigherLocalCharges.periodicXYInPlaneComponent

public theorem periodicXXZOffAxisField :
    Tasks.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity.periodic.xxzOffAxisField :=
  exclude NoHigherLocalCharges.periodicXXZOffAxisField

public theorem periodicXYZNonzeroField :
    Tasks.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity.periodic.xyzNonzeroField :=
  exclude NoHigherLocalCharges.periodicXYZNonzeroField

public theorem periodicChiralRankOneInPlaneField :
    Tasks.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity.periodic.chiralRankOneInPlaneField :=
  exclude NoHigherLocalCharges.periodicChiralRankOneInPlaneField

public theorem periodicRankTwoDifferentKernels :
    Tasks.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity.periodic.rankTwoDifferentKernels :=
  exclude NoHigherLocalCharges.periodicRankTwoDifferentKernels

public theorem periodicChiralRankTwoInPlaneField :
    Tasks.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity.periodic.chiralRankTwoInPlaneField :=
  exclude NoHigherLocalCharges.periodicChiralRankTwoInPlaneField

public theorem periodicChiralFullRankNonaxial :
    Tasks.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity.periodic.chiralFullRankNonaxial :=
  exclude NoHigherLocalCharges.periodicChiralFullRankNonaxial

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity
