module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.Classification.Domains
public import Lean4QIntegrability.Criteria.LocalConservedQuantityHierarchy.Basic
public import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.FreeSpins
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingLongitudinal
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYNormalField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYInPlaneComponent
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZOffAxisField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZNonzeroField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralPlanarNormalField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankTwoInPlaneField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankNonaxial

/-! Classification of periodic real nearest-neighbor spin-half chains by local conserved quantities. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.Classification

open Lean4QIntegrability.SpinHalfNearestNeighbor

/-- The two catalog criteria used to classify periodic chains. -/
inductive Outcome where
  | hierarchy | noHigherLocalCharges
  deriving DecidableEq

/-- The periodic criterion certified by this outcome. -/
def Outcome.criterion : Outcome → Criterion (ChainFamily .periodic)
  | .hierarchy => Lean4QIntegrability.LocalConservedQuantityHierarchy.periodic
  | .noHigherLocalCharges => Lean4QIntegrability.NoHigherLocalCharges.periodic

/-- The criterion satisfied throughout each parameter domain. -/
def Domain.outcome : Domain → Outcome
  | .freeSpins | .isingLongitudinal | .isingTransverse | .xyNormalField | .xxx |
    .xxzAxialField | .xyzZeroField | .chiralPlanarNormalField | .chiralFullRankAxial => .hierarchy
  | .isingMixed | .xyInPlaneComponent | .xxzOffAxisField | .xyzNonzeroField |
    .chiralRankOneInPlaneField | .rankTwoDifferentKernels | .chiralRankTwoInPlaneField |
    .chiralFullRankNonaxial => .noHigherLocalCharges

/-- Each leaf has a parameter witness, and its advertised criterion applies and holds throughout it. -/
theorem domain_claim (d : Domain) : Claim periodic d.outcome.criterion d.Contains := by
  cases d with
  | freeSpins => exact LocalConservedQuantityHierarchy.periodicFreeSpins
  | isingLongitudinal => exact LocalConservedQuantityHierarchy.periodicIsingLongitudinal
  | isingTransverse => exact LocalConservedQuantityHierarchy.periodicIsingTransverse
  | isingMixed => exact NoHigherLocalCharges.periodicIsingMixed
  | xyNormalField => exact LocalConservedQuantityHierarchy.periodicXYNormalField
  | xyInPlaneComponent => exact NoHigherLocalCharges.periodicXYInPlaneComponent
  | xxx => exact LocalConservedQuantityHierarchy.periodicXXX
  | xxzAxialField => exact LocalConservedQuantityHierarchy.periodicXXZAxialField
  | xxzOffAxisField => exact NoHigherLocalCharges.periodicXXZOffAxisField
  | xyzZeroField => exact LocalConservedQuantityHierarchy.periodicXYZZeroField
  | xyzNonzeroField => exact NoHigherLocalCharges.periodicXYZNonzeroField
  | chiralPlanarNormalField => exact LocalConservedQuantityHierarchy.periodicChiralPlanarNormalField
  | chiralRankOneInPlaneField => exact NoHigherLocalCharges.periodicChiralRankOneInPlaneField
  | rankTwoDifferentKernels => exact NoHigherLocalCharges.periodicRankTwoDifferentKernels
  | chiralRankTwoInPlaneField => exact NoHigherLocalCharges.periodicChiralRankTwoInPlaneField
  | chiralFullRankAxial => exact LocalConservedQuantityHierarchy.periodicChiralFullRankAxial
  | chiralFullRankNonaxial => exact NoHigherLocalCharges.periodicChiralFullRankNonaxial

private theorem criteria_iff_outcome (p : Parameters) :
    (LocalConservedQuantityHierarchy.Satisfies (periodic.family p) ↔ (classify p).outcome = .hierarchy) ∧
    (NoHigherLocalCharges.Satisfies (periodic.family p) ↔ (classify p).outcome = .noHigherLocalCharges) := by
  have cert := domain_claim (classify p)
  have app := cert.applicable p (classify_contains p)
  have sat := cert.satisfies p (classify_contains p)
  -- Both criteria have definitionally equal scope on periodic chains.
  have exclude := Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic
  cases label : (classify p).outcome with
  | hierarchy =>
    rw [label] at app sat
    have noHigher := exclude _ trivial app app sat
    exact ⟨⟨fun _ => rfl, fun _ => sat⟩, ⟨fun h => (noHigher h).elim, fun h => nomatch h⟩⟩
  | noHigherLocalCharges =>
    rw [label] at app sat
    have noHierarchy := exclude.symm _ trivial app app sat
    exact ⟨⟨fun h => (noHierarchy h).elim, fun h => nomatch h⟩, ⟨fun _ => rfl, fun _ => sat⟩⟩

/-- A periodic spin-half chain has a hierarchy of commuting local charges exactly on the nine hierarchy leaves. -/
theorem hierarchy_iff (p : Parameters) :
    LocalConservedQuantityHierarchy.Satisfies (periodic.family p) ↔ (classify p).outcome = .hierarchy :=
  (criteria_iff_outcome p).1

/-- A periodic spin-half chain has no higher local charges exactly on the other eight leaves. -/
theorem noHigherLocalCharges_iff (p : Parameters) :
    NoHigherLocalCharges.Satisfies (periodic.family p) ↔ (classify p).outcome = .noHigherLocalCharges :=
  (criteria_iff_outcome p).2

/-- On this model, absence of higher local charges is equivalent to failure of the local charge hierarchy. -/
theorem noHigherLocalCharges_iff_not_hierarchy (p : Parameters) :
    NoHigherLocalCharges.Satisfies (periodic.family p) ↔
      ¬ LocalConservedQuantityHierarchy.Satisfies (periodic.family p) := by
  rw [noHigherLocalCharges_iff p, hierarchy_iff p]
  cases (classify p).outcome <;> simp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.Classification
