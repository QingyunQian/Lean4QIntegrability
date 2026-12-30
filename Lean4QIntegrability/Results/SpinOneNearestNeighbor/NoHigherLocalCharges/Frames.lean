module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Rigidity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dipole and quadrupole rigidity

The coefficients come from exact elimination. Each linear combination is
a certificate over the original complex entries. The common scale is
read from the 01 entry of the first matrix on the left.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial

attribute [local instance] LieRing.ofAssociativeRing

theorem dipole_rigid : Rigid dipole where
  detects A h0 h1 := by
    have e00 := congrFun (congrFun (h0) 0) 0
    have e01 := congrFun (congrFun (h0) 0) 1
    have e03 := congrFun (congrFun (h0) 1) 0
    have e05 := congrFun (congrFun (h0) 1) 2
    have e08 := congrFun (congrFun (h0) 2) 2
    have e10 := congrFun (congrFun (h1) 0) 0
    have e11 := congrFun (congrFun (h1) 0) 1
    have e18 := congrFun (congrFun (h1) 2) 2
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three] at e00 e01 e03 e05 e08 e10 e11 e18
    apply scalar_of_entries
    · linear_combination (norm := (simp [dipole]))
        -e01 - e05
    · linear_combination (norm := (simp [dipole]))
        -e10
    · linear_combination (norm := (simp [dipole]))
        -e11
    · linear_combination (norm := (simp [dipole]))
        e00
    · linear_combination (norm := (simp [dipole]))
        -e05
    · linear_combination (norm := (simp [dipole]))
        e18
    · linear_combination (norm := (simp [dipole]))
        e03
    · linear_combination (norm := (simp [dipole]))
        -e08
  fixes U V h := by
    unfold Link at h
    refine ⟨U 0 0 1, ?_, ?_⟩
    · have e002 := congrFun (congrFun (h 0 0) 0) 2
      have e005 := congrFun (congrFun (h 0 0) 1) 2
      have e013 := congrFun (congrFun (h 0 1) 1) 0
      have e016 := congrFun (congrFun (h 0 1) 2) 0
      have e017 := congrFun (congrFun (h 0 1) 2) 1
      have e020 := congrFun (congrFun (h 0 2) 0) 0
      have e021 := congrFun (congrFun (h 0 2) 0) 1
      have e022 := congrFun (congrFun (h 0 2) 0) 2
      have e023 := congrFun (congrFun (h 0 2) 1) 0
      have e025 := congrFun (congrFun (h 0 2) 1) 2
      have e026 := congrFun (congrFun (h 0 2) 2) 0
      have e027 := congrFun (congrFun (h 0 2) 2) 1
      have e028 := congrFun (congrFun (h 0 2) 2) 2
      have e100 := congrFun (congrFun (h 1 0) 0) 0
      have e107 := congrFun (congrFun (h 1 0) 2) 1
      have e108 := congrFun (congrFun (h 1 0) 2) 2
      have e120 := congrFun (congrFun (h 1 2) 0) 0
      have e123 := congrFun (congrFun (h 1 2) 1) 0
      have e126 := congrFun (congrFun (h 1 2) 2) 0
      have e127 := congrFun (congrFun (h 1 2) 2) 1
      have e128 := congrFun (congrFun (h 1 2) 2) 2
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_three] at e002 e005 e013 e016 e017 e020 e021 e022 e023
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_three] at e025 e026 e027 e028 e100 e107 e108 e120 e123
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_three] at e126 e127 e128
      apply scalar_of_entries
      · linear_combination (norm := (simp [dipole]))
          -e013 - e017
      · simp [dipole]
      · linear_combination (norm := (simp [dipole]; ring))
          -e022 / 2 + e120 / 2 + e128 / 2
      · linear_combination (norm := (simp [dipole]; ring))
          -e016 / 2 + e023 / 2 + e027 / 2
      · linear_combination (norm := (simp [dipole]; ring))
          e005 + e020 / 2 + e028 / 2 + e107 - e126 / 2
      · linear_combination (norm := (simp [dipole]; ring))
          -e002 / 2 + e021 / 2 - e025 / 2 + e100 / 2 + e108 / 2 + e123 / 2 - e127 / 2
      · linear_combination (norm := (simp [dipole]))
          e026 / 2
      · linear_combination (norm := (simp [dipole]; ring))
          e016 / 2 + e023 / 2 + e027 / 2
    · have e002 := congrFun (congrFun (h 0 0) 0) 2
      have e015 := congrFun (congrFun (h 0 1) 1) 2
      have e020 := congrFun (congrFun (h 0 2) 0) 0
      have e021 := congrFun (congrFun (h 0 2) 0) 1
      have e022 := congrFun (congrFun (h 0 2) 0) 2
      have e025 := congrFun (congrFun (h 0 2) 1) 2
      have e028 := congrFun (congrFun (h 0 2) 2) 2
      have e100 := congrFun (congrFun (h 1 0) 0) 0
      have e101 := congrFun (congrFun (h 1 0) 0) 1
      have e102 := congrFun (congrFun (h 1 0) 0) 2
      have e105 := congrFun (congrFun (h 1 0) 1) 2
      have e108 := congrFun (congrFun (h 1 0) 2) 2
      have e117 := congrFun (congrFun (h 1 1) 2) 1
      have e120 := congrFun (congrFun (h 1 2) 0) 0
      have e121 := congrFun (congrFun (h 1 2) 0) 1
      have e122 := congrFun (congrFun (h 1 2) 0) 2
      have e123 := congrFun (congrFun (h 1 2) 1) 0
      have e125 := congrFun (congrFun (h 1 2) 1) 2
      have e126 := congrFun (congrFun (h 1 2) 2) 0
      have e127 := congrFun (congrFun (h 1 2) 2) 1
      have e128 := congrFun (congrFun (h 1 2) 2) 2
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_three] at e002 e015 e020 e021 e022 e025 e028 e100 e101
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_three] at e102 e105 e108 e117 e120 e121 e122 e123 e125
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_three] at e126 e127 e128
      apply scalar_of_entries
      · linear_combination (norm := (simp [dipole]))
          e101 + e105
      · linear_combination (norm := (simp [dipole]; ring))
          e102 / 2 - e121 / 2 - e125 / 2
      · linear_combination (norm := (simp [dipole]; ring))
          -e122 / 2
      · linear_combination (norm := (simp [dipole]; ring))
          e021 + e123
      · linear_combination (norm := (simp [dipole]; ring))
          -e015 + e022 / 2 - e117 - e120 / 2 - e128 / 2
      · linear_combination (norm := (simp [dipole]; ring))
          -e102 / 2 - e121 / 2 - e125 / 2
      · linear_combination (norm := (simp [dipole]; ring))
          -e020 / 2 - e028 / 2 + e126 / 2
      · linear_combination (norm := (simp [dipole]; ring))
          -e002 / 2 + e021 / 2 + e025 / 2 + e100 / 2 + e108 / 2 + e123 / 2 + e127 / 2

theorem quadrupole_rigid : Rigid quadrupole where
  detects A h0 h1 := by
    have e00 := congrFun (congrFun (h0) 0) 0
    have e01 := congrFun (congrFun (h0) 0) 1
    have e03 := congrFun (congrFun (h0) 1) 0
    have e05 := congrFun (congrFun (h0) 1) 2
    have e08 := congrFun (congrFun (h0) 2) 2
    have e10 := congrFun (congrFun (h1) 0) 0
    have e11 := congrFun (congrFun (h1) 0) 1
    have e18 := congrFun (congrFun (h1) 2) 2
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three] at e00 e01 e03 e05 e08 e10 e11 e18
    apply scalar_of_entries
    · linear_combination (norm := (simp [quadrupole]))
        -e01 + e05
    · linear_combination (norm := (simp [quadrupole]))
        -e10
    · linear_combination (norm := (simp [quadrupole]))
        e11
    · linear_combination (norm := (simp [quadrupole]))
        e00
    · linear_combination (norm := (simp [quadrupole]))
        e05
    · linear_combination (norm := (simp [quadrupole]))
        -e18
    · linear_combination (norm := (simp [quadrupole]))
        -e03
    · linear_combination (norm := (simp [quadrupole]))
        e08
  fixes U V h := by
    unfold Link at h
    refine ⟨U 0 0 1, ?_, ?_⟩
    · have e005 := congrFun (congrFun (h 0 0) 1) 2
      have e016 := congrFun (congrFun (h 0 1) 2) 0
      have e023 := congrFun (congrFun (h 0 2) 1) 0
      have e030 := congrFun (congrFun (h 0 3) 0) 0
      have e040 := congrFun (congrFun (h 0 4) 0) 0
      have e043 := congrFun (congrFun (h 0 4) 1) 0
      have e046 := congrFun (congrFun (h 0 4) 2) 0
      have e047 := congrFun (congrFun (h 0 4) 2) 1
      have e107 := congrFun (congrFun (h 1 0) 2) 1
      have e130 := congrFun (congrFun (h 1 3) 0) 0
      have e233 := congrFun (congrFun (h 2 3) 1) 0
      have e320 := congrFun (congrFun (h 3 2) 0) 0
      have e345 := congrFun (congrFun (h 3 4) 1) 2
      have e437 := congrFun (congrFun (h 4 3) 2) 1
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_three] at e005 e016 e023 e030 e040 e043 e046 e047 e107
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_three] at e130 e233 e320 e345 e437
      apply scalar_of_entries
      · linear_combination (norm := (simp [quadrupole]))
          -e046
      · simp [quadrupole]
      · linear_combination (norm := (simp [quadrupole]))
          e040 + e345
      · linear_combination (norm := (simp [quadrupole]; ring))
          e023 / 3 + e320 / 3
      · linear_combination (norm := (simp [quadrupole]))
          -e005 - e107 - e130 - e437
      · linear_combination (norm := (simp [quadrupole]; ring))
          e043 - e047
      · linear_combination (norm := (simp [quadrupole]; ring))
          -e030 - e233 / 3
      · linear_combination (norm := (simp [quadrupole]; ring))
          e016 - e023 / 3 - e320 / 3
    · have e015 := congrFun (congrFun (h 0 1) 1) 2
      have e025 := congrFun (congrFun (h 0 2) 1) 2
      have e040 := congrFun (congrFun (h 0 4) 0) 0
      have e043 := congrFun (congrFun (h 0 4) 1) 0
      have e047 := congrFun (congrFun (h 0 4) 2) 1
      have e102 := congrFun (congrFun (h 1 0) 0) 2
      have e117 := congrFun (congrFun (h 1 1) 2) 1
      have e121 := congrFun (congrFun (h 1 2) 0) 1
      have e127 := congrFun (congrFun (h 1 2) 2) 1
      have e130 := congrFun (congrFun (h 1 3) 0) 0
      have e131 := congrFun (congrFun (h 1 3) 0) 1
      have e132 := congrFun (congrFun (h 1 3) 0) 2
      have e135 := congrFun (congrFun (h 1 3) 1) 2
      have e140 := congrFun (congrFun (h 1 4) 0) 0
      have e241 := congrFun (congrFun (h 2 4) 0) 1
      have e345 := congrFun (congrFun (h 3 4) 1) 2
      have e420 := congrFun (congrFun (h 4 2) 0) 0
      have e437 := congrFun (congrFun (h 4 3) 2) 1
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_three] at e015 e025 e040 e043 e047 e102 e117 e121 e127
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_three] at e130 e131 e132 e135 e140 e241 e345 e420 e437
      apply scalar_of_entries
      · linear_combination (norm := (simp [quadrupole]))
          e132
      · linear_combination (norm := (simp [quadrupole]; ring))
          -e121 / 3 - e420 / 3
      · linear_combination (norm := (simp [quadrupole]; ring))
          e140 + e241 / 3
      · linear_combination (norm := (simp [quadrupole]; ring))
          e025 / 3 - e043 + e047 + e127 / 3 - e131 + e135
      · linear_combination (norm := (simp [quadrupole]; ring))
          e015 + e040 + e117 + e345
      · linear_combination (norm := (simp [quadrupole]; ring))
          -e102 + e121 / 3 + e420 / 3
      · linear_combination (norm := (simp [quadrupole]))
          -e130 - e437
      · linear_combination (norm := (simp [quadrupole]; ring))
          -e025 / 3 + e043 - e047 - e127 / 3

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
