module

public import Lean4QIntegrability.Tasks.Specializations.RydbergBlockade4
public import Lean4QIntegrability.Models.RydbergBlockade4.Conditions
import Mathlib.Tactic.NormNum

namespace Lean4QIntegrability.Results.RydbergBlockade4.Specializations

open Lean4QIntegrability.RydbergBlockade4

public theorem periodicPXPToHardBoson :
    Tasks.Specializations.RydbergBlockade4.periodic.pxp_to_RydbergBlockade4_hardBoson :=
  Model.Specializes.of_subset
    ⟨⟨1, 0, 0, 0, 0, 0⟩, one_ne_zero, rfl, rfl, rfl, rfl, rfl⟩
    fun _ => pxp.hardBoson

public theorem periodicRsosToHardBoson :
    Tasks.Specializations.RydbergBlockade4.periodic.rsos_to_RydbergBlockade4_hardBoson :=
  Model.Specializes.of_subset
    ⟨⟨1, 0, 0, 1, 0, 0⟩, ⟨one_ne_zero, rfl, rfl, rfl⟩, by simp⟩
    fun _ => rsos.hardBoson

public theorem periodicConstrainedXXZToRangeFour :
    Tasks.Specializations.RydbergBlockade4.periodic.constrainedXXZ_to_RydbergBlockade4_rangeFour :=
  Model.Specializes.of_subset
    ⟨⟨0, 0, 0, 0, 0, 1⟩, rfl, rfl, rfl, one_ne_zero⟩
    fun _ => constrainedXXZ.rangeFour

public theorem periodicDoubleGoldenToRangeFour :
    Tasks.Specializations.RydbergBlockade4.periodic.doubleGolden_to_RydbergBlockade4_rangeFour :=
  Model.Specializes.of_subset
    ⟨scaledGolden 2 1, 2, by norm_num, by norm_num, by norm_num, 1, one_ne_zero, rfl⟩
    fun _ => doubleGolden.rangeFour

end Lean4QIntegrability.Results.RydbergBlockade4.Specializations
