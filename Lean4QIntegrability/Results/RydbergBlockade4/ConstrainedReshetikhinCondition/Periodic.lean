module

public import Lean4QIntegrability.Tasks.RydbergBlockade4.ConstrainedReshetikhinCondition
public import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.Basic
import Lean4QIntegrability.Models.RydbergBlockade4.Lemmas
import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.ThreeEntry
import Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition.Reflection
import Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition.Representation
import Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition.Uniqueness
import Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition.Witness
import Mathlib.Tactic.Ring

/-! Both families have minimal range three and a higher commutator.
Only on the RSOS line does its commutator with the Hamiltonian vanish. -/

namespace Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition

open Lean4QIntegrability.RydbergBlockade4
open Lean4QIntegrability.ConstrainedReshetikhinCondition

private theorem applicable {p : Parameters} (hp : hardBoson p) :
    Applicable (family p).toPhysical :=
  ⟨family p, rfl, fun m => ⟨max 6 m, le_max_left 6 m, le_max_right 6 m⟩,
    fun _ h => ⟨hamiltonian_isHermitian p h, hamiltonian_mem_localSpace p h⟩,
    3, _, hardBoson_represents hp⟩

private theorem higher {p : Parameters} (hp : hardBoson p) :
    Higher (family p) 3 (three p.v p.a (p.u + 3 * p.v)) := by
  refine ⟨6, le_rfl, ?_⟩
  rintro L _ h ⟨q, hq, eq⟩
  let : NeZero L := ⟨by omega⟩
  have ne : (1 : Fin L) ≠ 0 := by simpa using next_ne (by omega) (0 : Fin L)
  have off := densitySum_three_entry (show 3 ≤ L by omega) hq ne.symm
  rw [eq, three_entry h] at off
  exact pow_ne_zero 2 (show (p.a : ℂ) ≠ 0 by exact_mod_cast hp.1) off

private theorem rsos_correctable {p : Parameters} (hp : rsos p) :
    Correctable (family p) 3 (three p.v p.a (p.u + 3 * p.v)) := by
  refine ⟨0, Submodule.zero_mem _, 6, le_rfl, ?_⟩
  intro L hL h
  let : NeZero L := ⟨by omega⟩
  obtain ⟨c, eq⟩ := ((hardBoson_represents hp.1).2 L hL h).1
  have ha : p.a ^ 2 = p.v * (p.u + 3 * p.v - 2 * p.v) := by rw [hp.2]; ring
  have hz : densitySum (show 3 ≤ L by omega) 0 = 0 := by
    simp [densitySum, Chain.translationSum]
  have shift (A B : Blockade.Phys .periodic L) :
      ⁅(c : ℂ) • (1 : Blockade.Phys .periodic L) + A, B⁆ = ⁅A, B⁆ := by
    simp [Ring.lie_def, add_mul, mul_add]
  rw [hz, sub_eq_iff_eq_add.mp eq, shift, shift, rsos_commutator h _ _ _ ha]
  simp [Ring.lie_def]

public theorem periodicRsos :
    Tasks.RydbergBlockade4.ConstrainedReshetikhinCondition.periodic.rsos where
  nonempty := ⟨⟨1, 0, 0, 1, 0, 0⟩, ⟨one_ne_zero, rfl, rfl, rfl⟩, by simp⟩
  applicable _ hp := applicable hp.1
  satisfies p hp :=
    ⟨family p, rfl, 3, _, hardBoson_represents hp.1, higher hp.1, rsos_correctable hp⟩

private theorem family_injective :
    Function.Injective (BlockadeFamily.toPhysical (b := .periodic)) := by
  rintro ⟨s, hs, H⟩ ⟨t, ht, K⟩ eq
  have st : s = t := congrArg PhysicalChainFamily.sizes eq
  subst t
  unfold BlockadeFamily.toPhysical at eq
  injection eq with he
  congr

private theorem pxp_obstruction {p : Parameters} (hp : RydbergBlockade4.pxp p) :
    ¬ Correctable (family p) 3 (three 0 p.a 0) := by
  rintro ⟨q, hq, t, ht, hc⟩
  have h : 6 ≤ t := ht
  let : NeZero t := ⟨by omega⟩
  have e := hc t h le_rfl
  rw [pxp_sum hp h] at e
  obtain ⟨x, y, diff⟩ := reflected_test h p.a hp.1
  have sym := correction_reflected (show 3 ≤ t by omega) p.a hq x y
  dsimp only at sym
  rw [e, Matrix.neg_apply, Matrix.neg_apply, neg_inj] at sym
  exact diff sym

public theorem periodicPxp :
    Tasks.RydbergBlockade4.ConstrainedReshetikhinCondition.periodic.pxp where
  nonempty := ⟨⟨1, 0, 0, 0, 0, 0⟩, one_ne_zero, rfl, rfl, rfl, rfl, rfl⟩
  applicable _ hp := applicable hp.hardBoson
  satisfies (p : Parameters) hp := by
    rintro ⟨B, eq, r, q, hr, _, hc⟩
    have e : family p = B := family_injective eq
    subst B
    exact pxp_unique hp (fun _ h => pxp_sum hp h) hr
      (fun r q => ¬ Correctable (family p) r q) (pxp_obstruction hp) hc

end Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition
