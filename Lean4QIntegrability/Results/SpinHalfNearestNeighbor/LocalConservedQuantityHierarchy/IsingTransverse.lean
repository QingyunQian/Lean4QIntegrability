module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Frame
import Mathlib.Tactic.FinCases

/-! The periodic transverse-field Ising chain has a hierarchy of commuting local conserved
quantities.

On the subdomain the exchange is `J = v vᵀ / d` and the field `b` is nonzero and orthogonal
to `v`. With `P = v·σ / |v|`, `R = b·σ / |b|` and `T = i R P`, the charge of order `n` is

`Q_n = ∑_j (P_j R_{j+1} ⋯ R_{j+n-1} T_{j+n} - T_j R_{j+1} ⋯ R_{j+n-1} P_{j+n})`,

a sum of translates of a self-adjoint density on `n + 1` sites. The witnesses are the charges
of order `n ≥ 2`, so the ranges are `3, 4, 5, …`, and the charge of range `k` is used on rings
of at least `2 k` sites.

One change of the on-site basis turns `P`, `R`, `T` into Z, X, Y (`IsingTransverse.Frame`).
In those axes the commutators are computed with Majorana operators on the ring cut at one
bond (`IsingTransverse.Charges`). The translation average removes the dependence on the cut,
so the two fermion-parity sectors are never separated. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
open IsingTransverse

/-- The exchange is along Z and the field is along X. -/
private noncomputable def transverseWitness : Parameters :=
  ⟨Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1], ![1, 0, 0]⟩

private theorem transverseWitness_isingTransverse : isingTransverse transverseWitness := by
  have le : transverseWitness.J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have pivot : transverseWitness.J 2 2 ≠ 0 := by simp [transverseWitness]
  refine ⟨?_, le_antisymm le (rank_pos_iff_entry.mpr ⟨2, 2, pivot⟩), ?_, ?_⟩
  · change transverseWitness.J.IsSymm
    rw [symmetric_iff_entries]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [transverseWitness]
  · rw [fieldPerpImage_iff_columns]
    intro j
    fin_cases j <;> simp [transverseWitness]
  · intro zero
    have e := congrFun zero 0
    simp [transverseWitness] at e

/-- The periodic transverse-field Ising chain has a sequence of mutually commuting
self-adjoint local conserved quantities of exact ranges `3, 4, 5, …`. The charge of range `k`
is present on every ring of at least `2 k` sites. -/
public theorem periodicIsingTransverse :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.isingTransverse := by
  have bound (p : Parameters) : EventualRangeBound (family .periodic p) 2 :=
    ⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  refine ⟨⟨transverseWitness, transverseWitness_isingTransverse⟩, fun p _ => ?_, fun p hp => ?_⟩
  · exact ⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      fun N _ => hamiltonian_isHermitian .periodic p N, 2, bound p⟩
  · obtain ⟨S, S', P, R, T, q, inv, hq, hh, hP, hR, hT, toZ, toX, toY, form⟩ :=
      exists_transverse_frame hp
    have inv' : S' * S = 1 := mul_eq_one_comm.mp inv
    refine ⟨2, ⟨bound p, fun s hs ⟨M, eventually⟩ => ?_⟩, fun a => a + 2, fun a => 2 * (a + 2),
      by norm_num, fun a _ => ⟨Nat.add_lt_add_right (Nat.lt_succ_self a) 2, le_rfl⟩,
      fun N hN => ?_⟩
    · have size : 2 ≤ max M 3 := by omega
      have mem : hamiltonian .periodic p (max M 3) ∈
          Chain.rangeLE (Fin 2) .periodic (max M 3) s := eventually (max M 3) size (le_max_left M 3)
      have moved := conj_mem_rangeLE inv (Chain.rangeLE_mono (by omega : s ≤ 1) mem)
      rw [form _ size] at moved
      exact axisHamiltonian_not_range_one (le_max_right M 3) hq moved
    · have two : 2 ≤ N := hN
      have : NeZero N := ⟨by omega⟩
      have fits (a : Available (fun a => 2 * (a + 2)) N) : a.val + 1 + 1 ≤ N := by
        have reached : 2 * (a.val + 2) ≤ N := a.2.2
        omega
      refine ⟨fun a => frameCharge P R T N (a.val + 1) (fits a), fun a => ?_, fun a c => ?_⟩
      · have one : 1 ≤ a.val := a.2.1
        have reached : 2 * (a.val + 2) ≤ N := a.2.2
        have moved := conj_frameCharge inv toZ toX toY (fits a)
        refine ⟨Chain.translationSum_isHermitian _ _ (frameDensity_isHermitian hP hR hT _),
          ⟨Chain.translationSum_mem_rangeLE (fits a) le_rfl _, ?_⟩, ?_⟩
        · have comm := commute_conj inv'
            (axisCharge_commute_hamiltonian (by omega : 2 ≤ a.val + 1) (by omega) (fits a) q hh)
          rw [← form N two, ← moved, conj_conj inv, conj_conj inv] at comm
          exact comm
        · intro mem
          have low : frameCharge P R T N (a.val + 1) (fits a) ∈
              Chain.rangeLE (Fin 2) .periodic N (a.val + 1) := mem
          have low' := conj_mem_rangeLE inv low
          rw [moved] at low'
          exact axisCharge_not_mem (by omega) (by omega) (fits a) low'
      · have ra : 2 * (a.val + 2) ≤ N := a.2.2
        have rc : 2 * (c.val + 2) ≤ N := c.2.2
        have comm := commute_conj inv'
          (axisCharge_commute (N := N) (by omega : 1 ≤ a.val + 1) (by omega : 1 ≤ c.val + 1)
            (by omega) (fits a) (fits c))
        rw [← conj_frameCharge inv toZ toX toY (fits a),
          ← conj_frameCharge inv toZ toX toY (fits c), conj_conj inv, conj_conj inv] at comm
        exact comm

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
