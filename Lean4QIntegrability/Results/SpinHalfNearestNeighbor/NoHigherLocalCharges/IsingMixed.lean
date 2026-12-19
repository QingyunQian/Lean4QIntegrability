module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Drop
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.InteractionRange
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Reduction

/-! The periodic spin-1/2 chain with a symmetric rank-one exchange and a field that is
neither along the exchange axis nor orthogonal to it has no local conserved quantity beyond
its interaction range two.

One global change of the on-site basis turns the Hamiltonian into the mixed-field Ising chain
in fixed axes (`IsingMixed.exists_axis_form`). There every conserved quantity of range at most
`k + 1` has range at most `k` once `k ≥ 2` and `N ≥ 2 (k + 1) + 3` (`IsingMixed.dropAt`).
Descending from `k` to two needs `N ≥ 2 k + 3`, which is the threshold proved here. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinHalfNearestNeighbor IsingMixed

/-- The exchange is along Z and the field has equal X and Z components. -/
private noncomputable def witness : Parameters :=
  ⟨Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1], ![1, 0, 1]⟩

private theorem witness_isingMixed : isingMixed witness := by
  have le : witness.J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have pivot : witness.J 2 2 ≠ 0 := by simp [witness]
  refine ⟨?_, le_antisymm le (rank_pos_iff_entry.mpr ⟨2, 2, pivot⟩), ?_, ?_⟩
  · change witness.J.IsSymm
    rw [symmetric_iff_entries]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [witness]
  · rw [fieldInImage_iff_pivot witness pivot fun k l => rank_le_one_iff_minors.mp le 2 k 2 l]
    rintro ⟨t, ht⟩
    have e := ht 0
    simp [witness] at e
  · rw [fieldPerpImage_iff_columns]
    intro h
    have e := h 2
    simp [witness] at e

/-- In fixed axes, each range above two drops to two on a ring of at least `2 k + 3` sites. -/
private theorem axis_range_two {q : AxisParameters} (hq : nonzeroCouplings q) (k : ℕ)
    (hk : 2 ≤ k) : ∀ N, 2 * k + 3 ≤ N → ∀ Q,
      Chain.IsLocalCharge .periodic k (axisHamiltonian .periodic q N) Q →
        Q ∈ Chain.rangeLE (Fin 2) .periodic N 2 := by
  induction k, hk using Nat.le_induction with
  | base => exact fun N _ Q hQ => hQ.1
  | succ k hk ih =>
    intro N hN Q hQ
    exact ih N (by omega) Q ⟨dropAt hq hk (by omega) Q hQ, hQ.2⟩

/-- The Hamiltonian has range two on every ring and not range one on rings of at least
three sites, so the interaction range is exactly two. -/
private theorem interactionRange {p : Parameters} (hp : isingMixed p) :
    Lean4QIntegrability.NoHigherLocalCharges.IsInteractionRange
      (SpinHalfNearestNeighbor.periodic.family p) 2 := by
  obtain ⟨S, S', q, inv, hq, form⟩ := exists_axis_form hp
  refine ⟨⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩, ?_⟩
  rintro t ⟨M, eventually⟩
  by_contra small
  have size : 2 ≤ max M 3 := by omega
  have mem : hamiltonian .periodic p (max M 3) ∈ Chain.rangeLE (Fin 2) .periodic (max M 3) t :=
    eventually (max M 3) size (le_max_left M 3)
  have moved := conj_mem_rangeLE inv (Chain.rangeLE_mono (by omega : t ≤ 1) mem)
  rw [form _ size] at moved
  exact axisHamiltonian_not_range_one (le_max_right M 3) hq.1 moved

/-- The periodic mixed-field Ising subdomain has no local conserved quantity of range above
two: at each range `k > 2`, every ring of at least `2 k + 3` sites qualifies. -/
public theorem periodicIsingMixed :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.isingMixed where
  nonempty := ⟨witness, witness_isingMixed⟩
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨M + 2, Nat.le_add_left 2 M, Nat.le_add_right M 2⟩,
      fun N _ => hamiltonian_isHermitian .periodic p N,
      2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  satisfies p hp := by
    obtain ⟨S, S', q, inv, hq, form⟩ := exists_axis_form hp
    refine ⟨2, interactionRange hp, fun k hk => ⟨2 * k + 3, fun N hN large Q hQ => ?_⟩⟩
    have size : 2 ≤ N := hN
    have charge : Chain.IsLocalCharge .periodic k (hamiltonian .periodic p N) Q := hQ
    have moved := isLocalCharge_conj inv charge
    rw [form N size] at moved
    have low := axis_range_two hq k hk.le N large _ moved
    have back := conj_mem_rangeLE (mul_eq_one_comm.mp inv) low
    have undo : conj S' S (conj S S' Q) = Q := conj_conj inv (Q : Op (Fin 2) (Fin N))
    rw [undo] at back
    exact back

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
