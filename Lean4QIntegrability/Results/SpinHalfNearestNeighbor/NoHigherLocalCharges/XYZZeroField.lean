module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Examples
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge

/-! The zero-field periodic spin-1/2 chain with a symmetric exchange matrix of rank three has a
local conserved quantity beyond its interaction range.

Let `h_j = ∑_{αβ} J_{αβ} σ^α_j σ^β_{j+1}` be the exchange term on the bond `j, j + 1` of the
ring, so that `H_N = ∑_j h_j` for `N ≥ 2` at zero field. The witness is

`Q_N = i ∑_j [h_j, h_{j+1}]`,

a sum of translates of a density on three sites. The proof works in the given axes, for an
arbitrary symmetric `J`, and does not diagonalize the exchange matrix.

* The interaction range is two: `H_N` is a sum of bond terms, and for `N ≥ 3` it contains
  `σ^α_0 σ^β_1` with coefficient `J_{αβ}`, which is nonzero for some `α, β`
  (`XYZZeroField.exchange_not_mem_range_one`).
* `Q_N` commutes with `H_N` for `N ≥ 4`. The density satisfies the Reshetikhin identity
  `[h₁₂ + h₂₃, [h₁₂, h₂₃]] = K₂₃ - K₁₂` with `K = ∑_{αβ} [4 (tr(J²) J - J³)]_{αβ} σ^α ⊗ σ^β`
  (`XYZZeroField.exchange_localIdentity`), and for every bond density with this identity the
  sum over the ring telescopes (`commute_translationSum_lie_bonds`, proved with the zero-field
  XXZ chain in `Results/XXZ/NoHigherLocalCharges/ZeroField/BoostCharge.lean`).
* `Q_N` does not have range two for `N ≥ 4`: it contains `X_0 σ^e_1 Y_2` with coefficient
  `-2 (J_0 × J_1)_e`, where `J_0, J_1, J_2` are the rows of `J`. Since
  `det J = J_2 · (J_0 × J_1) ≠ 0`, one of the three coefficients is nonzero
  (`XYZZeroField.exists_triple_ne_zero`, `XYZZeroField.charge_not_mem_range_two`). In principal
  axes this is the coefficient `-2 J_x J_y` of `X_0 Z_1 Y_2`.

The argument uses that `J` is symmetric, that its rank is three and that the field vanishes.
The number of distinct eigenvalues enters only through the witness of nonemptiness. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinHalfNearestNeighbor XYZZeroField
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_translationSum_lie_bonds)

/-- Exchange constants one, two and three along X, Y and Z, and no field. -/
private noncomputable def xyzWitness : Parameters :=
  ⟨Matrix.diagonal ![1, 2, 3], 0⟩

private theorem xyzWitness_xyzZeroField : xyzZeroField xyzWitness := by
  have spectrum := full_rank_of_three_eigenpairs xyzWitness (a := ![1, 2, 3])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      refine ⟨Pi.single i 1, ⟨i, by simp⟩, fun k => ?_⟩
      fin_cases i <;> fin_cases k <;> simp [xyzWitness, Matrix.diagonal])
  exact ⟨Matrix.isSymm_diagonal _, spectrum.1, spectrum.2, rfl⟩

/-- The Hamiltonian has range two on every ring and not range one on rings of at least
three sites, so the interaction range is exactly two. -/
private theorem interactionRange {p : Parameters} (rank : p.J.rank = 3) (hb : p.b = 0) :
    Lean4QIntegrability.NoHigherLocalCharges.IsInteractionRange (periodic.family p) 2 := by
  refine ⟨⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩, ?_⟩
  rintro t ⟨M, eventually⟩
  by_contra small
  obtain ⟨α, β, ne⟩ := exists_couplings_ne_zero rank
  have size : 2 ≤ max M 3 := by omega
  have mem : hamiltonian .periodic p (max M 3) ∈
      Chain.rangeLE (Fin 2) .periodic (max M 3) t := eventually (max M 3) size (le_max_left M 3)
  rw [hamiltonian_eq_translationSum hb size] at mem
  exact exchange_not_mem_range_one ne (le_max_right M 3)
    (Chain.rangeLE_mono (by omega : t ≤ 1) mem)

/-- On every ring of at least four sites, `i ∑_j [h_j, h_{j+1}]` is conserved, has range at
most three and does not have range two. -/
private theorem charge {p : Parameters} (symm : p.J.IsSymm) (rank : p.J.rank = 3)
    (hb : p.b = 0) {N : ℕ} (hN : 4 ≤ N) :
    ∃ Q, Chain.IsLocalCharge .periodic 3 (hamiltonian .periodic p N) Q ∧
      Q ∉ Chain.rangeLE (Fin 2) .periodic N 2 := by
  have h₃ : 3 ≤ N := by omega
  obtain ⟨e, ne⟩ := exists_triple_ne_zero symm rank
  refine ⟨Chain.translationSum .periodic h₃ (chargeDensity (couplings p)),
    ⟨Chain.translationSum_mem_rangeLE h₃ le_rfl _, ?_⟩, charge_not_mem_range_two ne hN⟩
  rw [hamiltonian_eq_translationSum hb (by omega), translationSum_chargeDensity]
  exact (commute_translationSum_lie_bonds hN
    (exchange_localIdentity (couplings_isSymm symm))).smul_right _

/-- The zero-field periodic spin-1/2 chain with a symmetric exchange matrix of rank three and
three distinct eigenvalues fails the criterion: its interaction range is two, and every ring of
at least four sites has a conserved quantity of range three. -/
public theorem periodicXYZZeroField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.xyzZeroField where
  nonempty := ⟨xyzWitness, xyzWitness_xyzZeroField⟩
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨M + 2, Nat.le_add_left 2 M, Nat.le_add_right M 2⟩,
      fun N _ => hamiltonian_isHermitian .periodic p N,
      2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  satisfies p hp := by
    obtain ⟨symm, rank, -, hb⟩ := hp
    apply Lean4QIntegrability.NoHigherLocalCharges.not_of_cofinal_charges
      (interactionRange rank hb) (by decide : 2 < 3)
    intro B
    obtain ⟨Q, hQ, above⟩ := charge symm rank hb (le_max_right B 4)
    have size : 2 ≤ max B 4 := by omega
    exact ⟨max B 4, size, le_max_left B 4, Q, hQ, above⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
