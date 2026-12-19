module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Examples
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge

/-! The periodic spin-1/2 chain with an isotropic exchange and a uniform field in any direction
has a local conserved quantity beyond its interaction range.

In the subdomain the exchange matrix is symmetric of rank three with one distinct eigenvalue,
so `J = a · 1` with `a ≠ 0` (`full_rank_scalar_iff`). The field `b` is not restricted. Let
`h_j = a (X_j X_{j+1} + Y_j Y_{j+1} + Z_j Z_{j+1})` be the exchange term on the bond `j, j + 1`
of the ring and `F_N = ∑_α b_α ∑_j σ^α_j` the field, so that `H_N = ∑_j h_j + F_N` for `N ≥ 2`.
The witness is

`Q_N = i ∑_j [h_j, h_{j+1}]`,

the same charge as at zero field. The proof works in the given axes and does not rotate the
field onto the Z axis.

* The interaction range is two: `H_N` is a sum of bond and on-site terms, and for `N ≥ 3` it
  does not have range one. The field has range one (`XXX.field_mem_rangeLE_one`), so `H_N` of
  range one would leave `∑_j h_j` of range one, which contains `σ^α_0 σ^β_1` with coefficient
  `J_{αβ} ≠ 0` for some `α, β` (`XYZZeroField.exchange_not_mem_range_one`).
* `Q_N` commutes with `∑_j h_j` for `N ≥ 4`, by the Reshetikhin identity for a symmetric
  exchange matrix (`XYZZeroField.exchange_localIdentity`) and the telescoping sum over the ring
  (`commute_translationSum_lie_bonds`).
* `Q_N` commutes with `F_N` for `N ≥ 3`. The isotropic density commutes with
  `σ^α ⊗ 1 + 1 ⊗ σ^α` for each axis `α` (`XXX.commute_siteSum_exchange_scalar`). An operator
  that commutes with the sum of an on-site matrix over its own sites commutes with the sum over
  the ring after it is placed there (`XXX.commute_siteSum_embed`), so `[h₁₂, h₂₃]` and each of
  its translates commute with `∑_j σ^α_j` (`XXX.commute_siteSum_translationSum_lie`,
  `XXX.commute_field_charge`).
* `Q_N` does not have range two for `N ≥ 4`: it contains `X_0 Z_1 Y_2` with coefficient
  `-2 a² ≠ 0` (`XXX.triple_scalar`, `XYZZeroField.charge_not_mem_range_two`). -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinHalfNearestNeighbor XYZZeroField XXX
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_translationSum_lie_bonds)

/-- The isotropic exchange with constant one, and no field. -/
private noncomputable def xxxWitness : Parameters :=
  ⟨1, 0⟩

private theorem xxxWitness_xxx : xxx xxxWitness :=
  (full_rank_scalar_iff xxxWitness).mpr ⟨1, one_ne_zero, (one_smul ℝ _).symm⟩

/-- The Hamiltonian has range two on every ring and not range one on rings of at least
three sites, so the interaction range is exactly two. The field is arbitrary. -/
private theorem interactionRange {p : Parameters} (rank : p.J.rank = 3) :
    Lean4QIntegrability.NoHigherLocalCharges.IsInteractionRange (periodic.family p) 2 := by
  refine ⟨⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩, ?_⟩
  rintro t ⟨M, eventually⟩
  by_contra small
  obtain ⟨α, β, ne⟩ := exists_couplings_ne_zero rank
  have size : 2 ≤ max M 3 := by omega
  have mem : hamiltonian .periodic p (max M 3) ∈
      Chain.rangeLE (Fin 2) .periodic (max M 3) 1 :=
    Chain.rangeLE_mono (by omega : t ≤ 1) (eventually (max M 3) size (le_max_left M 3))
  rw [hamiltonian_eq_exchange_add_field p size] at mem
  exact exchange_not_mem_range_one ne (le_max_right M 3)
    ((Submodule.add_mem_iff_left _ (field_mem_rangeLE_one .periodic p _)).mp mem)

/-- On every ring of at least four sites, `i ∑_j [h_j, h_{j+1}]` is conserved, has range at
most three and does not have range two. -/
private theorem charge {p : Parameters} (hp : xxx p) {N : ℕ} (hN : 4 ≤ N) :
    ∃ Q, Chain.IsLocalCharge .periodic 3 (hamiltonian .periodic p N) Q ∧
      Q ∉ Chain.rangeLE (Fin 2) .periodic N 2 := by
  obtain ⟨a, nonzero, scalar⟩ := (full_rank_scalar_iff p).mp hp
  have isotropic := couplings_scalar scalar
  have h₃ : 3 ≤ N := by omega
  have ne : triple (couplings p) (couplings p) 0 2 1 ≠ 0 := by
    rw [isotropic, triple_scalar]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr nonzero) (Complex.ofReal_ne_zero.mpr nonzero)
  refine ⟨Chain.translationSum .periodic h₃ (chargeDensity (couplings p)),
    ⟨Chain.translationSum_mem_rangeLE h₃ le_rfl _, ?_⟩, charge_not_mem_range_two ne hN⟩
  rw [hamiltonian_eq_exchange_add_field p (by omega)]
  refine Commute.add_left ?_ (commute_field_charge isotropic h₃)
  rw [translationSum_chargeDensity]
  exact (commute_translationSum_lie_bonds hN
    (exchange_localIdentity (couplings_isSymm hp.1))).smul_right _

/-- The periodic spin-1/2 chain with a symmetric exchange matrix of rank three and one distinct
eigenvalue fails the criterion in every uniform field: its interaction range is two, and every
ring of at least four sites has a conserved quantity of range three. -/
public theorem periodicXXX :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.xxx where
  nonempty := ⟨xxxWitness, xxxWitness_xxx⟩
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨M + 2, Nat.le_add_left 2 M, Nat.le_add_right M 2⟩,
      fun N _ => hamiltonian_isHermitian .periodic p N,
      2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  satisfies p hp := by
    apply Lean4QIntegrability.NoHigherLocalCharges.not_of_cofinal_charges
      (interactionRange hp.2.1) (by decide : 2 < 3)
    intro B
    obtain ⟨Q, hQ, above⟩ := charge hp (le_max_right B 4)
    have size : 2 ≤ max B 4 := by omega
    exact ⟨max B 4, size, le_max_left B 4, Q, hQ, above⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
