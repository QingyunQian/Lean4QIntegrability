module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Examples
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Uniaxial
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge

/-! The periodic spin-1/2 chain with a symmetric exchange matrix of rank three, two distinct
exchange eigenvalues and a field on the axis of the simple eigenvalue has a local conserved
quantity beyond its interaction range.

Let `h_j = ∑_{αβ} J_{αβ} σ^α_j σ^β_{j+1}` be the exchange term on the bond `j, j + 1` of the
ring and `f_k = ∑_α b_α σ^α_k` the field term at site `k`, so that `H_N = ∑_j h_j + ∑_k f_k`
for `N ≥ 2` (`XXZAxialField.hamiltonian_eq`). The witness is the same as at zero field,

`Q_N = i ∑_j [h_j, h_{j+1}]`,

a sum of translates of a density on three sites. The proof works in the given axes and does
not rotate the simple axis to Z. It reuses the zero-field proof for a general symmetric
exchange matrix in `XYZZeroField/` and adds the field.

* The interaction range is two: `H_N` is a sum of bond and site terms. The field term has
  range one, and for `N ≥ 3` the exchange part contains `σ^α_0 σ^β_1` with coefficient
  `J_{αβ}`, which is nonzero for some `α, β` (`XYZZeroField.exchange_not_mem_range_one`), so
  `H_N` does not have range one at any field.
* `Q_N` commutes with the exchange part for `N ≥ 4`, by the Reshetikhin identity of the
  exchange density (`XYZZeroField.exchange_localIdentity`) and the telescoping sum over the
  ring (`commute_translationSum_lie_bonds`).
* `Q_N` commutes with the field part. On two sites
  `[f ⊗ 1 + 1 ⊗ f, h] = 2i ∑_{dg} τ_{dg} σ^d ⊗ σ^g` with `τ = [b]_× J - J [b]_×`
  (`XXZAxialField.zeeman_commutator`). In this region `J = a + (c - a) u uᵀ` with a unit
  vector `u` and `b = t u` (`uniaxial_iff`, `fieldOnSimpleAxis_iff_multiple`), so `τ = 0`
  (`XXZAxialField.torque_eq_zero`). The field part then commutes with every `h_j`, hence with
  every `[h_j, h_{j+1}]` (`XXZAxialField.commute_translationSum_site_lie_bonds`).
* `Q_N` does not have range two for `N ≥ 4`: it contains `X_0 σ^e_1 Y_2` with coefficient
  `-2 (J_0 × J_1)_e`, and `det J ≠ 0` makes one of the three coefficients nonzero
  (`XYZZeroField.exists_triple_ne_zero`, `XYZZeroField.charge_not_mem_range_two`). With the
  simple axis along Z this is the coefficient `-2 J_x J_y` of `X_0 Z_1 Y_2`.

The two distinct eigenvalues and the position of the field enter only through `τ = 0` and the
witness of nonemptiness. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinHalfNearestNeighbor XYZZeroField XXZAxialField
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_translationSum_lie_bonds)

/-- Exchange constant one in the XY plane and two along Z, with a unit field along Z. -/
private noncomputable def axialWitness : Parameters :=
  ⟨axialMatrix 1 2 (Pi.single 2 1), Pi.single 2 1⟩

private theorem axialWitness_xxzAxialField : xxzAxialField axialWitness := by
  have unit : dotProduct (Pi.single 2 1 : Fin 3 → ℝ) (Pi.single 2 1) = 1 := by simp
  have ne : (1 : ℝ) ≠ 2 := by norm_num
  obtain ⟨symm, rank, count⟩ := (uniaxial_iff axialWitness).mpr
    ⟨1, 2, _, one_ne_zero, two_ne_zero, ne, unit, rfl⟩
  exact ⟨symm, rank, count,
    (fieldOnSimpleAxis_iff_multiple axialWitness unit ne rfl).mpr ⟨1, fun i => by
      simp [axialWitness]⟩⟩

/-- The Hamiltonian has range two on every ring and not range one on rings of at least
three sites, at every field, so the interaction range is exactly two. -/
private theorem interactionRange {p : Parameters} (rank : p.J.rank = 3) :
    Lean4QIntegrability.NoHigherLocalCharges.IsInteractionRange (periodic.family p) 2 := by
  refine ⟨⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩, ?_⟩
  rintro t ⟨M, eventually⟩
  by_contra small
  obtain ⟨α, β, ne⟩ := exists_couplings_ne_zero rank
  have size : 2 ≤ max M 3 := by omega
  have mem : hamiltonian .periodic p (max M 3) ∈
      Chain.rangeLE (Fin 2) .periodic (max M 3) t := eventually (max M 3) size (le_max_left M 3)
  have field : Chain.translationSum .periodic (show 1 ≤ max M 3 by omega)
      (zeeman (fieldVector p)) ∈ Chain.rangeLE (Fin 2) .periodic (max M 3) 1 :=
    Chain.translationSum_mem_rangeLE _ le_rfl _
  have rest := Submodule.sub_mem _ (Chain.rangeLE_mono (by omega : t ≤ 1) mem) field
  rw [hamiltonian_eq p size, add_sub_cancel_right] at rest
  exact exchange_not_mem_range_one ne (le_max_right M 3) rest

/-- On every ring of at least four sites, `i ∑_j [h_j, h_{j+1}]` is conserved, has range at
most three and does not have range two. -/
private theorem charge {p : Parameters} (hp : xxzAxialField p) {N : ℕ} (hN : 4 ≤ N) :
    ∃ Q, Chain.IsLocalCharge .periodic 3 (hamiltonian .periodic p N) Q ∧
      Q ∉ Chain.rangeLE (Fin 2) .periodic N 2 := by
  have h₃ : 3 ≤ N := by omega
  have symm : p.J.IsSymm := hp.1
  obtain ⟨e, ne⟩ := exists_triple_ne_zero symm hp.2.1
  refine ⟨Chain.translationSum .periodic h₃ (chargeDensity (couplings p)),
    ⟨Chain.translationSum_mem_rangeLE h₃ le_rfl _, ?_⟩, charge_not_mem_range_two ne hN⟩
  rw [hamiltonian_eq p (by omega), translationSum_chargeDensity]
  exact ((commute_translationSum_lie_bonds hN
    (exchange_localIdentity (couplings_isSymm symm))).add_left
      (commute_translationSum_site_lie_bonds h₃
        (commute_zeeman_exchange (torque_eq_zero hp)))).smul_right _

/-- The periodic spin-1/2 chain with a symmetric exchange matrix of rank three, two distinct
exchange eigenvalues and a field on the axis of the simple eigenvalue fails the criterion: its
interaction range is two, and every ring of at least four sites has a conserved quantity of
range three. -/
public theorem periodicXXZAxialField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.xxzAxialField where
  nonempty := ⟨axialWitness, axialWitness_xxzAxialField⟩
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
