module

public import Lean4QIntegrability.Tasks.XXZ.NoHigherLocalCharges
import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Examples
import Lean4QIntegrability.Models.XXZ.Lemmas
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Coefficients

/-! The zero-field periodic XXZ chain has a local conserved quantity beyond its interaction
range, at every real anisotropy `Δ`.

Let `h_j = X_j X_{j+1} + Y_j Y_{j+1} + Δ Z_j Z_{j+1}` be the density on the bond `j, j + 1`
of the ring, so that `H_N = ∑_j h_j` for `N ≥ 2`. The witness is

`Q_N = i ∑_j [h_j, h_{j+1}]`,

a sum of translates of a density on three sites.

* The interaction range is two: `H_N` is a sum of bond terms, and for `N ≥ 3` it contains
  `X_0 X_1` with coefficient one, so it does not have range one
  (`ZeroField.hamiltonian_not_mem_range_one`).
* `Q_N` commutes with `H_N` for `N ≥ 4`. The density satisfies the Reshetikhin identity
  `[h₁₂ + h₂₃, [h₁₂, h₂₃]] = K₂₃ - K₁₂` (`ZeroField.density_localIdentity`), and for every
  bond density with this identity the Jacobi identity and a telescoping sum over the ring give
  the conservation (`ZeroField.commute_translationSum_lie_bonds`).
* `Q_N` does not have range two for `N ≥ 4`: it contains `X_0 Z_1 Y_2` with coefficient `-2`,
  independent of `Δ` (`ZeroField.charge_not_mem_range_two`).

So at `k = 3` every ring of at least four sites carries a conserved quantity of range at most
three that does not have range two, and no size threshold removes it. -/

namespace Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges

open ZeroField

/-- The Hamiltonian has range two on every ring and not range one on rings of at least
three sites, so the interaction range is exactly two. -/
private theorem interactionRange {p : XXZ.Parameters} (hp : XXZ.zeroField p) :
    Lean4QIntegrability.NoHigherLocalCharges.IsInteractionRange (XXZ.periodic.family p) 2 := by
  refine ⟨⟨0, fun N _ _ => XXZ.hamiltonian_mem_rangeLE .periodic p N⟩, ?_⟩
  rintro t ⟨M, eventually⟩
  by_contra small
  have size : 1 ≤ max M 3 := by omega
  have mem : XXZ.hamiltonian .periodic p (max M 3) ∈
      Chain.rangeLE (Fin 2) .periodic (max M 3) t := eventually (max M 3) size (le_max_left M 3)
  exact hamiltonian_not_mem_range_one hp (le_max_right M 3)
    (Chain.rangeLE_mono (by omega : t ≤ 1) mem)

/-- On every ring of at least four sites, `i ∑_j [h_j, h_{j+1}]` is conserved, has range at
most three and does not have range two. -/
private theorem charge {p : XXZ.Parameters} (hp : XXZ.zeroField p) {N : ℕ} (hN : 4 ≤ N) :
    ∃ Q, Chain.IsLocalCharge .periodic 3 (XXZ.hamiltonian .periodic p N) Q ∧
      Q ∉ Chain.rangeLE (Fin 2) .periodic N 2 := by
  have h₃ : 3 ≤ N := by omega
  refine ⟨Chain.translationSum .periodic h₃ (chargeDensity p.Δ),
    ⟨Chain.translationSum_mem_rangeLE h₃ le_rfl _, ?_⟩, charge_not_mem_range_two hN p.Δ⟩
  rw [hamiltonian_eq_translationSum hp (by omega), translationSum_chargeDensity]
  exact (commute_translationSum_lie_bonds hN (density_localIdentity p.Δ)).smul_right _

/-- The zero-field periodic XXZ chain fails the criterion at every real anisotropy: its
interaction range is two, and every ring of at least four sites has a conserved quantity of
range three. -/
public theorem periodicZeroField : Tasks.XXZ.NoHigherLocalCharges.periodic.zeroField where
  nonempty := ⟨⟨0, fun _ _ => 0⟩, fun _ _ => rfl⟩
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨M + 1, Nat.le_add_left 1 M, Nat.le_add_right M 1⟩,
      fun N _ => XXZ.hamiltonian_isHermitian .periodic p N,
      2, 0, fun N _ _ => XXZ.hamiltonian_mem_rangeLE .periodic p N⟩
  satisfies p hp := by
    apply Lean4QIntegrability.NoHigherLocalCharges.not_of_cofinal_charges (interactionRange hp)
      (by decide : 2 < 3)
    intro B
    obtain ⟨Q, hQ, above⟩ := charge hp (le_max_right B 4)
    have size : 1 ≤ max B 4 := by omega
    exact ⟨max B 4, size, le_max_left B 4, Q, hQ, above⟩

end Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges
