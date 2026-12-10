module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.CommutatorRange
public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.InteractionRange
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Hokkyo's strict two-site test identifies the entire bounded-commutator
space modulo one-site terms. Its generator can be taken to be the physical
Hamiltonian on every sufficiently large allowed ring. -/

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

attribute [local instance] LieRing.ofAssociativeRing

open HokkyoNonintegrability
open scoped InnerProductSpace

private noncomputable def coordinates {ι : Type*} [Fintype ι] :
    Matrix ι ι ℂ →ₗ[ℂ] EuclideanSpace ℂ (ι × ι) where
  toFun A := WithLp.toLp 2 (fun p => A p.2 p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem inner_coordinates {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    inner ℂ (coordinates A) (coordinates B) = (A.conjTranspose * B).trace := by
  change inner ℂ (WithLp.toLp 2 _) (WithLp.toLp 2 _) = _
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply, mul_comm]

/-- Subtracting a matrix in a given local subspace makes the residual orthogonal
to all of that subspace for the product-basis Hilbert–Schmidt pairing. -/
private theorem orthogonal_remainder {d N : ℕ} (V : Submodule ℂ (Op (Fin d) (Fin N)))
    (Q : Op (Fin d) (Fin N)) : ∃ L ∈ V, ∀ Y ∈ V, Orthogonal Y (Q - L) := by
  let W := V.map coordinates
  let P := W.orthogonalProjectionOnto (coordinates Q)
  obtain ⟨L, hL, eq⟩ := P.property
  refine ⟨L, hL, fun Y hY => ?_⟩
  have residual := W.sub_starProjection_mem_orthogonal (coordinates Q)
  have orth := (W.mem_orthogonal _).mp residual (coordinates Y) ⟨Y, hY, rfl⟩
  rw [Orthogonal, ← inner_coordinates, map_sub, eq]
  exact orth

/-- At sufficiently large allowed sizes, the Hamiltonian spans every two-local
candidate with a two-local commutator, modulo arbitrary one-local operators.
The converse includes all such one-local corrections. -/
public theorem twoLocalQuotient_iff {H : ChainFamily .periodic} (scope : Applicable H) :
    ∃ B : ℕ, 6 ≤ B ∧ ∀ N (hN : N ∈ H.sizes), B ≤ N → ∀ Q : Op (Fin H.dim) (Fin N),
      (Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 2 ∧
        ⁅H.hamiltonian N hN, Q⁆ ∈ Chain.rangeLE (Fin H.dim) .periodic N 2) ↔
      ∃! c : ℂ, Q - c • H.hamiltonian N hN ∈ Chain.rangeLE (Fin H.dim) .periodic N 1 := by
  obtain ⟨hd, _, _, h, u, density, strict, inj, B, six, unique⟩ := scope
  refine ⟨B, six, fun N hN large => ?_⟩
  let K := H.hamiltonian N hN
  let U := Chain.translationSum .periodic ((by decide : 2 ≤ 6).trans (six.trans large)) u
  let one := Chain.rangeLE (Fin H.dim) .periodic N 1
  let two := Chain.rangeLE (Fin H.dim) .periodic N 2
  have Ktwo : K ∈ two := by
    rw [show K = _ from (density.2 N hN (by omega)).symm]
    exact Chain.translationSum_mem_rangeLE _ le_rfl _
  have Kstrict : K ∉ one := by
    rw [show K = _ from (density.2 N hN (by omega)).symm]
    exact periodic_bond_sum_not_range_one (by omega) (density_not_range_one hd strict inj) (by omega)
  have lower {L : Op (Fin H.dim) (Fin N)} (low : L ∈ one) : ⁅K, L⁆ ∈ two := by
    rw [show K = _ from (density.2 N hN (by omega)).symm]
    exact bond_sum_lie_mem _ h low
  have project {Q : Op (Fin H.dim) (Fin N)} (q : Q ∈ two) (lie : ⁅K, Q⁆ ∈ two) :
      ∃ c : ℂ, Q - c • U ∈ one := by
    obtain ⟨L, hL, orth⟩ := orthogonal_remainder one Q
    have mem : Q - L ∈ two := two.sub_mem q (Chain.rangeLE_mono (by decide : 1 ≤ 2) hL)
    have bracket : ⁅K, Q - L⁆ ∈ two := by rw [lie_sub]; exact two.sub_mem lie (lower hL)
    obtain ⟨c, eq⟩ := (unique N hN large (Q - L)).mp ⟨mem, orth, bracket⟩
    refine ⟨c, ?_⟩
    change Q - L = c • U at eq
    simpa [← eq] using hL
  obtain ⟨a, ha⟩ := project Ktwo (by rw [lie_self]; exact two.zero_mem)
  have ne : a ≠ 0 := by
    rintro rfl
    exact Kstrict (by simpa using ha)
  intro Q
  constructor
  · rintro ⟨hQ, hLie⟩
    obtain ⟨c, hc⟩ := project hQ hLie
    have eq : Q - (c / a) • K = (Q - c • U) - (c / a) • (K - a • U) := by
      rw [smul_sub, smul_smul, div_mul_cancel₀ _ ne]
      abel
    have low : Q - (c / a) • K ∈ one := eq ▸ one.sub_mem hc (one.smul_mem _ ha)
    refine ⟨c / a, low, fun b hb => ?_⟩
    by_contra diff
    have dn : b - c / a ≠ 0 := sub_ne_zero.mpr diff
    have res : (b - c / a) • K ∈ one := by
      have sub := one.sub_mem low hb
      change (Q - (c / a) • K) - (Q - b • K) ∈ one at sub
      rw [sub_smul]
      convert sub using 1
      abel
    apply Kstrict
    simpa [smul_smul, dn] using one.smul_mem (b - c / a)⁻¹ res
  · rintro ⟨c, low, _⟩
    change Q - c • K ∈ one at low
    have eq : Q = (Q - c • K) + c • K := (sub_add_cancel _ _).symm
    constructor
    · exact eq ▸ two.add_mem (Chain.rangeLE_mono (by decide : 1 ≤ 2) low) (two.smul_mem _ Ktwo)
    · have hL := lower low
      simpa [lie_sub, lie_smul] using hL

/-- Under the three-site exclusion, each three-local conserved operator is a
multiple of the physical Hamiltonian plus a conserved one-local operator. -/
public theorem threeLocalCharge_decomposition {H : ChainFamily .periodic}
    (scope : Applicable H) (test : Satisfies H) :
    ∃ B : ℕ, 6 ≤ B ∧ ∀ N (hN : N ∈ H.sizes), B ≤ N → ∀ Q,
      Chain.IsLocalCharge .periodic 3 (H.hamiltonian N hN) Q →
      ∃ c : ℂ, Chain.IsLocalCharge .periodic 1 (H.hamiltonian N hN)
        (Q - c • H.hamiltonian N hN) := by
  obtain ⟨B₂, six, quotient⟩ := twoLocalQuotient_iff scope
  obtain ⟨B₃, _, drop⟩ := three_local_charges_drop test
  refine ⟨max B₂ B₃, six.trans (le_max_left _ _), fun N hN large Q charge => ?_⟩
  obtain ⟨c, low, _⟩ := (quotient N hN ((le_max_left _ _).trans large) Q).mp
    ⟨drop N hN ((le_max_right _ _).trans large) Q charge,
      by rw [charge.2.lie_eq]; exact Submodule.zero_mem _⟩
  refine ⟨c, low, ?_⟩
  rw [commute_iff_lie_eq, lie_sub, lie_smul, charge.2.lie_eq, lie_self, smul_zero, sub_zero]

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
