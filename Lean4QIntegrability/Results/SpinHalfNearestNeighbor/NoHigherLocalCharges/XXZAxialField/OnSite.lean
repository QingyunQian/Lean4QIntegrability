module

public import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge

/-! A uniform on-site term that commutes with the bond density commutes with the charge of
range three.

Let `f_k` be a one-site operator at site `k` of the ring and `h_j` a two-site operator on the
bond `j, j + 1`. Assume the identity on two sites

`[f ⊗ 1 + 1 ⊗ f, h] = 0`.

Then `F = ∑_k f_k` commutes with every `h_j`: the terms `f_j + f_{j+1}` commute with `h_j` by
the identity, and every other `f_k` acts on a site outside the bond
(`commute_translationSum_site_bond`). Hence `F` commutes with every commutator
`[h_j, h_{j+1}]` and with their sum over the ring (`commute_translationSum_site_lie_bonds`).
Nothing here depends on the model or on the on-site dimension. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField

open Chain (offset shift)
open ReshetikhinCondition (leftBond rightBond)
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_embed_of_disjoint embed_lie
  translationSum_lie_bonds)

-- The commutator of a ring as a Lie bracket, for the lemmas on sums.
attribute [local instance] LieRing.ofAssociativeRing

variable {d N : ℕ}

/-- A one-site operator on the first site of a bond. -/
def firstSite (f : Op (Fin d) (Fin 1)) : Op (Fin d) (Fin 2) :=
  Op.embed (shift 0 (by decide)) f

/-- The same operator on the second site of the bond. -/
def secondSite (f : Op (Fin d) (Fin 1)) : Op (Fin d) (Fin 2) :=
  Op.embed (shift 1 (by decide)) f

/-- The first site of the bond at `j` is the site `j`. -/
theorem embed_firstSite (h₁ : 1 ≤ N) (h₂ : 2 ≤ N) (j : Fin N) (f : Op (Fin d) (Fin 1)) :
    Op.embed (shift j h₂) (firstSite f) = Op.embed (shift j h₁) f := by
  rw [firstSite, Op.embed_embed]
  congr 1
  ext a
  fin_cases a
  simp

/-- The second site of the bond at `j` is the site `j + 1`. -/
theorem embed_secondSite (h₁ : 1 ≤ N) (h₂ : 2 ≤ N) (j : Fin N) (f : Op (Fin d) (Fin 1)) :
    Op.embed (shift j h₂) (secondSite f) = Op.embed (shift (offset j 1) h₁) f := by
  rw [secondSite, Op.embed_embed]
  congr 1
  ext a
  fin_cases a
  simp

/-- If `f ⊗ 1 + 1 ⊗ f` commutes with the bond density `h`, the sum of `f` over all sites of
the ring commutes with `h` on every bond. -/
theorem commute_translationSum_site_bond (h₂ : 2 ≤ N) {f : Op (Fin d) (Fin 1)}
    {h : Op (Fin d) (Fin 2)} (invariant : Commute (firstSite f + secondSite f) h) (j : Fin N) :
    Commute (Chain.translationSum .periodic (show 1 ≤ N by omega) f)
      (Op.embed (shift j h₂) h) := by
  have h₁ : 1 ≤ N := by omega
  have apart : j ≠ offset j 1 := by
    simpa using (shift j h₂).injective.ne (by decide : (0 : Fin 2) ≠ 1)
  rw [commute_iff_lie_eq]
  simp only [Chain.translationSum, Boundary.starts]
  rw [sum_lie, Finset.sum_eq_add j (offset j 1) apart]
  · rw [← add_lie, ← embed_firstSite h₁ h₂, ← embed_secondSite h₁ h₂, ← Op.embed_add,
      ← embed_lie, invariant.lie_eq, Op.embed_zero]
  · intro k _ hk
    refine (commute_embed_of_disjoint _ _ (fun a c => ?_) f h).lie_eq
    fin_cases a
    fin_cases c
    · simpa using hk.1
    · simpa using hk.2
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Under the same hypothesis the sum of `f` over all sites commutes with
`∑_j [h_j, h_{j+1}]`. -/
theorem commute_translationSum_site_lie_bonds (h₃ : 3 ≤ N) {f : Op (Fin d) (Fin 1)}
    {h : Op (Fin d) (Fin 2)} (invariant : Commute (firstSite f + secondSite f) h) :
    Commute (Chain.translationSum .periodic (show 1 ≤ N by omega) f)
      (Chain.translationSum .periodic h₃ ⁅leftBond h, rightBond h⁆) := by
  have h₂ : 2 ≤ N := by omega
  have bond := commute_translationSum_site_bond h₂ invariant
  rw [translationSum_lie_bonds h₂ h₃]
  refine Commute.sum_right _ _ _ fun j _ => ?_
  rw [Ring.lie_def]
  exact ((bond j).mul_right (bond _)).sub_right ((bond _).mul_right (bond j))

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField
