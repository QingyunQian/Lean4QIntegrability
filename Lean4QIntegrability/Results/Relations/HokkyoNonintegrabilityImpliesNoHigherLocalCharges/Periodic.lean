module

public import Lean4QIntegrability.Tasks.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.FiniteReduction

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

open Highest PhysicalStrings FiniteReduction
attribute [local instance] LieRing.ofAssociativeRing

/-- On periodic nearest-neighbor chains satisfying Hokkyo's scope assumptions,
the three-site test eliminates every higher finite-range local conserved charge. -/
public theorem periodic : Tasks.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.periodic := by
  intro H _ scope satisfies
  refine ⟨noHigher_applicable scope, 2, interactionRange_two scope, ?_⟩
  obtain ⟨B₂,six₂,twoTest⟩ := twoLocalQuotient_iff scope
  obtain ⟨dim,_,_,h,u,density,strict,inj,_⟩ := scope
  obtain ⟨B₃,six₃,threeTest⟩ := satisfies
  intro k high
  refine ⟨max (max B₂ B₃) (2 * (k + 1)), ?_⟩
  intro N hN large Q charge
  have B2 : B₂ ≤ N := by omega
  have B3 : B₃ ≤ N := by omega
  have six : 6 ≤ N := by omega
  have hd : 0 < H.dim := by omega
  have fits : 2 ≤ N := by omega
  have hH := density.2 N hN fits
  let T := physicalExtensions N hd strict inj
  have unique : ∀ X : Highest H.dim N 0, T.right 0 X = T.left 0 X → ∃ c : ℂ, X = c • top h hd 0 := by
    apply base_unique hd strict inj six
    intro X low bounded
    rw [hH] at bounded ⊢
    exact ((twoTest N hN B2 X).mp ⟨low,bounded⟩).exists
  have base : (insertions (N := N) h hd strict inj).base ≠ 0 := by
    apply base_nonzero hd strict inj dim six
    intro X low bounded
    rw [hH] at bounded
    exact threeTest N hN B3 X low bounded
  have comm : ⁅Chain.translationSum .periodic fits h,Q⁆ = 0 := by rw [hH]; exact charge.2.lie_eq
  have descend (n : ℕ) (room : 2 * (n + 3) ≤ N)
      (localQ : Q ∈ Chain.rangeLE (Fin H.dim) .periodic N (n + 2)) :
      Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 2 := by
    induction n with
    | zero => exact localQ
    | succ n ih =>
      apply ih (by omega)
      exact conserved_drop hd strict inj n room unique base Q localQ comm
  apply descend (k - 2) (by omega)
  simpa only [Nat.sub_add_cancel (by omega : 2 ≤ k)] using charge.1

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
