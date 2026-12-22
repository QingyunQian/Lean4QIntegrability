module

public import Lean4QIntegrability.Core.Blockade.BridgeConjugation

/-! # Changing volume commutes with separated layer conjugation -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {L M r : ℕ}

private theorem centered_action (h : r + 1 + 1 < L / 2) (D : BridgeOperator (2 * r + 1))
    (s : Finset (Fin L)) (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q) (t : ℝ) :
    let Q := centeredBridgeEquiv (by omega : r + 1 < L / 2) D
    (⟨exp (t • ∑ j ∈ s, flip .periodic j) * Q.val * exp ((-t) • ∑ j ∈ s, flip .periodic j),
      centeredBridgeAlgebra_conjugate_layer Q.property s sep t⟩ :
        centeredBridgeAlgebra L (r + 1 + 1)) =
      centeredBridgeEquiv h (bridgeLayer (centeredLayerSites h s) t * bridgeExtend D *
        bridgeLayer (centeredLayerSites h s) (-t)) := by
  apply Subtype.ext
  rw [centeredBridgeEquiv_conjugate h D s sep t, flipExponential_inv]
  rfl

/-- Agreement on the original arc, including both endpoints, is enough.
The exterior sites of the two layers may be entirely unrelated. -/
theorem centeredBridgeTransfer_layer (h : r + 1 + 1 < L / 2) (k : r + 1 + 1 < M / 2)
    (Q : centeredBridgeAlgebra L (r + 1))
    (s : Finset (Fin L)) (u : Finset (Fin M))
    (hs : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q)
    (hu : ∀ p ∈ u, ∀ q ∈ u, p ≠ q → Chain.offset p 1 ≠ q)
    (matchSites : ∀ j, centeredSite h j ∈ s ↔ centeredSite k j ∈ u) (t : ℝ) :
    (centeredBridgeTransfer h k
      ⟨exp (t • ∑ j ∈ s, flip .periodic j) * Q.val * exp ((-t) • ∑ j ∈ s, flip .periodic j),
        centeredBridgeAlgebra_conjugate_layer Q.property s hs t⟩).val =
      exp (t • ∑ j ∈ u, flip .periodic j) *
        (centeredBridgeTransfer (by omega : r + 1 < L / 2) (by omega : r + 1 < M / 2) Q).val *
        exp ((-t) • ∑ j ∈ u, flip .periodic j) := by
  have small : r + 1 < L / 2 := by omega
  obtain ⟨D, rfl⟩ := show ∃ D, centeredBridgeEquiv small D = Q from
    ⟨_, (centeredBridgeEquiv small).apply_symm_apply Q⟩
  have same : centeredLayerSites h s = centeredLayerSites k u := by
    ext j
    simp [centeredLayerSites, matchSites j]
  rw [centered_action h D s hs t, centeredBridgeTransfer_apply, same,
    centeredBridgeTransfer_apply, centeredBridgeEquiv_conjugate k D u hu t, flipExponential_inv]
  rfl

theorem centeredBridgeTransfer_evenFlips (h : r + 1 + 1 < L / 2) (k : r + 1 + 1 < M / 2)
    (Q : centeredBridgeAlgebra L (r + 1)) (hl : Even L) (hm : Even M) (t : ℝ) :
    (centeredBridgeTransfer h k
      ⟨exp (t • evenFlips L) * Q.val * exp ((-t) • evenFlips L),
        centeredBridgeAlgebra_conjugate_evenFlips Q.property hl t⟩).val =
      exp (t • evenFlips M) *
        (centeredBridgeTransfer (by omega : r + 1 < L / 2) (by omega : r + 1 < M / 2) Q).val *
        exp ((-t) • evenFlips M) := by
  let s (n : ℕ) := Finset.univ.filter (fun j : Fin n => Even j.val)
  have sep (n : ℕ) (even : Even n) := separated_of_same_parity even (s n) fun _ hp _ hq =>
    iff_of_true (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have agree (j) : centeredSite h j ∈ s L ↔ centeredSite k j ∈ s M := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and,
      centeredSite_even h hl, centeredSite_even k hm]
  simpa only [evenFlips, s, Finset.sum_filter] using
    centeredBridgeTransfer_layer h k Q (s L) (s M) (sep L hl) (sep M hm) agree t

theorem centeredBridgeTransfer_oddFlips (h : r + 1 + 1 < L / 2) (k : r + 1 + 1 < M / 2)
    (Q : centeredBridgeAlgebra L (r + 1)) (hl : Even L) (hm : Even M) (t : ℝ) :
    (centeredBridgeTransfer h k
      ⟨exp (t • oddFlips L) * Q.val * exp ((-t) • oddFlips L),
        centeredBridgeAlgebra_conjugate_oddFlips Q.property hl t⟩).val =
      exp (t • oddFlips M) *
        (centeredBridgeTransfer (by omega : r + 1 < L / 2) (by omega : r + 1 < M / 2) Q).val *
        exp ((-t) • oddFlips M) := by
  let s (n : ℕ) := Finset.univ.filter (fun j : Fin n => ¬Even j.val)
  have sep (n : ℕ) (even : Even n) := separated_of_same_parity even (s n) fun _ hp _ hq =>
    iff_of_false (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have agree (j) : centeredSite h j ∈ s L ↔ centeredSite k j ∈ s M := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and,
      centeredSite_even h hl, centeredSite_even k hm]
  simpa only [oddFlips, s, Finset.sum_filter, ite_not] using
    centeredBridgeTransfer_layer h k Q (s L) (s M) (sep L hl) (sep M hm) agree t

end Lean4QIntegrability.Blockade
