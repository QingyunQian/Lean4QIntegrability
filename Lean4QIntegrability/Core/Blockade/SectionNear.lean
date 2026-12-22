module

public import Lean4QIntegrability.Core.Blockade.BridgeSupport
public import Lean4QIntegrability.Core.Blockade.SectionSplitTerms
public import Lean4QIntegrability.Core.Blockade.SignedCutoff
public import Lean4QIntegrability.Core.Matrix.BandTruncation
public import Lean4QIntegrability.Core.Matrix.PolarTerm

/-! # Fixed signed sites in the truncated polar generator -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

open Matrix MatrixPath Filter
open scoped Matrix.Norms.L2Operator

local notation (name := nearHSAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ)

variable (t : ℝ) (N : ℕ)
  (single : ∀ (d : ℤ) {x : ∀ L, HSFiber L}, Approximable evenLengths bridgeSections x →
    Approximable evenLengths bridgeSections (fun L =>
      T (polarTerm (hsAd (splitProduct (evenFlips L) (oddFlips L) t))
        (signedHsSplitTerm d t L)) (x L)))
  {x : ∀ L, HSFiber L}

include single

/-- A finite set of signed sites is independent of the length. The
projection on the right is applied before the site directions. -/
theorem approximable_bandTruncation_signed (s : Finset ℤ)
    (hx : Approximable evenLengths bridgeSections x) :
    Approximable evenLengths bridgeSections (fun L =>
      T (bandTruncation (centeredBridgeBlocks L) N
        (∑ d ∈ s, polarTerm (hsAd (splitProduct (evenFlips L) (oddFlips L) t))
          (signedHsSplitTerm d t L))) (x L)) := by
  let A (d : ℤ) (L : ℕ) :=
    polarTerm (hsAd (splitProduct (evenFlips L) (oddFlips L) t)) (signedHsSplitTerm d t L)
  let P (L : ℕ) := ∑ j : Fin (L / 2 + 1) with j.val ≤ N, centeredBridgeBlocks L j
  have inner := approximable_centeredBridgeBlocks_sum hx N
  have middle : Approximable evenLengths bridgeSections
      (fun L => T (∑ d ∈ s, A d L) (T (P L) (x L))) := by
    have sum := Approximable.sum (J := s) (X := fun d L => T (A d L) (T (P L) (x L)))
      (fun d _ => single d inner)
    refine sum.congr (Eventually.of_forall fun L => ?_)
    simp only [Finset.sum_apply, map_sum, _root_.sum_apply]
  refine (approximable_centeredBridgeBlocks_sum middle N).congr
    (Eventually.of_forall fun L => ?_)
  rw [bandTruncation, map_mul, map_mul]
  rfl

/-- A fixed cutoff in the site sum becomes a fixed interval of signed
displacements as soon as the two ends cannot meet. -/
theorem approximable_bandTruncation_near (r : ℕ) (hx : Approximable evenLengths bridgeSections x) :
    Approximable evenLengths bridgeSections (fun L =>
      T (bandTruncation (centeredBridgeBlocks L) N
        (∑ j : Fin L with splitCutoff j ≤ r,
          polarTerm (hsAd (splitProduct (evenFlips L) (oddFlips L) t))
            (hsSplitTerm L t j))) (x L)) := by
  refine (approximable_bandTruncation_signed t N single
    (Finset.Icc (-(r + 1 : ℤ)) (r + 1)) hx).congr ?_
  filter_upwards [eventually_room r] with L room
  rw [sum_splitCutoff_eq_signed r (by omega : 2 * (r + 1) < L)]
  simp only [signedHsSplitTerm_apply _ _ (by omega : 0 < L)]

end Lean4QIntegrability.Blockade
