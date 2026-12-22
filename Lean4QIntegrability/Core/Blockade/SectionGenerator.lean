module

public import Lean4QIntegrability.Core.Blockade.SectionNear
public import Lean4QIntegrability.Core.Blockade.SplitGeneratorTail

/-! # Approximation by fixed sections after truncating the polar generator -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

open Matrix MatrixPath Filter
open scoped Matrix.Norms.L2Operator

local notation (name := generatorHSAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ)

theorem split_generator_eq_sum (L : ℕ) (t : ℝ) :
    generator (splitUnitary (hsLie (evenFlips L)) (hsLie (oddFlips L))) t =
      ∑ j, polarTerm (hsAd (splitProduct (evenFlips L) (oddFlips L) t)) (hsSplitTerm L t j) := by
  let D := fun u => hsAd (splitProduct (evenFlips L) (oddFlips L) u)
  have smooth := contDiff_hsAd (contDiff_splitProduct (evenFlips L) (oddFlips L))
    (splitProduct_isUnit _ _)
  have eq : splitUnitary (hsLie (evenFlips L)) (hsLie (oddFlips L)) =
      fun u => polar (D u) := by
    funext u
    rw [splitUnitary, ← hsAd_splitProduct]
  rw [eq]
  exact (sum_polarTerm (D := D) smooth.continuous
    (fun _ => hsAd_isUnit (splitProduct_isUnit _ _ _))
    (smooth.differentiable (by simp) _) (sum_hsSplitTerm L t)).symm

private theorem generator_partition (L : ℕ) (t : ℝ) (r : ℕ) :
    generator (splitUnitary (hsLie (evenFlips L)) (hsLie (oddFlips L))) t =
      (∑ j : Fin L with splitCutoff j ≤ r,
        polarTerm (hsAd (splitProduct (evenFlips L) (oddFlips L) t)) (hsSplitTerm L t j)) +
      ∑ j : Fin L with r < splitCutoff j,
        polarTerm (hsAd (splitProduct (evenFlips L) (oddFlips L) t)) (hsSplitTerm L t j) := by
  rw [split_generator_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin L => splitCutoff j ≤ r)]
  simp only [not_le]

private theorem truncation_add {L : ℕ} (N : ℕ) (A B : HSMatrix L) :
    bandTruncation (centeredBridgeBlocks L) N (A + B) =
      bandTruncation (centeredBridgeBlocks L) N A + bandTruncation (centeredBridgeBlocks L) N B := by
  rw [bandTruncation, Matrix.mul_add, Matrix.add_mul]
  rfl

/-- At fixed block radius, the far directions form a uniformly small
operator even though their total number grows with the ring. -/
theorem approximable_bandTruncation_generator (t : ℝ) (N : ℕ)
    (single : ∀ (d : ℤ) {x : ∀ L, HSFiber L}, Approximable evenLengths bridgeSections x →
      Approximable evenLengths bridgeSections (fun L =>
        T (polarTerm (hsAd (splitProduct (evenFlips L) (oddFlips L) t))
          (signedHsSplitTerm d t L)) (x L)))
    {x : ∀ L, HSFiber L} (hx : Approximable evenLengths bridgeSections x) :
    Approximable evenLengths bridgeSections (fun L =>
      T (bandTruncation (centeredBridgeBlocks L) N
        (generator (splitUnitary (hsLie (evenFlips L)) (hsLie (oddFlips L))) t)) (x L)) := by
  obtain ⟨C, pos, bd⟩ := hx.bounded innerLimits_bridgeSections.bounded
  apply Approximable.of_approx
  intro ε hε
  obtain ⟨r, tail⟩ := exists_split_generator_tail t N (div_pos hε pos)
  refine ⟨_, approximable_bandTruncation_near t N single r hx, ?_⟩
  filter_upwards [eventually_evenLengths, bd] with L even bound
  rw [generator_partition L t r, truncation_add, map_add, _root_.add_apply, add_sub_cancel_left]
  let R := bandTruncation (centeredBridgeBlocks L) N
    (∑ j : Fin L with r < splitCutoff j,
      polarTerm (hsAd (splitProduct (evenFlips L) (oddFlips L) t)) (hsSplitTerm L t j))
  have act := (T R).le_opNorm (x L)
  rw [Matrix.l2_opNorm_toEuclideanCLM] at act
  exact act.trans_lt ((mul_le_mul_of_nonneg_left bound (norm_nonneg R)).trans_lt
    ((lt_div_iff₀ pos).mp (tail even)))

end Lean4QIntegrability.Blockade
