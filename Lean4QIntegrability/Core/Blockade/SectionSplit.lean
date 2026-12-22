module

public import Lean4QIntegrability.Core.Blockade.SectionLayers
public import Lean4QIntegrability.Core.Blockade.FlipExponential
public import Lean4QIntegrability.Core.Matrix.TransportedLog

/-! # Two successive half steps transport common local sections -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

open Matrix MatrixPath NormedSpace Filter
open scoped Matrix.Norms.L2Operator

/-- Matrices acting on the normalized Hilbert–Schmidt fiber. -/
abbrev HSMatrix (L : ℕ) :=
  Matrix (Basis .periodic L × Basis .periodic L) (Basis .periodic L × Basis .periodic L) ℂ

/-- Exact agreement of local vectors is preserved by these matrix actions. -/
abbrev PreservesBridge (A : ∀ L, HSMatrix L) : Prop :=
  PreservesSections evenLengths bridgeRelation
    (fun L v => Matrix.toEuclideanCLM (𝕜 := ℂ) (A L) v)

variable {A B : ∀ L, HSMatrix L}

theorem PreservesBridge.mul (ha : PreservesBridge A) (hb : PreservesBridge B) :
    PreservesBridge (fun L => A L * B L) := by
  unfold PreservesBridge
  simp only [map_mul]
  have h := PreservesSections.comp ha hb
  exact h

theorem PreservesBridge.congr (ha : PreservesBridge A)
    (eq : ∀ᶠ L in evenLengths, A L = B L) : PreservesBridge B := by
  intro r
  obtain ⟨s, hs⟩ := ha r
  refine ⟨s, ?_⟩
  filter_upwards [hs, eq] with L hL eL
  filter_upwards [hL, eq] with M hM eM v w rel
  rw [← eL, ← eM]
  exact hM v w rel

private theorem even_layer (t : ℝ) : PreservesBridge
    (fun L => hsAd (exp (t • evenFlips L))) := preservesSections_evenFlips t

private theorem odd_layer (t : ℝ) : PreservesBridge
    (fun L => hsAd (exp (t • oddFlips L))) := preservesSections_oddFlips t

private theorem even_layer_self (t : ℝ) (L : ℕ) :
    (hsAd (exp (t • evenFlips L)))ᴴ = hsAd (exp (t • evenFlips L)) := by
  have h : (exp (t • evenFlips L)).IsHermitian := by
    simpa only [flipExponential, Finset.sum_filter, evenFlips] using
      flipExponential_hermitian (Finset.univ.filter fun i : Fin L => Even i.val) t
  rw [← hsAd_conjTranspose, h.eq]

private theorem odd_layer_self (t : ℝ) (L : ℕ) :
    (hsAd (exp (t • oddFlips L)))ᴴ = hsAd (exp (t • oddFlips L)) := by
  have h : (exp (t • oddFlips L)).IsHermitian := by
    simpa only [flipExponential, Finset.sum_filter, oddFlips, ite_not] using
      flipExponential_hermitian (Finset.univ.filter fun i : Fin L => ¬Even i.val) t
  rw [← hsAd_conjTranspose, h.eq]

theorem preservesSections_splitProduct (t : ℝ) :
    PreservesBridge (fun L => hsAd (splitProduct (evenFlips L) (oddFlips L) t)) := by
  refine ((even_layer (t / 2)).mul (odd_layer (t / 2))).congr ?_
  exact Eventually.of_forall fun L => (hsAd_mul _ _).symm

theorem preservesSections_splitProduct_adjoint (t : ℝ) :
    PreservesBridge (fun L => (hsAd (splitProduct (evenFlips L) (oddFlips L) t))ᴴ) := by
  refine ((odd_layer (t / 2)).mul (even_layer (t / 2))).congr ?_
  filter_upwards with L
  rw [splitProduct, hsAd_mul, Matrix.conjTranspose_mul, even_layer_self, odd_layer_self]

private theorem inverse_layers (t : ℝ) (L : ℕ) :
    (hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹ =
      hsAd (exp ((-(t / 2)) • oddFlips L)) * hsAd (exp ((-(t / 2)) • evenFlips L)) := by
  rw [← hsAd_inv (splitProduct_isUnit _ _ _), splitProduct, Matrix.mul_inv_rev, hsAd_mul,
    neg_smul, neg_smul, Matrix.exp_neg, Matrix.exp_neg]

theorem preservesSections_splitProduct_inv (t : ℝ) :
    PreservesBridge (fun L => (hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹) := by
  refine ((odd_layer (-(t / 2))).mul (even_layer (-(t / 2)))).congr ?_
  exact Eventually.of_forall fun L => (inverse_layers t L).symm

theorem preservesSections_splitProduct_inv_adjoint (t : ℝ) :
    PreservesBridge (fun L => ((hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹)ᴴ) := by
  refine ((even_layer (-(t / 2))).mul (odd_layer (-(t / 2)))).congr ?_
  filter_upwards with L
  rw [inverse_layers, Matrix.conjTranspose_mul, even_layer_self, odd_layer_self]

end Lean4QIntegrability.Blockade
