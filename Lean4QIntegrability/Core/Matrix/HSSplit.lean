module

public import Lean4QIntegrability.Core.Matrix.HSTransport
public import Lean4QIntegrability.Core.Matrix.TransportedLog

/-! # Hilbert–Schmidt lifting of the transported split logarithm -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath

open Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}

/-- Conjugating an operator and taking its commutator is equivariant under
the induced unitary action on Hilbert–Schmidt space. -/
theorem hsLie_unitary (hu : U ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    hsLie (star U * A * U) = star (hsAd U) * hsLie A * hsAd U := by
  have adj : star (hsAd U) = hsAd (star U) := (hsAd_conjTranspose U).symm
  rw [adj, hsLie, hsLie, hsAd, hsAd,
    Matrix.inv_eq_right_inv (mem_unitaryGroup_iff.mp hu),
    Matrix.inv_eq_right_inv (mem_unitaryGroup_iff'.mp hu), mul_sub, sub_mul]
  simp only [← mul_kronecker_mul, Matrix.mul_one, ← transpose_mul,
    mem_unitaryGroup_iff'.mp hu, transpose_one, Matrix.mul_assoc]

variable (A B : Matrix ι ι ℂ)

theorem hsAd_splitProduct (t : ℝ) :
    hsAd (splitProduct A B t) = splitProduct (hsLie A) (hsLie B) t := by
  rw [splitProduct, hsAd_mul, ← exp_hsLie, ← exp_hsLie, hsLie_real_smul, hsLie_real_smul,
    splitProduct]

theorem hsAd_splitPositive (t : ℝ) :
    hsAd (splitPositive A B t) = splitPositive (hsLie A) (hsLie B) t := by
  rw [splitPositive, star_eq_conjTranspose, hsAd_mul_conjTranspose, hsAd_splitProduct,
    splitPositive, star_eq_conjTranspose]

theorem hsLie_log_splitPositive (t : ℝ) :
    hsLie (CFC.log (splitPositive A B t)) = CFC.log (splitPositive (hsLie A) (hsLie B) t) := by
  rw [← log_hsAd (splitPositive_posDef A B t), hsAd_splitPositive]

theorem hsAd_splitUnitary (t : ℝ) :
    hsAd (splitUnitary A B t) = splitUnitary (hsLie A) (hsLie B) t := by
  rw [splitUnitary, hsAd_polar (splitProduct_isUnit A B t), hsAd_splitProduct, splitUnitary]

theorem hsAd_splitTransport (t : ℝ) (ht : 0 ≤ t) :
    hsAd (splitTransport A B t ht) = splitTransport (hsLie A) (hsLie B) t ht := by
  have hd := contDiff_splitUnitary A B
  have hu := splitUnitary_mem A B
  have e := (transport_solves hd hu ht).hsAd_transport hd hu
  have eq : (fun x => hsAd (splitUnitary A B x)) = splitUnitary (hsLie A) (hsLie B) :=
    funext (hsAd_splitUnitary A B)
  rw [eq] at e
  exact (transport_eqOn _ _ ht e (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)).symm

/-- Transporting the commutators gives exactly the commutator with the
transported logarithm, including the endpoint at time zero. -/
theorem hsLie_transportedLog (t : ℝ) (ht : 0 ≤ t) :
    hsLie (transportedLog A B t ht) = transportedLog (hsLie A) (hsLie B) t ht := by
  simp only [transportedLog, hsLie_real_smul, hsLie_unitary (splitTransport_mem A B t ht),
    hsAd_splitTransport, hsLie_log_splitPositive]

theorem transportedLog_hsLie_mulVec (t : ℝ) (ht : 0 ≤ t) (X : Matrix ι ι ℂ) :
    transportedLog (hsLie A) (hsLie B) t ht *ᵥ X.vec = (⁅transportedLog A B t ht, X⁆).vec := by
  rw [← hsLie_transportedLog, hsLie_mulVec]

end Lean4QIntegrability.MatrixPath
