module

public import Lean4QIntegrability.Core.Blockade.BridgeTraceLimit

/-! # Positivity and faithfulness of the limiting sector trace -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix

variable {m : ℕ}

/-- The limiting trace as a complex linear functional on the fixed space. -/
def bridgeTraceFunctional (m : ℕ) : BridgeOperator m →ₗ[ℂ] ℂ where
  toFun := bridgeTraceLimit
  map_add' D E := by
    simp only [bridgeTraceLimit, Pi.add_apply, Matrix.trace_add, mul_add, Finset.sum_add_distrib]
  map_smul' c D := by
    simp only [bridgeTraceLimit, Pi.smul_apply, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm c]

@[simp] theorem bridgeTraceFunctional_apply (D : BridgeOperator m) :
    bridgeTraceFunctional m D = bridgeTraceLimit D := rfl

theorem bridgeTraceLimit_mul_comm (D E : BridgeOperator m) :
    bridgeTraceLimit (D * E) = bridgeTraceLimit (E * D) := by
  unfold bridgeTraceLimit
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
  rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Matrix.trace_mul_comm]

theorem bridgeTraceLimit_star (D : BridgeOperator m) :
    bridgeTraceLimit (star D) = star (bridgeTraceLimit D) := by
  simp [bridgeTraceLimit, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]

/-- The norm formula counts each legal matrix entry once in its own sector. -/
theorem bridgeTraceLimit_square (D : BridgeOperator m) :
    (bridgeTraceLimit (star D * D)).re =
      ∑ a, ∑ z, bridgeLimitWeight m a z * ∑ u, ∑ v, Complex.normSq (D a z u v) := by
  simp only [bridgeTraceLimit, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
  change ((bridgeLimitWeight m a z : ℂ) * ((D a z)ᴴ * D a z).trace).re = _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum]
  rw [Finset.sum_comm]

theorem bridgeTraceLimit_nonneg (D : BridgeOperator m) :
    0 ≤ (bridgeTraceLimit (star D * D)).re := by
  rw [bridgeTraceLimit_square]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun z _ =>
    mul_nonneg (bridgeLimitWeight_pos m a z).le (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

/-- Strict positivity on every nonzero fixed operator. A sector with
no legal interior word contributes the unique zero matrix. -/
theorem bridgeTraceLimit_pos {D : BridgeOperator m} (nz : D ≠ 0) :
    0 < (bridgeTraceLimit (star D * D)).re := by
  have existsEntry : ∃ a z u v, D a z u v ≠ 0 := by
    by_contra! zero
    apply nz
    funext a z
    ext u v
    exact zero a z u v
  obtain ⟨a, z, u, v, val⟩ := existsEntry
  have nonneg (b c : Fin 2) :
      0 ≤ bridgeLimitWeight m b c * ∑ x, ∑ y, Complex.normSq (D b c x y) :=
    mul_nonneg (bridgeLimitWeight_pos m b c).le (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  rw [bridgeTraceLimit_square]
  refine Finset.sum_pos' (fun b _ => Finset.sum_nonneg fun c _ => nonneg b c)
    ⟨a, Finset.mem_univ _, Finset.sum_pos' (fun c _ => nonneg a c)
      ⟨z, Finset.mem_univ _, mul_pos (bridgeLimitWeight_pos _ _ _) ?_⟩⟩
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    ⟨u, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨v, Finset.mem_univ _, Complex.normSq_pos.mpr val⟩⟩

end
end Lean4QIntegrability.Blockade
