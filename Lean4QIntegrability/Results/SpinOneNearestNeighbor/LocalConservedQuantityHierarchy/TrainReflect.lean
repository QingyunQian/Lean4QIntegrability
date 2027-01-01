module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainJoint
import Mathlib.Tactic.Ring

/-!
# Time reversal on formal operator series

Conjugate-transpose the coefficients and change the sign of the
parameter. The two operations commute and reverse products. Scalar
series pass through any local embedding.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open PowerSeries

variable {m n : ℕ}

def reflect (A : Series m) : Series m := PowerSeries.mk fun k =>
  ((-1 : ℂ) ^ k) • (coeff k A).conjTranspose

theorem reflect_coeff (A : Series m) (k : ℕ) :
    coeff k (reflect A) = ((-1 : ℂ) ^ k) • (coeff k A).conjTranspose := coeff_mk _ _

theorem reflect_mul (A B : Series m) : reflect (A * B) = reflect B * reflect A := by
  apply PowerSeries.ext
  intro k
  rw [reflect_coeff, coeff_mul, Matrix.conjTranspose_sum, Finset.smul_sum, reverse_coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have eq : p.2 + p.1 = k := (Nat.add_comm _ _).trans (Finset.mem_antidiagonal.mp hp)
  rw [reflect_coeff, reflect_coeff, Matrix.conjTranspose_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← pow_add, eq]

theorem reflect_emb (e : Fin m ↪ Fin n) (A : Series m) :
    reflect (PowerSeries.map (emb e) A) = PowerSeries.map (emb e) (reflect A) := by
  apply PowerSeries.ext
  intro k
  rw [coeff_map, reflect_coeff, reflect_coeff, coeff_map]
  change _ • (Op.embed e _).conjTranspose = Op.embed e (_ • _)
  rw [Op.embed_conjTranspose, Op.embed_smul]

def ScalarSeries (A : Series m) : Prop :=
  ∀ k, ∃ z : ℂ, coeff k A = z • (1 : Endo m)

theorem ScalarSeries.commutes {A : Series m} (h : ScalarSeries A) (B : Series m) :
    Commute A B := by
  unfold Commute SemiconjBy
  apply PowerSeries.ext
  intro k
  rw [coeff_mul, reverse_coeff_mul k B]
  apply Finset.sum_congr rfl
  intro p _
  obtain ⟨z,e⟩ := h p.1
  rw [e, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

theorem ScalarSeries.embed {A : Series m} (h : ScalarSeries A) (e : Fin m ↪ Fin n) :
    ScalarSeries (PowerSeries.map (emb e) A) := by
  intro k
  obtain ⟨z,hz⟩ := h k
  refine ⟨z, ?_⟩
  rw [coeff_map, hz]
  change Op.embed e _ = _
  rw [Op.embed_smul, Op.embed_one]

theorem ScalarSeries.mul {A B : Series m} (h : ScalarSeries A) (g : ScalarSeries B) :
    ScalarSeries (A * B) := by
  choose a ha using h
  choose b hb using g
  intro k
  refine ⟨∑ p ∈ Finset.antidiagonal k, a p.1 * b p.2, ?_⟩
  rw [coeff_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro p _
  rw [ha, hb, Matrix.smul_mul, one_mul, smul_smul]

theorem ScalarSeries.inverse {A : Series m} (h : ScalarSeries A) :
    ScalarSeries (invOfUnit A 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let b (j : ℕ) : ℂ := if hj : j < k then (ih j hj).choose else 0
    have e (j : ℕ) (hj : j < k) : coeff j (invOfUnit A 1) = b j • (1 : Endo m) := by
      rw [show b j = _ from dite_eq_left hj]
      exact (ih j hj).choose_spec
    choose a ha using h
    rw [coeff_invOfUnit]
    split
    · exact ⟨1, by simp⟩
    · refine ⟨-(∑ p ∈ Finset.antidiagonal k, if p.2 < k then a p.1 * b p.2 else 0), ?_⟩
      rw [inv_one, Units.val_one, neg_mul, one_mul, neg_smul, Finset.sum_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      split
      · rename_i hp
        rw [ha, e _ hp, Matrix.smul_mul, one_mul, smul_smul]
      · rw [zero_smul]

theorem ScalarSeries.cancel {A X : Series m} (h : ScalarSeries A) (reg : coeff 0 A = 1)
    (g : ScalarSeries (X * A)) : ScalarSeries X := by
  have t : constantCoeff A = (↑(1 : (Endo m)ˣ) : Endo m) :=
    (coeff_zero_eq_constantCoeff_apply A).symm.trans reg
  have p := g.mul h.inverse
  rwa [mul_assoc, mul_invOfUnit A 1 t, mul_one] at p

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
