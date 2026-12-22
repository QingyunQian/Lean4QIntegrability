module

public import Lean4QIntegrability.Core.Blockade.SplitDensity
public import Lean4QIntegrability.Core.Blockade.Translation
public import Lean4QIntegrability.Core.Matrix.LayerExchange
public import Lean4QIntegrability.Core.Matrix.Symmetry
public import Lean4QIntegrability.Core.Quasilocal.CellAverage

/-! # Quasilocality from a two-site cell before split transport -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Matrix MatrixPath Blockade
open scoped Matrix.Norms.L2Operator

namespace Blockade

private theorem pullback_iff {ι : Type*} [DecidableEq ι] [Fintype ι]
    {V P Q : Matrix ι ι ℂ} (unit : V ∈ unitaryGroup ι ℂ) (h : P * V = V * Q)
    (X Y : Matrix ι ι ℂ) :
    Q * (star V * X * V) = (star V * Y * V) * Q ↔ P * X = Y * P := by
  have left : star V * V = 1 := mem_unitaryGroup_iff'.mp unit
  have right : V * star V = 1 := mem_unitaryGroup_iff.mp unit
  have adj : Q * star V = star V * P := by
    calc
      _ = star V * (V * Q) * star V := by rw [← Matrix.mul_assoc, left, Matrix.one_mul]
      _ = _ := by rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, right, Matrix.mul_one]
  rw [← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, adj, Matrix.mul_assoc (star V) P X,
    Matrix.mul_assoc (star V * Y), ← h, ← Matrix.mul_assoc (star V * Y),
    Matrix.mul_assoc (star V) Y P]
  constructor
  · intro eq
    have e := congrArg (fun Z => V * Z * star V) eq
    have clear (Z : Matrix ι ι ℂ) : V * (star V * Z * V) * star V = Z := by
      rw [Matrix.mul_assoc V _ (star V), Matrix.mul_assoc _ V _, right, Matrix.mul_one,
        ← Matrix.mul_assoc, right, Matrix.one_mul]
    simpa only [clear] using e
  · intro eq
    rw [eq]

variable {L : ℕ} [NeZero L] {t : ℝ}

/-- One-site translation after transport is conjugate to one-site
translation followed by the polar factor before transport. -/
theorem translation_splitPullback_iff (even : Even L) (ht : 0 ≤ t)
    (X : Phys .periodic L) :
    Commute (translation L) (splitPullback t ht X) ↔
      Commute (splitUnitary (evenFlips L) (oddFlips L) t * translation L) X := by
  let U := splitUnitary (evenFlips L) (oddFlips L) t
  let V := splitTransport (evenFlips L) (oddFlips L) t ht
  have inter : U * translation L * V = V * translation L := by
    have swap := intertwine_splitTransport (oddFlips_hermitian L) (evenFlips_hermitian L)
      (evenFlips_hermitian L) (oddFlips_hermitian L) (translation_evenFlips even).symm
      (translation_oddFlips even).symm t ht
    rw [splitTransport_swap (evenFlips_hermitian L) (oddFlips_hermitian L)] at swap
    have inv : U * star U = 1 := mem_unitaryGroup_iff.mp (splitUnitary_mem _ _ _)
    rw [Matrix.mul_assoc, ← swap, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inv, Matrix.one_mul]
  exact pullback_iff (splitTransport_mem _ _ _ ht) inter X X

/-- Two-site translation commutes with the transport itself. -/
theorem translation_sq_splitPullback_iff (even : Even L) (ht : 0 ≤ t)
    (X Y : Phys .periodic L) :
    translation L ^ 2 * splitPullback t ht X = splitPullback t ht Y * translation L ^ 2 ↔
      translation L ^ 2 * X = Y * translation L ^ 2 := by
  have a : evenFlips L * translation L ^ 2 = translation L ^ 2 * evenFlips L := by
    symm
    rw [pow_two, mul_assoc, translation_evenFlips even, ← mul_assoc, translation_oddFlips even,
      mul_assoc]
  have b : oddFlips L * translation L ^ 2 = translation L ^ 2 * oddFlips L := by
    symm
    rw [pow_two, mul_assoc, translation_oddFlips even, ← mul_assoc, translation_evenFlips even,
      mul_assoc]
  have inter := (intertwine_splitTransport (evenFlips_hermitian L) (oddFlips_hermitian L)
    (evenFlips_hermitian L) (oddFlips_hermitian L) a b t ht).symm
  exact pullback_iff (splitTransport_mem _ _ _ ht) inter X Y

/-- Read a fixed site on all lengths where that site exists. The
zero extension at the finitely many shorter lengths is immaterial. -/
def splitSite (F : ∀ L, Fin L → Phys .periodic L) (d L : ℕ) : Phys .periodic L :=
  if h : d < L then F L ⟨d, h⟩ else 0

end Blockade

namespace BlockadeFamily

/-- A density on the first two sites controls the transported sum. Only
sufficiently large allowed rings need satisfy covariance, the one-site
symmetry of the sum and the representation of the target observable.
Neither self-adjointness nor a zero trace is required. -/
theorem ql_splitTransport_of_cell_sum (H : BlockadeFamily .periodic)
    (even : ∀ L ∈ H.sizes, Even L) {t : ℝ} (ht : 0 ≤ t)
    (F : ∀ L, Fin L → Phys .periodic L)
    (h₀ : SplitLocalDensity (splitSite F 0)) (h₁ : SplitLocalDensity (splitSite F 1))
    (B : ℕ) (cov : ∀ (L : ℕ) [NeZero L], L ∈ H.sizes → B ≤ L → ∀ j,
      translation L ^ 2 * F L j = F L (j + 2) * translation L ^ 2)
    (fixed : ∀ (L : ℕ) [NeZero L], L ∈ H.sizes → B ≤ L →
      Commute (splitUnitary (evenFlips L) (oddFlips L) t * translation L) (∑ j, F L j))
    (A : H.toPhysical.OperatorFamily)
    (sum : ∀ L hL, B ≤ L → A L hL = splitPullback t ht (∑ j, F L j)) :
    H.toPhysical.QL A := by
  refine H.ql_of_splitDensity even ht A (h₀.half_add h₁) (max 2 B) ?_
  intro L hL large
  obtain ⟨two, size⟩ := max_le_iff.mp large
  change L ∈ H.sizes at hL
  let : NeZero L := ⟨by omega⟩
  let G : Fin L → H.toPhysical.Phys L hL := fun j => splitPullback t ht (F L j)
  have shift (j : Fin L) : H.toPhysical.translation L hL ^ 2 * G j =
      G (j + 2) * H.toPhysical.translation L hL ^ 2 := by
    rw [H.toPhysical_translation L hL]
    exact (translation_sq_splitPullback_iff (even L hL) ht _ _).mpr (cov L hL size j)
  have total : ∑ j, G j = splitPullback t ht (∑ j, F L j) := by
    change ∑ j, splitPullback t ht (F L j) = _
    simp only [splitPullback, Matrix.mul_sum, Matrix.sum_mul]
  have comm : Commute (H.toPhysical.translation L hL) (∑ j, G j) := by
    rw [total, H.toPhysical_translation L hL]
    exact (translation_splitPullback_iff (even L hL) ht _).mpr (fixed L hL size)
  have avg := PhysicalChainFamily.translationAverage_cell (H.toPhysical_shiftInvariant L hL)
    G shift comm
  rw [total, ← sum L hL size] at avg
  refine Eq.trans ?_ avg
  apply congrArg (H.toPhysical.translationAverage L hL)
  have zero : splitSite F 0 L = F L 0 := by
    rw [splitSite, dite_eq_left (by omega)]
    exact congrArg (F L) (Fin.ext (Fin.val_zero L).symm)
  have one : splitSite F 1 L = F L 1 := by
    rw [splitSite, dite_eq_left (by omega)]
    exact congrArg (F L) (Fin.ext ((Fin.val_one' L).trans (Nat.mod_eq_of_lt (by omega))).symm)
  change splitPullback t ht ((1 / 2 : ℝ) • (splitSite F 0 L + splitSite F 1 L)) =
    (1 / 2 : ℝ) • (splitPullback t ht (F L 0) + splitPullback t ht (F L 1))
  rw [zero, one]
  simp only [splitPullback, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add]

/-- A two-site cell on the even rings generates a quasilocal transported
sum on any family of allowed even sizes. -/
theorem ql_splitTransport_of_cell (H : BlockadeFamily .periodic)
    (even : ∀ L ∈ H.sizes, Even L) {t : ℝ} (ht : 0 ≤ t)
    (F : ∀ L, Fin L → Phys .periodic L)
    (h₀ : SplitLocalDensity (splitSite F 0)) (h₁ : SplitLocalDensity (splitSite F 1))
    (B : ℕ) (cov : ∀ (L : ℕ) [NeZero L], Even L → B ≤ L → ∀ j,
      translation L ^ 2 * F L j = F L (j + 2) * translation L ^ 2)
    (fixed : ∀ (L : ℕ) [NeZero L], Even L → B ≤ L →
      Commute (splitUnitary (evenFlips L) (oddFlips L) t * translation L) (∑ j, F L j)) :
    H.toPhysical.QL (fun L _ => splitPullback t ht (∑ j, F L j)) :=
  H.ql_splitTransport_of_cell_sum even ht F h₀ h₁ B
    (fun L _ hL => cov L (even L hL)) (fun L _ hL => fixed L (even L hL))
    _ (fun _ _ _ => rfl)

end BlockadeFamily

end
end Lean4QIntegrability
