module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
public import Lean4QIntegrability.Criteria.LocalConservedQuantityHierarchy.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Frame

/-! Oriented orthonormal spin frames preserve Hermitian local hierarchies.
The inverse similarity sends each Pauli generator to a real spin vector.
Consequently it intertwines adjoints on the entire Pauli-word span. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open NoHigherLocalCharges.SpinFrame
open NoHigherLocalCharges.IsingMixed

private theorem inverse_adjoint {O : Matrix (Fin 3) (Fin 3) ℝ}
    {S T : Matrix (Fin 2) (Fin 2) ℂ} (inv : T * S = 1)
    (back : ∀ a, T * (axis a).matrix * S = spin (O.col a)) {N : ℕ} (Q : Op (Fin 2) (Fin N)) :
    (conj T S Q).conjTranspose = conj T S Q.conjTranspose := by
  have axes (w : Pauli) : (T * w.matrix * S).IsHermitian := by
    cases w with
    | I => simp [Pauli.matrix, inv]
    | X => exact (back 0).symm ▸ IsingTransverse.spin_isHermitian (O.col 0)
    | Y => exact (back 1).symm ▸ IsingTransverse.spin_isHermitian (O.col 1)
    | Z => exact (back 2).symm ▸ IsingTransverse.spin_isHermitian (O.col 2)
  have hQ : Q ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix N)) := by
    rw [PauliWord.span_all]
    exact Submodule.mem_top
  induction hQ using Submodule.span_induction with
  | mem A h =>
    obtain ⟨w,rfl⟩ := h
    rw [show w.matrix.conjTranspose = w.matrix from PauliString.toOp_isHermitian w]
    change (conj T S (Op.tensor fun i => (w i).matrix)).conjTranspose = conj T S (Op.tensor fun i => (w i).matrix)
    rw [conj_tensor, Op.tensor_conjTranspose]
    exact congrArg Op.tensor (funext fun i => (axes (w i)).eq)
  | zero => simp
  | add _ _ _ _ ha hb => simp only [conj_add, Matrix.conjTranspose_add, ha, hb]
  | smul a _ _ ha => simp only [conj_smul, Matrix.conjTranspose_smul, ha]

/-- Pull a full hierarchy back through a common real oriented orthonormal
spin frame. The same on-site map works for every range and ring length. -/
theorem satisfies_in_oriented_frame (p : Parameters) (O : Matrix (Fin 3) (Fin 3) ℝ)
    (orth : O.transpose * O = 1) (orient : O.col 1 = crossProduct (O.col 2) (O.col 0))
    (inFrame : Satisfies (periodic.family (coordinates p O))) : Satisfies (periodic.family p) := by
  obtain ⟨S,T,inv,axes,bonds⟩ := axes_and_bond_in_frame O orth orient
  have reverse := mul_eq_one_comm.mp inv
  have back (a : Fin 3) : T * (axis a).matrix * S = spin (O.col a) := by
    rw [← axes]
    simp only [Matrix.mul_assoc, reverse, mul_one, ← Matrix.mul_assoc T S, one_mul]
  have spinBack (q : Fin 3 → ℝ) : T * spin q * S = spin (O.mulVec q) := by
    calc
      _ = ∑ a, (q a : ℂ) • spin (O.col a) := by
        conv_lhs => rw [spin]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, back]
      _ = _ := by
        ext i j
        simp [spin, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.col, Complex.ofReal_add,
          Complex.ofReal_mul, Matrix.smul_apply]
        ring
  have field : T * spin (coordinates p O).b * S = spin p.b := by
    rw [spinBack]
    simp only [coordinates, Matrix.mulVec_mulVec, mul_eq_one_comm.mp orth, Matrix.one_mulVec]
  have bond : conj T S (bondDensity (coordinates p O)) = bondDensity p := by
    rw [← bonds, conj_conj inv]
  have ham (N : ℕ) : conj T S (hamiltonian .periodic (coordinates p O) N) = hamiltonian .periodic p N := by
    unfold hamiltonian
    simp only [field_eq, conj_add, conj_sum, conj_site reverse, field]
    split <;> simp only [Chain.translationSum, conj_sum, conj_embed reverse, bond, conj_zero]
  have mem {N s : ℕ} (A : Op (Fin 2) (Fin N)) :
      conj T S A ∈ Chain.rangeLE (Fin 2) .periodic N s ↔ A ∈ Chain.rangeLE (Fin 2) .periodic N s := by
    refine ⟨fun h => ?_, conj_mem_rangeLE reverse⟩
    simpa only [conj_conj reverse] using conj_mem_rangeLE inv h
  have ranges (s : ℕ) : EventualRangeBound (periodic.family p) s ↔
      EventualRangeBound (periodic.family (coordinates p O)) s := by
    have eq (N : ℕ) : hamiltonian .periodic p N ∈ Chain.rangeLE (Fin 2) .periodic N s ↔
        hamiltonian .periodic (coordinates p O) N ∈ Chain.rangeLE (Fin 2) .periodic N s := by
      rw [← ham]; exact mem _
    constructor <;> rintro ⟨B,h⟩
    · exact ⟨B, fun N hN hB => (eq N).mp (h N hN hB)⟩
    · exact ⟨B, fun N hN hB => (eq N).mpr (h N hN hB)⟩
  obtain ⟨r, hr, size, threshold, first, grow, charges⟩ := inFrame
  refine ⟨r, ⟨(ranges r).mpr hr.1, fun s hs h => hr.2 s hs ((ranges s).mp h)⟩,
    size, threshold, first, grow, fun N hN => ?_⟩
  obtain ⟨Q,hQ,comm⟩ := charges N hN
  refine ⟨fun a => conj T S (Q a), fun a => ?_, fun a c => commute_conj reverse (comm a c)⟩
  obtain ⟨herm, charge, outside⟩ := hQ a
  refine ⟨?_, ?_, fun h => outside ((mem _).mp h)⟩
  · exact (inverse_adjoint reverse back (Q a)).trans (congrArg (conj T S) herm.eq)
  · change Chain.IsLocalCharge .periodic _ (hamiltonian .periodic p N) _
    rw [← ham]
    exact isLocalCharge_conj reverse charge

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
