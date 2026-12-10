module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.ReverseProjection
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Endpoints

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed (termResponse fieldWord field_phase)

/-- Reconstruct an arbitrary interior operator from its Pauli coefficients. -/
noncomputable def synthesize {m} (M : PauliWord m → ℂ) : Op (Fin 2) (Fin m) :=
  ∑ v : PauliWord m, M v • v.matrix

theorem coeff_synthesize {m} (M : PauliWord m → ℂ) (w : PauliWord m) :
    w.coeff (synthesize M) = M w := by simp [synthesize, PauliWord.coeff_sum]

private theorem reconstruct_all {m} (A : Op (Fin 2) (Fin m)) :
    synthesize (fun w : PauliWord m => w.coeff A) = A := by
  classical
  have full : A ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix m)) := by
    rw [PauliWord.span_all]; trivial
  induction full using Submodule.span_induction with
  | mem A h => obtain ⟨v,rfl⟩ := h; simp [synthesize,ite_smul]
  | zero => simp [synthesize]
  | add A B _ _ ha hb => simpa [synthesize,add_smul,Finset.sum_add_distrib] using congrArg₂ (·+·) ha hb
  | smul a A _ ha => simpa [synthesize,mul_smul,Finset.smul_sum] using congrArg (a • ·) ha

theorem eq_of_coeff_eq {m} {A B : Op (Fin 2) (Fin m)} (h : ∀ w : PauliWord m, w.coeff A = w.coeff B) : A = B := by
  rw [← reconstruct_all A, ← reconstruct_all B]
  exact congrArg synthesize (funext h)

/-- The nonempty open segment, keeping the same orientation as the periodic exchange. -/
noncomputable def nativeSegment {n} (p : Parameters) : Op (Fin 2) (Fin (n + 1)) :=
  (∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) • ∑ d : Fin n,
    (placed d.castSucc (![axis a, axis b] : PauliWord 2)).matrix) +
  ∑ a : Fin 3, (p.b a : ℂ) • ∑ d : Fin (n + 1), (placed d (![axis a] : PauliWord 1)).matrix

private noncomputable def test {m} (w : PauliWord m) (A : Op (Fin 2) (Fin m)) :
    Op (Fin 2) (Fin m) →ₗ[ℂ] ℂ where
  toFun H := w.coeff (H*A-A*H)
  map_add' H G := by simp [add_mul,mul_add,add_sub_add_comm,PauliWord.coeff_add]
  map_smul' z H := by simp [← smul_sub,PauliWord.coeff_smul]

theorem coeff_native_comm {n} (p : Parameters) (M : PauliWord (n + 1) → ℂ) (w : PauliWord (n + 1)) :
    w.coeff (nativeSegment p * synthesize M - synthesize M * nativeSegment p) = action p M w := by
  have word (v : PauliWord (n + 1)) : test w (synthesize M) v.matrix = termResponse M w v := by
    change w.coeff (_ - _) = _
    rw [PauliWord.response_eq]
    simp only [PauliWord.response, coeff_synthesize, termResponse]
  change test w (synthesize M) (nativeSegment p) = _
  simp only [nativeSegment, map_add, map_sum, map_smul, smul_eq_mul, action, word]

def firstZ (n : ℕ) : PauliWord (n + 1) := Fin.cons .Z (fun _ => .I)

private theorem anti_response {m} (w v : PauliWord m) (M : PauliWord m → ℂ) :
    w.coeff (v.matrix * synthesize M + synthesize M * v.matrix) =
      (w.phase v + v.phase w) * M (w.combine v) := by
  have e : w.coeff (v.matrix * synthesize M + synthesize M * v.matrix) =
      (w.phase v + v.phase w) * (w.combine v).coeff (synthesize M) := by
    unfold PauliWord.coeff
    rw [mul_add, Matrix.trace_add, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle' w.matrix (synthesize M) v.matrix, ← Matrix.mul_assoc]
    simp only [PauliWord.matrix_mul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
    rw [PauliWord.combine_comm v w]
    ring
  simpa only [coeff_synthesize] using e

theorem coeff_firstZ_anti {n} (w : PauliWord (n + 1)) (M : PauliWord (n + 1) → ℂ) :
    w.coeff ((firstZ n).matrix * synthesize M + synthesize M * (firstZ n).matrix) = axisSum M w := by
  have field : firstZ n = fieldWord 0 .Z := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp [firstZ,fieldWord]
  have comb : w.combine (firstZ n) = Fin.cons ((w 0).combine .Z) (Fin.tail w) := by
    funext i
    refine Fin.cases ?_ (fun t => ?_) i
    · simp [PauliWord.combine, firstZ]
    · cases h : w t.succ <;> simp [PauliWord.combine, firstZ, Fin.tail,h,Pauli.combine]
  rw [anti_response, comb, field, (field_phase w 0 .Z).1, (field_phase w 0 .Z).2]
  rfl

theorem native_reverse {N n} (size : 2 * (n + 3) + 3 ≤ N) (c d s t g : ℝ) (hd : d ≠ 0)
    (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic (canonical c d s t g) N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3)) (pos : Fin N) :
    let M := synthesize (fun u : PauliWord (n + 1) => entry Q pos .Z u .X)
    let H := nativeSegment (canonical c d s t g)
    H*M = M*H ∧ (firstZ n).matrix * M + M * (firstZ n).matrix = ((-2*s : ℝ) : ℂ) • M := by
  have both := reverse_equations size c d s t g hd Q hc hQ pos
  constructor
  · apply sub_eq_zero.mp
    apply eq_of_coeff_eq
    intro w
    simpa only [coeff_native_comm,PauliWord.coeff_zero] using (both w).1
  · apply eq_of_coeff_eq
    intro w
    simpa only [coeff_firstZ_anti, PauliWord.coeff_smul, coeff_synthesize, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat] using (both w).2

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
