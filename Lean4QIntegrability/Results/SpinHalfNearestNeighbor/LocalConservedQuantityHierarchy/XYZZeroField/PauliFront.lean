module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.PhysicalCharges
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Conjugation
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.EndpointResponse
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.WindowCoefficient

/-! A Pauli word with Z at every interior site and alternating bond
axes X and Y detects the leading nested commutator at every range. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open Matrix PowerSeries
open Lean4QIntegrability.SpinHalfNearestNeighbor
noncomputable section

private theorem coeff_tail {n : ℕ} (a : Pauli) (v : PauliWord n) (M : Op Spin (Fin n)) :
    PauliWord.coeff (Fin.cons a v : PauliWord (n + 1)) (Op.embed (Fin.succEmb n) M) =
      if a = .I then v.coeff M else 0 := by
  have full : M ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix n)) := by
    rw [PauliWord.span_all]
    exact Submodule.mem_top
  induction full using Submodule.span_induction with
  | mem M mem =>
    obtain ⟨w,rfl⟩ := mem
    have emb : Op.embed (Fin.succEmb n) w.matrix = PauliWord.matrix (Fin.cons .I w : PauliWord (n + 1)) := by
      apply PauliWord.embed_matrix
      · intro i; simp
      · intro i; exact Fin.cases (fun _ => rfl) (fun j h => (h ⟨j,rfl⟩).elim) i
    rw [emb, PauliWord.coeff_matrix, PauliWord.coeff_matrix]
    have eq : (Fin.cons a v : PauliWord (n + 1)) = Fin.cons .I w ↔ a = .I ∧ v = w := by
      constructor
      · intro h
        exact ⟨congrFun h 0, funext fun j => congrFun h j.succ⟩
      · rintro ⟨rfl,rfl⟩; rfl
    by_cases h : a = .I <;> simp [eq, h]
  | zero => simp
  | add A B _ _ ih jh => rw [Op.embed_add, PauliWord.coeff_add, ih, jh]; split <;> simp_all
  | smul c A _ ih => rw [Op.embed_smul, PauliWord.coeff_smul, ih]; split <;> simp_all

private abbrev firstPair (a : Pauli) : Op Spin (Fin 2) := PauliWord.matrix (![a,a] : PauliWord 2)

private def spread {n : ℕ} (H : Op Spin (Fin 2)) (M : Op Spin (Fin (n + 1))) : Op Spin (Fin (n + 2)) :=
  Op.embed (XXZAxialField.cutBond (0 : Fin (n + 1))) H * Op.embed (Fin.succEmb _) M -
    Op.embed (Fin.succEmb _) M * Op.embed (XXZAxialField.cutBond (0 : Fin (n + 1))) H

private theorem spread_pair {n : ℕ} (a x y : Pauli) (v : PauliWord n) (M : Op Spin (Fin (n + 1))) :
    PauliWord.coeff (Fin.cons x (Fin.cons y v) : PauliWord (n + 2)) (spread (firstPair a) M) =
      (x.phase a * y.phase a - a.phase x * a.phase y) *
      (if x.combine a = .I then PauliWord.coeff (Fin.cons (y.combine a) v : PauliWord (n + 1)) M else 0) := by
  let c (w : PauliWord (n + 2)) := w.coeff (Op.embed (Fin.succEmb _) M)
  have bond : XXZAxialField.cutBond (0 : Fin (n + 1)) = Chain.shift (0 : Fin (n + 2)) (by omega : 2 ≤ n + 2) := by
    ext i
    fin_cases i <;> simp [XXZAxialField.cutBond, Chain.shift, Chain.offset, Nat.mod_eq_of_lt]
  rw [spread, bond, firstPair, XXZ.NoHigherLocalCharges.ZeroField.embed_shift_word, PauliWord.response_eq]
  change NoHigherLocalCharges.IsingMixed.termResponse c _ _ = _
  rw [RankOnePeriodic.response_left_raw]
  exact congrArg (_ * ·) (coeff_tail _ _ M)

private theorem checked_pauli (g z : ℂ) : coeff 1 (checked g z) =
    ((1 + g)/2) • firstPair .X + ((1 - g)/2) • firstPair .Y +
    (z / 2) • firstPair .Z + (z / 2) • 1 := by
  ext s t
  have pair (v : Fin 2 → Spin) : ∃ a b, v = ![a,b] := by
    refine ⟨v 0,v 1,funext fun i => ?_⟩
    fin_cases i <;> rfl
  obtain ⟨a,b,rfl⟩ := pair s
  obtain ⟨c,d,rfl⟩ := pair t
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [checked_coeff, weights, Weights.matrix, parallelSeries_one, coeff_one_mul,
      parallelSeries_zero, firstPair, PauliString.toOp, Pauli.matrix, Fin.prod_univ_two,
      Matrix.one_apply, funext_iff, Fin.forall_fin_succ] <;> ring

private def side : Bool → Pauli
  | false => .X
  | true => .Y

private theorem spread_checked {n : ℕ} (g z : ℂ) (b : Bool) (v : PauliWord n) (M : Op Spin (Fin (n + 1))) :
    PauliWord.coeff (Fin.cons (side b) (Fin.cons .Z v) : PauliWord (n + 2)) (spread (coeff 1 (checked g z)) M) =
      (if b then -(1 - g)*Complex.I else (1 + g)*Complex.I) *
        PauliWord.coeff (Fin.cons (side (!b)) v : PauliWord (n + 1)) M := by
  have add (A B : Op Spin (Fin 2)) : spread (A + B) M = spread A M + spread B M := by
    simp only [spread, Op.embed_add, add_mul, mul_add]
    abel
  have scale (c : ℂ) (A : Op Spin (Fin 2)) : spread (c • A) M = c • spread A M := by
    simp only [spread, Op.embed_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  have one : spread 1 M = 0 := by simp [spread]
  rw [checked_pauli]
  simp only [add, scale, one, smul_zero, add_zero, PauliWord.coeff_add, PauliWord.coeff_smul, spread_pair]
  cases b <;> norm_num [side, Pauli.phase, Pauli.combine] <;> ring

private def testWord : (n : ℕ) → Bool → PauliWord (n + 2)
  | 0, b => ![side b, side b]
  | n + 1, b => Fin.cons (side b) (Fin.cons .Z (Fin.tail (testWord n (!b))))

private theorem test_first (n : ℕ) (b : Bool) : testWord n b 0 = side b := by cases n <;> rfl

private theorem test_last (n : ℕ) (b : Bool) : testWord n b (Fin.last (n + 1)) ≠ .I := by
  induction n generalizing b with
  | zero => cases b <;> decide
  | succ n ih => exact ih (!b)

private def top (g z : ℂ) (k : ℕ) : Op Spin (Fin (k + 2)) :=
  constantCoeff (connected (gateTail (checked g z)) (gateInverse g z)
    (physicalDerivative (checked g z) * gateInverse g z) k)

private theorem inverse_regular (g z : ℂ) : constantCoeff (gateInverse g z) = 1 := by
  simp [gateInverse]

private theorem top_zero (g z : ℂ) : top g z 0 = coeff 1 (checked g z) := by
  change constantCoeff (physicalDerivative (checked g z) * gateInverse g z) = _
  rw [map_mul, inverse_regular, mul_one, ← coeff_zero_eq_constantCoeff_apply, coeff_physicalDerivative]
  exact one_smul _ _

private theorem top_step (g z : ℂ) (n : ℕ) : top g z (n + 1) = spread (coeff 1 (checked g z)) (top g z n) := by
  rw [top, connected_leading _ _ _ (inverse_regular g z)]
  have l : constantCoeff (gateTail (checked g z)) = coeff 1 (checked g z) := by
    rw [← coeff_zero_eq_constantCoeff_apply, gateTail, coeff_mk, zero_add]
  rw [l]
  rfl

private theorem top_front (g z : ℂ) (plus : 1 + g ≠ 0) (minus : 1 - g ≠ 0) (k : ℕ) (b : Bool) :
    (testWord k b).coeff (top g z k) ≠ 0 := by
  induction k generalizing b with
  | zero =>
    rw [top_zero, checked_pauli]
    have id : (1 : Op Spin (Fin 2)) = PauliWord.matrix (![.I,.I] : PauliWord 2) := by
      have letters (i : Fin 2) : (![Pauli.I,Pauli.I] : PauliWord 2) i = .I := by fin_cases i <;> rfl
      simpa only [PauliWord.matrix, PauliString.toOp, letters, show Pauli.I.matrix = 1 from rfl] using
        (NoHigherLocalCharges.IsingMixed.tensor_one (ι := Fin 2)).symm
    rw [id]
    cases b <;> simp [testWord, side, firstPair, PauliWord.coeff_add, PauliWord.coeff_smul,
      funext_iff, Fin.forall_fin_succ, plus, minus]
  | succ n ih =>
    rw [top_step]
    change PauliWord.coeff (Fin.cons (side b) (Fin.cons .Z (Fin.tail (testWord n (!b))))) _ ≠ 0
    rw [spread_checked, ← test_first n (!b), Fin.cons_self_tail]
    apply mul_ne_zero _ (ih _)
    cases b
    · exact mul_ne_zero plus Complex.I_ne_zero
    · exact mul_ne_zero (neg_ne_zero.mpr minus) Complex.I_ne_zero

private theorem density_front (g z : ℂ) (plus : 1 + g ≠ 0) (minus : 1 - g ≠ 0) (k : ℕ) (b : Bool) :
    (testWord k b).coeff (density g z k) ≠ 0 := by
  have inv : checked g z * gateInverse g z = 1 := mul_invOfUnit _ _ (checked_regular g z)
  cases k with
  | zero =>
    have eq : density g z 0 = top g z 0 := by
      unfold density top
      rw [coeff_zero_eq_constantCoeff_apply]
      rfl
    rw [eq]
    exact top_front g z plus minus _ b
  | succ n =>
    rw [density, markedCurrent_step _ _ _ (checked_regular g z) inv, map_add, coeff_place,
      coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      PauliWord.coeff_add]
    have vanish (M : Op Spin (Fin (n + 2))) :
        (testWord (n + 1) b).coeff (Op.embed (Fin.succEmb _) M) = 0 := by
      rw [testWord, coeff_tail]
      cases b <;> rfl
    rw [vanish, zero_add]
    exact top_front g z plus minus (n + 1) b

/-- All logarithmic derivatives have their full predicted range when the
ring is at least twice as long as the local density. -/
theorem charge_not_shorter (g z : ℂ) (plus : 1 + g ≠ 0) (minus : 1 - g ≠ 0)
    {N k : ℕ} (size : 2 * (k + 2) ≤ N) :
    charge g z (by omega : 0 < N) k ∉ Chain.rangeLE Spin .periodic N (k + 1) := by
  have pos : 0 < N := by omega
  let s : Fin N := ⟨0,pos⟩
  let w := testWord k false
  have firstSite : w 0 ≠ .I := by rw [show w 0 = side false from test_first k false]; decide
  have lastSite := test_last k false
  intro small
  have short : ¬ OpenWithin w (k + 1) := by
    intro bound
    have := bound 0 (Fin.last (k + 1)) firstSite lastSite
    simp at this
  have vanish := coeff_placed_zero small s w (by omega) short
  rw [charge_eq_sum g z (by omega), NoHigherLocalCharges.RankTwoDifferentKernels.coeff_translationSum_window
    size s w firstSite lastSite] at vanish
  exact density_front g z plus minus k false vanish

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
