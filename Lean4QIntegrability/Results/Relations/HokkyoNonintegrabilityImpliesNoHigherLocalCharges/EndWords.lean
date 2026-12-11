module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.DensityBracket
public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.HighestCoefficients
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Rotation

/-! Appending a bond to a basis word acts on its adjoining site and preserves
the coefficients of the spectator word. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

open Subwindow (within embed_within)
open LocalCoordinates
attribute [local instance] LieRing.ofAssociativeRing
namespace EndWords

variable {α : Type*} {d n m : ℕ}

abbrev Site (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
def cons {γ : Type*} (a : γ) (q : Fin n → γ) : Fin (n + 1) → γ := Fin.cons a q
def snoc {γ : Type*} (q : Fin n → γ) (a : γ) : Fin (n + 1) → γ := Fin.snoc q a
def pair {γ : Type*} (a b : γ) : Fin 2 → γ := ![a,b]

private theorem embed_tensor (e : Fin m ↪ Fin n) (v : Fin m → Site d) (w : Fin n → Site d)
    (on : ∀ i, w (e i) = v i) (off : ∀ i ∉ Set.range e, w i = 1) :
    Op.embed e (Op.tensor v) = Op.tensor w := by
  classical
  ext s t
  simp only [Op.embed_apply, Op.tensor_apply, Function.comp_apply]
  split_ifs with agrees
  · apply Fintype.prod_of_injective e e.injective
    · intro i hi
      rw [off i hi, agrees i (fun j eq => hi ⟨j,eq⟩)]
      exact Matrix.one_apply_eq _
    · exact fun i => by rw [on]
  · push Not at agrees
    obtain ⟨i, outside, different⟩ := agrees
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [off i (fun ⟨j, eq⟩ => outside j eq)]
    simp [different]

private theorem left_bond (v : Fin 2 → Site d) :
    Op.embed (within 0 (by omega : 0 + 2 ≤ n + 2)) (Op.tensor v) =
      Op.tensor (cons (v 0) (cons (v 1) (fun _ : Fin n => 1))) := by
  apply embed_tensor
  · intro j
    fin_cases j <;> rfl
  · intro i
    refine Fin.cases (fun h => (h ⟨0,rfl⟩).elim) (fun j => ?_) i
    refine Fin.cases (fun h => (h ⟨1,rfl⟩).elim) (fun a _ => rfl) j

private theorem left_body (v : Fin (n + 1) → Site d) :
    Op.embed (within 1 (by omega : 1 + (n + 1) ≤ n + 2)) (Op.tensor v) = Op.tensor (cons 1 v) := by
  apply embed_tensor
  · intro j
    rw [show (within 1 (by omega : 1 + (n + 1) ≤ n + 2)) j = j.succ by apply Fin.ext; simp [within, Nat.add_comm]]
    simp [cons]
  · intro i absent
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact (absent ⟨j, by apply Fin.ext; simp [within, Nat.add_comm]⟩).elim

private theorem right_bond (v : Fin 2 → Site d) :
    Op.embed (within n (by omega : n + 2 ≤ n + 2)) (Op.tensor v) =
      Op.tensor (snoc (snoc (fun _ : Fin n => 1) (v 0)) (v 1)) := by
  apply embed_tensor
  · intro j
    fin_cases j
    · change snoc (snoc (fun _ : Fin n => 1) (v 0)) (v 1) (Fin.last n).castSucc = _
      simp [snoc]
    · change snoc (snoc (fun _ : Fin n => 1) (v 0)) (v 1) (Fin.last (n + 1)) = _
      simp [snoc]
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact fun h => (h ⟨1,rfl⟩).elim
    · refine Fin.lastCases ?_ (fun a _ => ?_) j
      · exact fun h => (h ⟨0,rfl⟩).elim
      · simp [snoc]

private theorem right_body (v : Fin (n + 1) → Site d) :
    Op.embed (within 0 (by omega : 0 + (n + 1) ≤ n + 2)) (Op.tensor v) = Op.tensor (snoc v 1) := by
  apply embed_tensor
  · intro j
    rw [show (within 0 (by omega : 0 + (n + 1) ≤ n + 2)) j = j.castSucc by apply Fin.ext; simp [within]]
    simp [snoc]
  · intro i
    refine Fin.lastCases (by simp [snoc]) (fun j h => (h ⟨j,by apply Fin.ext; simp [within]⟩).elim) i

private theorem left_bond_coeff (b : Module.Basis α ℂ (Site d)) (h : Fin 2 → Site d)
    (A : Fin (n + 1) → Site d) (w : Fin (n + 2) → α) :
    coeff b w (growLeft (Op.tensor h) (Op.tensor A)) =
      (b.repr (h 0) (w 0) * b.repr (h 1 * A 0 - A 0 * h 1) (w (0 : Fin (n + 1)).succ)) *
        ∏ j : Fin n, b.repr (A j.succ) (w j.succ.succ) := by
  rw [growLeft, left_bond, left_body]
  change coeff b w (_ * _ - _ * _) = _
  rw [map_sub, Op.tensor_mul, Op.tensor_mul, coeff_tensor, coeff_tensor]
  simp [cons, Fin.prod_univ_succ, Finsupp.sub_apply]
  ring

private theorem right_bond_coeff (b : Module.Basis α ℂ (Site d)) (h : Fin 2 → Site d)
    (A : Fin (n + 1) → Site d) (w : Fin (n + 2) → α) :
    coeff b w (growRight (Op.tensor h) (Op.tensor A)) =
      (b.repr (A (Fin.last n) * h 0 - h 0 * A (Fin.last n)) (w (Fin.last n).castSucc) *
        b.repr (h 1) (w (Fin.last (n + 1)))) *
        ∏ j : Fin n, b.repr (A j.castSucc) (w j.castSucc.castSucc) := by
  rw [growRight, right_bond, right_body]
  change coeff b w (_ * _ - _ * _) = _
  rw [map_sub, Op.tensor_mul, Op.tensor_mul, coeff_tensor, coeff_tensor]
  simp [snoc, Fin.prod_univ_castSucc, Finsupp.sub_apply]
  ring

noncomputable def leftPair (h : Op (Fin d) (Fin 2)) (M : Site d) : Op (Fin d) (Fin 2) :=
  growLeft h (Op.tensor fun _ : Fin 1 => M)

noncomputable def rightPair (h : Op (Fin d) (Fin 2)) (M : Site d) : Op (Fin d) (Fin 2) :=
  growRight h (Op.tensor fun _ : Fin 1 => M)

private theorem same_window (A : Op (Fin d) (Fin n)) :
    Op.embed (within 0 (by omega : 0 + n ≤ n)) A = A :=
  Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.embed_eq_self _
    (fun j => Fin.ext (by simp [within])) A

theorem leftPair_eq (h : Op (Fin d) (Fin 2)) (M : Site d) :
    leftPair h M = ⁅h,Op.site M 1⁆ := by
  rw [leftPair, growLeft, same_window, left_body]
  congr 2
  funext i
  fin_cases i <;> simp [cons, Function.update]

theorem rightPair_eq (h : Op (Fin d) (Fin 2)) (M : Site d) :
    rightPair h M = ⁅Op.site M (0 : Fin 2),h⁆ := by
  rw [rightPair, growRight, same_window, right_body]
  congr 2
  funext i
  fin_cases i
  · simp [snoc, Function.update]
  · change snoc (fun _ : Fin 1 => M) 1 (Fin.last 1) = _
    exact (Fin.snoc_last (α := fun _ : Fin 2 => Site d) 1 _).trans (by simp [Function.update])

private theorem site_one (i : Fin 2) : Op.site (1 : Site d) i = 1 := by
  ext s t
  simp [Op.site, Op.tensor_apply, Matrix.one_apply, Fintype.prod_boole, funext_iff]

@[simp] theorem leftPair_unit (h : Op (Fin d) (Fin 2)) : leftPair h 1 = 0 := by
  rw [leftPair_eq, site_one]
  change h * 1 - 1 * h = 0
  simp

@[simp] theorem rightPair_unit (h : Op (Fin d) (Fin 2)) : rightPair h 1 = 0 := by
  rw [rightPair_eq, site_one]
  change 1 * h - h * 1 = 0
  simp

theorem leftPair_coeff (b : Module.Basis α ℂ (Site d)) (h : Fin 2 → Site d) (M : Site d)
    (a z : α) : coeff b (pair a z) (leftPair (Op.tensor h) M) =
      b.repr (h 0) a * b.repr (h 1 * M - M * h 1) z := by
  simp [leftPair, left_bond_coeff, pair]

theorem rightPair_coeff (b : Module.Basis α ℂ (Site d)) (h : Fin 2 → Site d) (M : Site d)
    (z a : α) : coeff b (pair z a) (rightPair (Op.tensor h) M) =
      b.repr (M * h 0 - h 0 * M) z * b.repr (h 1) a := by
  simp [rightPair, right_bond_coeff, pair, Fin.last]

theorem left_word [DecidableEq α] (b : Module.Basis α ℂ (Site d))
    (h : Op (Fin d) (Fin 2)) (v : Fin (n + 1) → α) (w : Fin (n + 2) → α) :
    coeff b w (growLeft h (word b v)) =
      coeff b (pair (w 0) (w (0 : Fin (n + 1)).succ)) (leftPair h (b (v 0))) *
        (if Fin.tail v = Fin.tail (Fin.tail w) then 1 else 0) := by
  classical
  have : Finite α := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite α
  conv_lhs => rw [← reconstruct b h]
  conv_rhs => rw [← reconstruct b h]
  simp only [growLeft, leftPair, word, Op.embed_sum, Op.embed_smul, sum_lie, smul_lie, map_sum,
    map_smul, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_assoc]
  congr 1
  change coeff b w (growLeft (Op.tensor _) (Op.tensor _)) = coeff b _ (leftPair (Op.tensor _) _) * _
  rw [left_bond_coeff, leftPair_coeff]
  simp only [Module.Basis.repr_self_apply, Fintype.prod_boole, funext_iff, Fin.tail]
  split_ifs <;> rfl

theorem right_word [DecidableEq α] (b : Module.Basis α ℂ (Site d))
    (h : Op (Fin d) (Fin 2)) (v : Fin (n + 1) → α) (w : Fin (n + 2) → α) :
    coeff b w (growRight h (word b v)) =
      coeff b (pair (w (Fin.last n).castSucc) (w (Fin.last (n + 1)))) (rightPair h (b (v (Fin.last n)))) *
        (if Fin.init v = Fin.init (Fin.init w) then 1 else 0) := by
  classical
  have : Finite α := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite α
  conv_lhs => rw [← reconstruct b h]
  conv_rhs => rw [← reconstruct b h]
  simp only [growRight, rightPair, word, Op.embed_sum, Op.embed_smul, lie_sum, lie_smul, map_sum,
    map_smul, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_assoc]
  congr 1
  change coeff b w (growRight (Op.tensor _) (Op.tensor _)) = coeff b _ (rightPair (Op.tensor _) _) * _
  rw [right_bond_coeff, rightPair_coeff]
  simp only [Module.Basis.repr_self_apply, Fintype.prod_boole, funext_iff, Fin.init]
  split_ifs <;> rfl

end EndWords
end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
