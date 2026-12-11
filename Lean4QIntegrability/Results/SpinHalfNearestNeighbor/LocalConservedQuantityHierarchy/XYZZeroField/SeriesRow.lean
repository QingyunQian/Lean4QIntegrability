module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.Propagation

/-! Cutting an arbitrary row of formal checked gates at its auxiliary seam
makes it an ordered product on one extra site. Closing that auxiliary spin
is compatible with every operator supported strictly beyond the seam. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open Matrix PowerSeries
noncomputable section

local notation "scons" => Fin.cons (α := fun _ => Spin)
local notation "ssnoc" => Fin.snoc (α := fun _ => Spin)

def entry {n : ℕ} (F : OpSeries n) (s t : Fin n → Spin) : Series := mk (fun k => coeff k F s t)

@[simp] theorem coeff_entry {n : ℕ} (F : OpSeries n) (s t : Fin n → Spin) (k : ℕ) :
    coeff k (entry F s t) = coeff k F s t := coeff_mk _ _

def gateVertex (G : OpSeries 2) (s t : Spin) : Matrix Spin Spin Series :=
  fun i j => entry G ![i,s] ![t,j]

def seriesRow {n : ℕ} (G : Fin n → OpSeries 2) (s t : Fin n → Spin) : Matrix Spin Spin Series :=
  (List.ofFn fun i => gateVertex (G i) (s i) (t i)).prod

def cutProduct : (n : ℕ) → (Fin n → OpSeries 2) → OpSeries (n + 1)
  | 0, _ => 1
  | n+1, gates => first n (gates 0) * tail (cutProduct n (Fin.tail gates))

def close {n : ℕ} (F : OpSeries (n + 1)) : OpSeries n :=
  mk (fun k s t => ∑ a : Spin, coeff k F (scons a s) (ssnoc t a))

@[simp] theorem coeff_close {n : ℕ} (F : OpSeries (n + 1)) (k : ℕ) (s t : Fin n → Spin) :
    coeff k (close F) s t = ∑ a : Spin, coeff k F (scons a s) (ssnoc t a) := by
  exact congrFun (congrFun (coeff_mk k (fun k => (fun s t => ∑ a : Spin,
    coeff k F (scons a s) (ssnoc t a) : Op Spin (Fin n)))) s) t

private theorem check_check (M : Op Spin (Fin 2)) : XXZAxialField.checkedGate (XXZAxialField.checkedGate M) = M := by
  ext s t
  change M s ![t 0,t 1] = M s t
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem first_tail_entry {n : ℕ} (G : OpSeries 2) (M : OpSeries (n + 1))
    (a b c : Spin) (s : Fin n → Spin) (t : Fin (n + 1) → Spin) :
    entry (first n G * tail M) (scons a (scons b s)) (scons c t) =
      ∑ x : Spin, entry G ![a,b] ![c,x] * entry M (scons x s) t := by
  ext k
  simp only [coeff_entry, coeff_mul, Matrix.sum_apply, first, tail, coeff_place, map_sum]
  have localEntry (A : Op Spin (Fin 2)) (F : Op Spin (Fin (n + 1))) :=
    XXZAxialField.first_mul_tail_apply (XXZAxialField.checkedGate A) F a b c s t
  simp only [check_check] at localEntry
  simp_rw [localEntry]
  exact Finset.sum_comm

theorem seriesRow_cut {n : ℕ} (G : Fin n → OpSeries 2) (s t : Fin n → Spin) (a b : Spin) :
    seriesRow G s t a b = entry (cutProduct n G) (scons a s) (ssnoc t b) := by
  induction n generalizing a with
  | zero =>
    have eq : scons a s = ssnoc t b ↔ a = b := by
      constructor
      · intro same; exact congrFun same 0
      · rintro rfl; funext i; fin_cases i; rfl
    ext k
    by_cases h : k = 0 <;> simp [seriesRow, cutProduct, Matrix.one_apply, h, eq, apply_ite (coeff k)]
  | succ n ih =>
    have unfoldRow : seriesRow G s t = gateVertex (G 0) (s 0) (t 0) *
        seriesRow (Fin.tail G) (Fin.tail s) (Fin.tail t) := by
      rw [seriesRow, List.ofFn_succ, List.prod_cons]; rfl
    rw [unfoldRow, Matrix.mul_apply, cutProduct]
    have outs : scons a s = scons a (scons (s 0) (Fin.tail s)) := by rw [Fin.cons_self_tail]
    have ins : ssnoc t b = scons (t 0) (ssnoc (Fin.tail t) b) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    rw [outs, ins, first_tail_entry]
    exact Finset.sum_congr rfl fun x _ => congrArg (_ * ·) (ih _ _ _ x)

theorem close_cut {n : ℕ} (G : Fin n → OpSeries 2) (s t : Fin n → Spin) :
    entry (close (cutProduct n G)) s t = (seriesRow G s t).trace := by
  ext k
  simp [Matrix.trace, Matrix.diag, seriesRow_cut]

private theorem tail_mul_entry {n : ℕ} (Q : Op Spin (Fin n)) (F : Op Spin (Fin (n + 1)))
    (s t : Fin n → Spin) (a : Spin) :
    (Op.embed (Fin.succEmb n) Q * F) (scons a s) (ssnoc t a) =
      ∑ u, Q s u * F (scons a u) (ssnoc t a) := by
  rw [Matrix.mul_apply, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Spin)).sum_comp]
  simp [Fintype.sum_prod_type, Fin.consEquiv_apply, XXZAxialField.tail_embed_apply, ite_mul]

theorem close_tail_mul {n : ℕ} (Q : OpSeries n) (F : OpSeries (n + 1)) :
    close (tail Q * F) = Q * close F := by
  ext k s t
  simp only [coeff_close, coeff_mul, Matrix.sum_apply, tail, coeff_place]
  conv_rhs => simp only [Matrix.mul_apply, coeff_close, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ a : Spin, (Op.embed (Fin.succEmb n) (coeff p.1 Q) * coeff p.2 F)
      (scons a s) (ssnoc t a)) = _
  simp_rw [tail_mul_entry]
  exact Finset.sum_comm

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
