module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Endpoints
public import Lean4QIntegrability.Knowledge.Pauli.RangeReduction

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

private theorem transverse_ne_I {a} (h : Transverse a) : a ≠ .I := by
  rcases h with h | h <;> simp [h]

private theorem transverse_combine {a b : Pauli} (ha : Transverse a) (hb : b = .I ∨ b = .Z) :
    Transverse (a.combine b) := by
  rcases ha with h | h <;> rcases hb with g | g <;> simp [h,g,Transverse,Pauli.combine]

/-- Proposition A applied inside any larger probe window. Outside factors are
allowed; a nonidentity factor outside the maximal interval kills the coordinate by locality. -/
theorem transverse_in_window {N m k} (hk : 2 ≤ k) (hN : 2 * k + 3 ≤ N) (hm : m + k ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic k (axisHamiltonian .periodic p N) Q)
    (j : Fin N) (l r : Fin m) (span : l.val + k = r.val + 1) (w : PauliWord m)
    (hl : Transverse (w l)) (hr : Transverse (w r)) : (placed j w).coeff Q = 0 := by
  apply lift_endpoint_zero (by omega : 0 < k) hm hQ.1 (fun a b => Transverse a ∧ Transverse b)
    (fun s v h => transverse_endpoints hk hN p hJ hQ s v h.1 h.2) j l r span w
    (transverse_ne_I hl) (transverse_ne_I hr) ⟨hl,hr⟩

/-- In a width-k probe with transverse ends all bond and longitudinal-field
terms vanish. Among transverse fields only the two endpoint terms can survive. -/
theorem transverse_probe_equation {N m k} (hk : 2 ≤ k) (hN : 2 * k + 3 ≤ N) (hm : m + k ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic k (axisHamiltonian .periodic p N) Q)
    (j : Fin N) (l r : Fin m) (span : l.val + k = r.val + 1) (w : PauliWord m)
    (hl : Transverse (w l)) (hr : Transverse (w r))
    (inside : ∀ i : Fin m, i.val=0 ∨ i.val+1=m → w i = .I) :
    let c (u : PauliWord m) := (placed j u).coeff Q
    (p.g : ℂ) * termResponse c w (fieldWord l .X) +
      (p.g : ℂ) * termResponse c w (fieldWord r .X) = 0 := by
  let c (u : PauliWord m) := (placed j u).coeff Q
  have vanish (v : PauliWord m) (vl : v l = .I ∨ v l = .Z) (vr : v r = .I ∨ v r = .Z) :
      termResponse c w v = 0 := by
    have z := transverse_in_window hk hN hm p hJ hQ j l r span (w.combine v)
      (transverse_combine hl vl) (transverse_combine hr vr)
    simp [termResponse, c, z]
  have bv (i a : Fin m) : bondWord i a = .I ∨ bondWord i a = .Z := by
    unfold bondWord; split <;> simp
  have fv (i a : Fin m) : fieldWord i .Z a = .I ∨ fieldWord i .Z a = .Z := by
    unfold fieldWord; split <;> simp
  have zero (i : Fin m) (hil : i ≠ l) (hir : i ≠ r) :
      (p.g : ℂ) * termResponse c w (fieldWord i .X) = 0 := by
    rw [vanish _ (Or.inl (by simp [fieldWord,Ne.symm hil])) (Or.inl (by simp [fieldWord,Ne.symm hir])), mul_zero]
  have eq := window_equation hQ.2 j (by omega : m<N) w inside
  change ∑ i, rowAt p c w i = 0 at eq
  simp only [rowAt, fun i => vanish _ (bv i l) (bv i r),
    fun i => vanish _ (fv i l) (fv i r), mul_zero, zero_add, add_zero] at eq
  have ne : l ≠ r := fun e => by rw [e] at span; omega
  rw [← Finset.sum_subset (Finset.subset_univ {l,r})] at eq
  · simpa [ne] using eq
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact zero i hi.1 hi.2

/-- Chiba IV B.1 in position space. Only the two endpoint transverse fields
enter the commutator coefficient of a maximal string with two transverse ends. -/
theorem maximal_field_relation {N k} (hk : 2 ≤ k) (hN : 2 * k + 3 ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .periodic k (axisHamiltonian .periodic p N) Q) (s : Fin N) (v : PauliWord k)
    (vl : Transverse (v ⟨0, by omega⟩)) (vr : Transverse (v ⟨k - 1, by omega⟩)) :
    let c (a : PauliWord k) := (placed s a).coeff Q
    termResponse c v (fieldWord ⟨0,by omega⟩ .X) + termResponse c v (fieldWord ⟨k-1,by omega⟩ .X) = 0 := by
  have : NeZero N := ⟨by omega⟩
  let m := k+2
  let l : Fin m := ⟨1,by dsimp [m]; omega⟩
  let r : Fin m := ⟨k,by dsimp [m]; omega⟩
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨k-1,by omega⟩
  let j := s - Fin.ofNat N 1
  let w := placed l v
  have fit : l.val + k ≤ m := by change 1+k ≤ k+2; omega
  have le : k ≤ m := by dsimp [m]; omega
  have la : offset l a.val = l := by simp [a]
  have rb : offset l b.val = r := by
    apply Fin.ext
    change (1+(k-1)) % (k+2) = k
    rw [show 1+(k-1)=k by omega, Nat.mod_eq_of_lt (by omega)]
  have ends (i : Fin m) (hi : i.val=0 ∨ i.val+1=m) : w i = .I := by
    change placed l v i = _
    rw [placed_on_interval l v fit]
    split <;> first | rfl | (rename_i h; change 1 ≤ i.val ∧ i.val < 1+k at h; dsimp [m] at hi; omega)
  have hl : w l = v a := by simpa [la,w] using placed_at l v le a
  have hr : w r = v b := by simpa [rb,w] using placed_at l v le b
  have he := transverse_probe_equation hk hN (m := m) (by dsimp [m]; omega) p hJ hQ j l r
    (by change 1+k=k+1; omega) w (hl ▸ vl) (hr ▸ vr) ends
  have field (i : Fin k) : termResponse (fun u : PauliWord m => (placed j u).coeff Q) w
      (fieldWord (offset l i.val) .X) =
      termResponse (fun u => (placed s u).coeff Q) v (fieldWord i .X) := by
    have eq : offset j l.val = s := by simp [offset_eq_add,j,l]
    rw [← placed_field le, show w = placed l v from rfl, termResponse_placed le]
    simp only [placed_nested j l _ fit (by dsimp [m]; omega : m ≤ N), eq]
  have fa := field a
  have fb := field b
  rw [la] at fa
  rw [rb] at fb
  dsimp only at he
  rw [fa, fb, ← mul_add] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hg)

/-- A top-range word with endpoint pair Z,X or X,Z has zero coefficient,
uniformly in its length and in every choice of its interior letters. -/
theorem zx_endpoints {N k} (hk : 2 ≤ k) (hN : 2 * k + 3 ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .periodic k (axisHamiltonian .periodic p N) Q) (s : Fin N) (v : PauliWord k)
    (ends : (v ⟨0, by omega⟩ = .Z ∧ v ⟨k - 1, by omega⟩ = .X) ∨
            (v ⟨0, by omega⟩ = .X ∧ v ⟨k - 1, by omega⟩ = .Z)) :
    (placed s v).coeff Q = 0 := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨k-1,by omega⟩
  have ne : a ≠ b := fun he => by have := congrArg Fin.val he; change 0=k-1 at this; omega
  let c (u : PauliWord k) := (placed s u).coeff Q
  have go (x y : Fin k) (xy : x ≠ y) (hx : v x = .Z) (hy : v y = .X)
      (rel : ∀ w : PauliWord k, Transverse (w x) → Transverse (w y) →
        termResponse c w (fieldWord x .X) + termResponse c w (fieldWord y .X) = 0) :
      c v = 0 := by
    let w := v.combine (fieldWord x .X)
    have wx : w x = .Y := by simp [w, PauliWord.combine, fieldWord, hx, Pauli.combine]
    have wy : w y = .X := by simp [w, PauliWord.combine, fieldWord, Ne.symm xy, hy, Pauli.combine]
    have inv : w.combine (fieldWord x .X) = v := by
      funext i; change ((v i).combine _).combine _ = _
      cases v i <;> cases fieldWord x .X i <;> rfl
    have h := rel w (Or.inr wx) (Or.inl wy)
    simp only [termResponse, (field_phase w x .X).1, (field_phase w x .X).2,
      (field_phase w y .X).1, (field_phase w y .X).2, wx, wy, inv, sub_self, zero_mul, add_zero] at h
    apply (mul_eq_zero.mp h).resolve_left
    intro he
    have := congrArg Complex.im he
    norm_num [Pauli.phase] at this
  rcases ends with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact go a b ne hl hr (fun w h₁ h₂ => maximal_field_relation hk hN p hJ hg hQ s w h₁ h₂)
  · apply go b a (Ne.symm ne) hr hl
    intro w h₁ h₂
    rw [add_comm]
    exact maximal_field_relation hk hN p hJ hg hQ s w h₂ h₁

/-- In a maximal probe of length k+1 whose endpoints are Z, only its
first and last internal bonds contribute. Statement on the original ring. -/
theorem maximal_bond_relation {N k} (hk : 2 ≤ k) (hN : 2 * k + 3 ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .periodic k (axisHamiltonian .periodic p N) Q) (s : Fin N) (v : PauliWord (k + 1))
    (vl : v 0 = .Z) (vr : v (Fin.last k) = .Z) :
    let c (a : PauliWord (k+1)) := (placed s a).coeff Q
    termResponse c v (bondWord 0) + termResponse c v (bondWord ⟨k-1,by omega⟩) = 0 := by
  have : NeZero N := ⟨by omega⟩
  let m := k+3
  let l : Fin m := ⟨1,by dsimp [m]; omega⟩
  let r : Fin m := ⟨k+1,by dsimp [m]; omega⟩
  let u : Fin m := ⟨0,by dsimp [m]; omega⟩
  let t : Fin m := ⟨k,by dsimp [m]; omega⟩
  let a : Fin (k+1) := 0
  let b : Fin (k+1) := ⟨k-1,by omega⟩
  let j := s - Fin.ofNat N 1
  let w := placed l v
  have fit : l.val + (k+1) ≤ m := by change 1+(k+1) ≤ k+3; omega
  have le : k+1 ≤ m := by dsimp [m]; omega
  have la : offset l a.val = l := by simp [a]
  have lt' : offset l b.val = t := by
    apply Fin.ext
    change (1+(k-1)) % (k+3) = k
    rw [show 1+(k-1)=k by omega, Nat.mod_eq_of_lt (by omega)]
  have lr : offset l (Fin.last k).val = r := by
    apply Fin.ext
    change (1+k)%(k+3)=k+1
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have ul : offset u 1 = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
  have tr : offset t 1 = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  have rn : (offset r 1).val = k+2 := Nat.mod_eq_of_lt (by change k+2<k+3; omega)
  have inside (i : Fin m) (hi : i.val=0 ∨ i.val+1=m) : w i = .I := by
    change placed l v i = _
    rw [placed_on_interval l v fit]
    split <;> first | rfl | (rename_i h; change 1 ≤ i.val ∧ i.val < 1+(k+1) at h; dsimp [m] at hi; omega)
  have hl : w l = .Z := (by simpa [la,w] using placed_at l v le a : w l = v a).trans vl
  have hr : w r = .Z := (by rw [← lr]; exact placed_at l v le (Fin.last k) : w r = v (Fin.last k)).trans vr
  have rows := window_equation hQ.2 j (by dsimp [m]; omega : m<N) w inside
  let c (x : PauliWord m) := (placed j x).coeff Q
  have eq := inside_bond_relation p hJ c (fun x hx => coeff_placed_zero hQ.1 j x (by dsimp [m]; omega) hx)
    w rows l r u t (by change 1+k ≤ k+1; omega) hl hr ul tr (inside u (Or.inl rfl))
    (inside _ (Or.inr (by rw [rn])))
    (fun e => by have := congrArg Fin.val e; change 1=k at this; omega)
    (fun e => by have := congrArg Fin.val e; change 0=1 at this; omega)
    (fun e => by have := congrArg Fin.val e; rw [rn] at this; change k+1=k+2 at this; omega)
  have bond (i : Fin (k+1)) (hi : i.val+1 < k+1) :
      termResponse c w (bondWord (offset l i.val)) =
      termResponse (fun x => (placed s x).coeff Q) v (bondWord i) := by
    have pos : offset j l.val = s := by simp [offset_eq_add,j,l]
    rw [← placed_bond le l i hi, show w = placed l v from rfl, termResponse_placed le]
    simp only [c, placed_nested j l _ fit (by dsimp [m]; omega : m ≤ N), pos]
  have e₁ := bond a (by change 0+1<k+1; omega)
  have e₂ := bond b (by change k-1+1<k+1; omega)
  rw [la] at e₁
  rw [lt'] at e₂
  rw [e₁,e₂] at eq
  exact eq

/-- For a probe with two Y ends, flipping either endpoint to Z yields
opposite coefficients. Interior factors and the starting site are arbitrary. -/
theorem yz_antisymmetry {N k} (hk : 2 ≤ k) (hN : 2 * k + 3 ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .periodic k (axisHamiltonian .periodic p N) Q) (s : Fin N) (v : PauliWord k)
    (hl : v ⟨0, by omega⟩ = .Y) (hr : v ⟨k - 1, by omega⟩ = .Y) :
    (placed s (v.combine (fieldWord ⟨0,by omega⟩ .X))).coeff Q =
    -(placed s (v.combine (fieldWord ⟨k-1,by omega⟩ .X))).coeff Q := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨k-1,by omega⟩
  let c (u : PauliWord k) := (placed s u).coeff Q
  have eq := maximal_field_relation hk hN p hJ hg hQ s v (Or.inr hl) (Or.inr hr)
  change termResponse c v (fieldWord a .X) + termResponse c v (fieldWord b .X) = 0 at eq
  change v a = .Y at hl
  change v b = .Y at hr
  rw [termResponse,termResponse,(field_phase v a .X).1,(field_phase v a .X).2,
    (field_phase v b .X).1,(field_phase v b .X).2,hl,hr,← mul_add] at eq
  have ne : Pauli.Y.phase .X - Pauli.X.phase .Y ≠ 0 := by
    intro he; have := congrArg Complex.im he; norm_num [Pauli.phase] at this
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp eq).resolve_left ne)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
