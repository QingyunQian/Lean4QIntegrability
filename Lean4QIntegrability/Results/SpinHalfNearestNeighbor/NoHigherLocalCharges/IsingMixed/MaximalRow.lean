module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Endpoints
public import Lean4QIntegrability.Knowledge.Pauli.FramedWord
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

/-- On a probe spanning the entire allowed range, the two outside bonds
drop out by locality. All remaining fields and bonds act on the open word. -/
theorem open_row {N n} (hN : 2 * (n + 2) + 3 ≤ N) (p : AxisParameters) {Q : Op (Fin 2) (Fin N)}
    (comm : Commute (axisHamiltonian .periodic p N) Q) (s : Fin N) (v : PauliWord (n + 2))
    (outside : ∀ (j : Fin N) (u : PauliWord (n + 4)) (a b : Fin (n + 4)), a.val + (n + 2) = b.val →
      ((u a = .Z ∧ u b = v (Fin.last (n + 1))) ∨ (u a = v 0 ∧ u b = .Z)) →
      (placed j u).coeff Q = 0) :
    let c (u : PauliWord (n+2)) := (placed s u).coeff Q
    (∑ i : Fin (n+1), (p.J : ℂ) * termResponse c v (bondWord i.castSucc)) +
    (∑ i : Fin (n+2), ((p.g : ℂ) * termResponse c v (fieldWord i .X) +
      (p.h : ℂ) * termResponse c v (fieldWord i .Z))) = 0 := by
  have : NeZero N := ⟨by omega⟩
  let k := n+2
  let m := n+4
  let l : Fin m := ⟨1,by dsimp [m]; omega⟩
  let r : Fin m := ⟨k,by dsimp [m,k]; omega⟩
  let edge : Fin m := Fin.last (n+3)
  let j := s - Fin.ofNat N 1
  let w := placed l v
  let c (u : PauliWord (n+2)) := (placed s u).coeff Q
  let cc (u : PauliWord m) := (placed j u).coeff Q
  have fit : l.val+(n+2) ≤ m := by change 1+(n+2) ≤ n+4; omega
  have le : n+2 ≤ m := by dsimp [m]; omega
  have pos : offset j l.val = s := by simp [offset_eq_add,j,l]
  have atRight : offset l (Fin.last (n+1)).val = r := by
    apply Fin.ext
    change (1+(n+1))%(n+4)=n+2
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have re : offset r 1 = edge := Fin.ext (Nat.mod_eq_of_lt edge.isLt)
  have ol : offset (0 : Fin m) 1 = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
  have zero_w : w 0 = .I := by
    change placed l v 0 = _
    rw [placed_on_interval l v fit]; simp [l]
  have edge_w : w edge = .I := by
    change placed l v edge = _
    rw [placed_on_interval l v fit]
    have e : ¬(l.val ≤ edge.val ∧ edge.val < l.val+(n+2)) := by change ¬(1≤n+3 ∧ n+3<1+(n+2)); omega
    exact dite_eq_right e
  have wl : w l = v 0 := by simpa [w] using placed_at l v le 0
  have wr : w r = v (Fin.last (n+1)) := by rw [← atRight]; exact placed_at l v le _
  have row := window_equation comm j (by dsimp [m]; omega : m<N) w (by
    intro i hi
    rcases hi with h | h
    · exact (Fin.ext h : i=0) ▸ zero_w
    · have eq : i = edge := by apply Fin.ext; change i.val=n+3; dsimp [m] at h; omega
      exact eq ▸ edge_w)
  change ∑ i, rowAt p cc w i = 0 at row
  have liftTerm (u : PauliWord (n+2)) : termResponse cc w (placed l u) = termResponse c v u := by
    rw [show w = placed l v from rfl, termResponse_placed le]
    simp only [cc,c,placed_nested j l _ fit (by dsimp [m]; omega : m≤N),pos]
  have field (i : Fin (n+2)) (a : Pauli) :
      termResponse cc w (fieldWord (offset l i.val) a) = termResponse c v (fieldWord i a) := by
    rw [← placed_field le]; exact liftTerm _
  have bond (i : Fin (n+1)) : termResponse cc w (bondWord (offset l i.val)) =
      termResponse c v (bondWord i.castSucc) := by
    have rhs := liftTerm (bondWord i.castSucc)
    rwa [placed_bond le l i.castSucc (by change i.val+1<n+2; have := i.isLt; omega)] at rhs
  have ghost : offset edge 1 = 0 := by apply Fin.ext; simp [edge,offset,m]
  have final : rowAt p cc w edge = 0 := rowAt_zero p cc w edge edge_w (ghost ▸ zero_w)
  have zero_fields (a : Pauli) : termResponse cc w (fieldWord 0 a) = 0 := by
    rw [termResponse, (field_phase w 0 a).1, (field_phase w 0 a).2, zero_w]
    cases a <;> simp [Pauli.phase]
  have leftBond : termResponse cc w (bondWord 0) = 0 := by
    have rl : r ≠ l := fun e => by have := congrArg Fin.val e; change n+2=1 at this; omega
    have ro : r ≠ 0 := fun e => by have := congrArg Fin.val e; change n+2=0 at this; omega
    have lo : l ≠ 0 := fun e => by have := congrArg Fin.val e; change 1=0 at this; omega
    have z := outside j (w.combine (bondWord 0)) 0 r (by change 0+k=k; omega) (Or.inl ⟨
      by simp [PauliWord.combine,zero_w,bondWord,ol,lo.symm,Pauli.combine],
      by simp only [PauliWord.combine,bondWord,ol,ro,rl,decide_false,Bool.xor_self,wr]
         cases v (Fin.last (n+1)) <;> rfl⟩)
    change cc (w.combine (bondWord 0)) = 0 at z
    simp [termResponse,z]
  have rightBond : termResponse cc w (bondWord r) = 0 := by
    have lr : l ≠ r := fun e => by have := congrArg Fin.val e; change 1=n+2 at this; omega
    have er : edge ≠ r := fun e => by have := congrArg Fin.val e; change n+3=n+2 at this; omega
    have el : l ≠ edge := fun e => by have := congrArg Fin.val e; change 1=n+3 at this; omega
    have z := outside j (w.combine (bondWord r)) l edge (by change 1+(n+2)=n+3; omega) (Or.inr ⟨
      by simp only [PauliWord.combine,bondWord,re,lr,el,decide_false,Bool.xor_self,wl]
         cases v 0 <;> rfl,
      by simp [PauliWord.combine,edge_w,bondWord,re,er,Pauli.combine]⟩)
    change cc (w.combine (bondWord r)) = 0 at z
    simp [termResponse,z]
  have start : rowAt p cc w 0 = 0 := by simp [rowAt,leftBond,zero_fields]
  let f (i : Fin (n+2)) := (p.g : ℂ)*termResponse c v (fieldWord i .X) +
    (p.h : ℂ)*termResponse c v (fieldWord i .Z)
  let d (i : Fin (n+1)) := (p.J : ℂ)*termResponse c v (bondWord i.castSucc)
  have last : rowAt p cc w r = f (Fin.last (n+1)) := by
    have h := field (Fin.last (n+1))
    rw [atRight] at h
    simp only [rowAt,rightBond,mul_zero,zero_add,h,f]
  have mid (i : Fin (n+1)) : rowAt p cc w (offset l i.val) = d i + f i.castSucc := by
    have fg := field i.castSucc
    change ∀ a, termResponse cc w (fieldWord (offset l i.val) a) = _ at fg
    simp [rowAt,bond,fg,d,f,add_assoc]
  have place (i : Fin (n+2)) : offset l i.val = i.castSucc.succ := by
    apply Fin.ext
    change (1+i.val)%(n+4) = i.val+1
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]; omega
  rw [Fin.sum_univ_succ] at row
  change rowAt p cc w 0 + (∑ i : Fin (n+3), rowAt p cc w i.succ) = 0 at row
  rw [Fin.sum_univ_castSucc, start,zero_add] at row
  change (∑ i : Fin (n+2), rowAt p cc w i.castSucc.succ) + rowAt p cc w edge = 0 at row
  simp only [← place,final,add_zero] at row
  rw [Fin.sum_univ_castSucc,atRight,last] at row
  change (∑ i : Fin (n+1), rowAt p cc w (offset l i.val)) + f (Fin.last (n+1)) = 0 at row
  simp only [mid,Finset.sum_add_distrib,add_assoc,← Fin.sum_univ_castSucc] at row
  exact row

theorem maximal_row {N n} (hN : 2 * (n + 2) + 3 ≤ N) (p : AxisParameters) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .periodic (n + 2) (axisHamiltonian .periodic p N) Q) (s : Fin N) (v : PauliWord (n + 2))
    (hl : v 0 ≠ .I) (hr : v (Fin.last (n + 1)) ≠ .I) :
    let c (u : PauliWord (n+2)) := (placed s u).coeff Q
    (∑ i : Fin (n+1), (p.J : ℂ) * termResponse c v (bondWord i.castSucc)) +
    (∑ i : Fin (n+2), ((p.g : ℂ) * termResponse c v (fieldWord i .X) +
      (p.h : ℂ) * termResponse c v (fieldWord i .Z))) = 0 := by
  apply open_row hN p hQ.2 s v
  intro j u a b sep ends
  apply ends_force_zero (fun x => (placed j x).coeff Q)
    (fun x hx => coeff_placed_zero hQ.1 j x (by omega) hx) u a b sep.le
  · rcases ends with ⟨h,_⟩ | ⟨h,_⟩ <;> simp [h,hl]
  · rcases ends with ⟨_,h⟩ | ⟨_,h⟩ <;> simp [h,hr]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
