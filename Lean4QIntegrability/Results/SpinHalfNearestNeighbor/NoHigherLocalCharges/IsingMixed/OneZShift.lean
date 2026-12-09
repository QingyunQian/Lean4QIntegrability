module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.OneZ

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

/-- Chiba IV B.2. A top Z...Y string can only start with ZX. -/
theorem zy_requires_x {N k} (hk : 3 ≤ k) (hN : 2 * k + 3 ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .periodic k (axisHamiltonian .periodic p N) Q) (s : Fin N) (v : PauliWord k)
    (first : v ⟨0, by omega⟩ = .Z) (second : v ⟨1, by omega⟩ ≠ .X)
    (last : v ⟨k - 1, by omega⟩ = .Y) : (placed s v).coeff Q = 0 := by
  let l : Fin (k+1) := 0
  let a : Fin (k+1) := ⟨1,by omega⟩
  let t : Fin (k+1) := ⟨k-1,by omega⟩
  let r := Fin.last k
  let u := placed l v
  let w := u.combine (bondWord t)
  let c (x : PauliWord (k+1)) := (placed s x).coeff Q
  have fit : l.val+k ≤ k+1 := by change 0+k ≤ k+1; omega
  have la : offset l 1 = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have tr : offset t 1 = r := by
    apply Fin.ext
    change (k-1+1)%(k+1)=k
    rw [show k-1+1=k by omega,Nat.mod_eq_of_lt (by omega)]
  have lt' : l ≠ t := fun e => by have := congrArg Fin.val e; change 0=k-1 at this; omega
  have at' : a ≠ t := fun e => by have := congrArg Fin.val e; change 1=k-1 at this; omega
  have lr : l ≠ r := fun e => by have := congrArg Fin.val e; change 0=k at this; omega
  have ar : a ≠ r := fun e => by have := congrArg Fin.val e; change 1=k at this; omega
  have la' : l ≠ a := fun e => by have := congrArg Fin.val e; change 0=1 at this; omega
  have tr' : t ≠ r := fun e => by have := congrArg Fin.val e; change k-1=k at this; omega
  have value (i : Fin (k+1)) (h : i.val < k) : u i = v ⟨i.val,h⟩ := by
    change placed l v i = _
    rw [placed_on_interval l v fit]
    simp [l,h]
  have ul : u l = .Z := (value l (by change 0<k; omega)).trans first
  have ua : u a = v ⟨1,by omega⟩ := value a (by change 1<k; omega)
  have ut : u t = .Y := (value t (by change k-1<k; omega)).trans last
  have ur : u r = .I := by
    change placed l v r = _
    rw [placed_on_interval l v fit]; simp [r,l]
  have wl : w l = .Z := by simp [w,PauliWord.combine,ul,bondWord,tr,lt',lr,Pauli.combine]
  have wr : w r = .Z := by simp [w,PauliWord.combine,ur,bondWord,tr,tr'.symm,Pauli.combine]
  have wt : w t = .X := by simp [w,PauliWord.combine,ut,bondWord,tr,tr',Pauli.combine]
  have wa : w a = v ⟨1,by omega⟩ := by
    have ident (x : Pauli) : x.combine .I = x := by cases x <;> rfl
    simp [w,PauliWord.combine,ua,bondWord,tr,at',ar,ident]
  have eq := maximal_bond_relation (by omega : 2 ≤ k) hN p hJ hQ s w wl wr
  change termResponse c w (bondWord l) + termResponse c w (bondWord t) = 0 at eq
  have left : termResponse c w (bondWord l) = 0 := by
    have ne : l ≠ offset l 1 := by simpa [la] using la'
    have h := bond_phase w l ne
    rw [termResponse,h.1,h.2,la,wl,wa]
    cases h₁ : v ⟨1,by omega⟩ with
    | I => simp [Pauli.phase]
    | Z => simp [Pauli.phase]
    | X => exact (second h₁).elim
    | Y =>
      let z := w.combine (bondWord l)
      have za : z a = .X := by simp [z,PauliWord.combine,bondWord,la,la'.symm,wa,h₁,Pauli.combine]
      have zr : z r = .Z := by simp [z,PauliWord.combine,bondWord,la,lr.symm,ar.symm,wr,Pauli.combine]
      have hz := lift_endpoint_zero (by omega : 0<k) (by omega : (k+1)+k ≤ N) hQ.1
        (fun a b => (a = .Z ∧ b = .X) ∨ (a = .X ∧ b = .Z))
        (fun site word he => zx_endpoints (by omega) hN p hJ hg hQ site word he)
        s a r (by change 1+k=k+1; omega) z (by simp [za]) (by simp [zr]) (Or.inr ⟨za,zr⟩)
      change _ * c z = 0
      change c z = 0 at hz
      rw [hz,mul_zero]
  have inv : w.combine (bondWord t) = u := by
    funext i; change ((u i).combine _).combine _ = _
    cases u i <;> cases bondWord t i <;> rfl
  have target : c u = (placed s v).coeff Q := by simp [c,u,placed_nested s l v fit (by omega),l]
  rw [left,zero_add,termResponse,inv,target] at eq
  apply (mul_eq_zero.mp eq).resolve_left
  have phases := bond_phase w t (by simpa [tr] using tr')
  rw [phases.1, phases.2, tr, wt, wr]
  intro he
  have := congrArg Complex.im he
  norm_num [Pauli.phase] at this

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
