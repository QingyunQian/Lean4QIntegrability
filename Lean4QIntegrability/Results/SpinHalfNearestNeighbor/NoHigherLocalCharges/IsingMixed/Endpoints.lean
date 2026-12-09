module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.WindowEquation

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

private theorem phase_I_right (p : Pauli) : p.phase .I = 1 := by cases p <;> rfl
private theorem phase_I_left (p : Pauli) : Pauli.I.phase p = 1 := by cases p <;> rfl

theorem field_phase {m} (w : PauliWord m) (i : Fin m) (a : Pauli) :
    w.phase (fieldWord i a) = (w i).phase a ∧
    (fieldWord i a).phase w = a.phase (w i) := by
  constructor <;> unfold PauliWord.phase <;>
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [fieldWord]
  · intro t _ ht; simp [fieldWord, ht, phase_I_right]
  · simp [fieldWord]
  · intro t _ ht; simp [fieldWord, ht, phase_I_left]

theorem bond_phase {m} (w : PauliWord m) (i : Fin m) (hi : i ≠ offset i 1) :
    w.phase (bondWord i) = (w i).phase .Z * (w (offset i 1)).phase .Z ∧
    (bondWord i).phase w = Pauli.Z.phase (w i) * Pauli.Z.phase (w (offset i 1)) := by
  classical
  have two (f : Fin m → ℂ) (hf : ∀ t, t ≠ i → t ≠ offset i 1 → f t = 1) :
      ∏ t, f t = f i * f (offset i 1) := by
    rw [← Finset.prod_subset (Finset.subset_univ {i,offset i 1}) (f := f)]
    · simp [hi]
    · intro t _ ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      exact hf t ht.1 ht.2
  constructor <;> unfold PauliWord.phase <;> rw [two]
  · simp [bondWord, hi, Ne.symm hi]
  · intro t ht hs; simp [bondWord, ht, hs, phase_I_right]
  · simp [bondWord, hi, Ne.symm hi]
  · intro t ht hs; simp [bondWord, ht, hs, phase_I_left]

/-- At opposite ends of a probe spanning k+1 sites, a surviving term must
cancel an endpoint. This is purely a consequence of locality. -/
theorem ends_force_zero {m k} (c : PauliWord m → ℂ)
    (hlocal : ∀ u, ¬OpenWithin u k → c u = 0)
    (u : PauliWord m) (l r : Fin m) (sep : l.val + k ≤ r.val)
    (hl : u l ≠ .I) (hr : u r ≠ .I) : c u = 0 :=
  hlocal u (fun h => (Nat.not_lt.mpr sep) (h l r hl hr))

private theorem term_local_zero {m k} (c : PauliWord m → ℂ)
    (hc : ∀ u, ¬OpenWithin u k → c u = 0)
    (w v : PauliWord m) (l r : Fin m) (sep : l.val + k ≤ r.val)
    (hl : w l ≠ v l) (hr : w r ≠ v r) : termResponse c w v = 0 := by
  have hn (i : Fin m) (h : w i ≠ v i) : (w.combine v) i ≠ .I := by
    simpa [PauliWord.combine] using h
  simp [termResponse, ends_force_zero c hc _ l r sep (hn _ hl) (hn _ hr)]

private theorem field_top_zero {m k} (c : PauliWord m → ℂ)
    (hc : ∀ u, ¬OpenWithin u k → c u = 0)
    (w : PauliWord m) (l r : Fin m) (sep : l.val + k ≤ r.val)
    (hl : w l ≠ .I) (hr : w r ≠ .I) (i : Fin m) (a : Pauli) :
    termResponse c w (fieldWord i a) = 0 := by
  by_cases ha : w i = a
  · simp [termResponse, (field_phase w i a).1, (field_phase w i a).2, ha]
  · apply term_local_zero c hc _ _ l r sep
    · by_cases hi : l=i <;> simp_all [fieldWord]
    · by_cases hi : r=i <;> simp_all [fieldWord]

def Transverse (a : Pauli) : Prop := a = .X ∨ a = .Y

private theorem different_bond {m} (w : PauliWord m) (l i : Fin m) (hl : Transverse (w l)) :
    w l ≠ bondWord i l := by
  unfold bondWord
  rcases hl with h | h <;> rw [h] <;> split <;> decide

/-- Chiba IV A, in position space. A probe with a transverse left end and
a Z right end has exactly one potentially contributing term, the bond
immediately to the left of the right endpoint. -/
theorem exposed_right_bond {m k} (p : AxisParameters) (c : PauliWord m → ℂ)
    (hc : ∀ u, ¬OpenWithin u k → c u = 0) (w : PauliWord m)
    (rows : ∑ i, rowAt p c w i = 0) (l r prev : Fin m) (sep : l.val + k ≤ r.val)
    (hl : Transverse (w l)) (hr : w r = .Z) (hprev : offset prev 1 = r)
    (hnext : w (offset r 1) = .I) (distinct : r ≠ offset r 1) :
    (p.J : ℂ) * termResponse c w (bondWord prev) = 0 := by
  have hlI : w l ≠ .I := by rcases hl with h | h <;> simp [h]
  have hrI : w r ≠ .I := by simp [hr]
  have hf := field_top_zero c hc w l r sep hlI hrI
  simp only [rowAt, hf, mul_zero, add_zero] at rows
  rw [Finset.sum_eq_single_of_mem prev (Finset.mem_univ _)] at rows
  · exact rows
  · intro i _ hi
    have ne : offset i 1 ≠ r := fun h =>
      hi ((offset_start_injective 1 i prev).mp (h.trans hprev.symm))
    by_cases h : i=r
    · subst i
      simp [termResponse, (bond_phase w r distinct).1, (bond_phase w r distinct).2, hr, hnext,
        Pauli.phase]
    · have hright : w r ≠ bondWord i r := by simp [hr, bondWord, Ne.symm h, Ne.symm ne]
      simp [term_local_zero c hc _ _ l r sep (different_bond w l i hl) hright]


private theorem combine_twice (a b : Pauli) : (a.combine b).combine b = a := by
  cases a <;> cases b <;> rfl

/-- Position-space form of Chiba's Proposition A. For any range k ≥ 2,
a maximal-length coefficient with two transverse ends vanishes when J ≠ 0.
The interior may contain arbitrary Pauli factors, including identities. -/
theorem transverse_endpoints {N k} (hk : 2 ≤ k) (hN : 2 * k + 3 ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .periodic k (axisHamiltonian .periodic p N) Q) (s : Fin N) (v : PauliWord k)
    (hv₀ : Transverse (v ⟨0, by omega⟩)) (hv₁ : Transverse (v ⟨k - 1, by omega⟩)) :
    (placed s v).coeff Q = 0 := by
  have : NeZero N := ⟨by omega⟩
  let m := k+3
  let l : Fin m := ⟨1,by dsimp [m]; omega⟩
  let t : Fin m := ⟨k,by dsimp [m]; omega⟩
  let r : Fin m := ⟨k+1,by dsimp [m]; omega⟩
  let j := s - Fin.ofNat N 1
  let u := placed l v
  let w := u.combine (bondWord t)
  let c (a : PauliWord m) := (placed j a).coeff Q
  have hm : m < N := by dsimp [m]; omega
  have lv : l.val = 1 := rfl
  have tv : t.val = k := rfl
  have rv : r.val = k+1 := rfl
  have hin : l.val + k ≤ m := by change 1+k ≤ k+3; omega
  have next : offset t 1 = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  have rn : (offset r 1).val = k+2 := Nat.mod_eq_of_lt (by change k+2 < k+3; omega)
  have tl : t ≠ l := fun h => by have := congrArg Fin.val h; rw [tv,lv] at this; omega
  have rl : r ≠ l := fun h => by have := congrArg Fin.val h; rw [rv,lv] at this; omega
  have tr : t ≠ r := fun h => by have := congrArg Fin.val h; rw [tv,rv] at this; omega
  have outside (i : Fin m) (h : i.val = 0 ∨ k+1 ≤ i.val) : u i = .I := by
    rw [show u i = placed l v i from rfl, placed_on_interval l v hin]
    split <;> first | rfl | (rename_i hb; rw [lv] at hb; omega)
  have ul : u l = v ⟨0,by omega⟩  := by
    change placed l v l = _
    rw [placed_on_interval l v hin]
    simp [lv, show 1 < 1+k by omega]
  have ut : u t = v ⟨k-1,by omega⟩ := by
    rw [show u t = placed l v t from rfl, placed_on_interval l v hin]
    simp [lv,tv, show 1 ≤ k by omega, show k < 1+k by omega]
  have bt : bondWord t t = .Z := by simp [bondWord, next, tr]
  have br : bondWord t r = .Z := by simp [bondWord, next, Ne.symm tr]
  have bl : bondWord t l = .I := by simp [bondWord, next, Ne.symm tl, Ne.symm rl]
  have ur : u r = .I := outside r (Or.inr (by rfl))
  have wr : w r = .Z := by simp [w, PauliWord.combine, br, ur, Pauli.combine]
  have wl : Transverse (w l) := by
    rcases hv₀ with h | h <;> simp [w, PauliWord.combine, bl, ul, h, Pauli.combine, Transverse]
  have wi (i : Fin m) (h : i.val = 0 ∨ k+2 ≤ i.val) : w i = .I := by
    have ne : i ≠ t := fun e => by have := congrArg Fin.val e; rw [tv] at this; omega
    have nr : i ≠ r := fun e => by have := congrArg Fin.val e; rw [rv] at this; omega
    simp [w, PauliWord.combine, bondWord, next, ne, nr, outside i (by omega), Pauli.combine]
  have rows := window_equation hQ.2 j hm w (fun d hd => wi d (by dsimp [m] at hd; omega))
  have hc := exposed_right_bond p c (fun a ha => coeff_placed_zero hQ.1 j a (by dsimp [m]; omega) ha)
    w rows l r t (by rw [lv,rv]; omega) wl wr next (wi _ (Or.inr rn.ge))
    (fun h => by have := congrArg Fin.val h; rw [rn,rv] at this; omega)
  have hh : (p.J : ℂ) ≠ 0 := by exact_mod_cast hJ
  have hterm := (mul_eq_zero.mp hc).resolve_left hh
  have inv : w.combine (bondWord t) = u := by funext i; exact combine_twice _ _
  have pj : offset j l.val = s := by simp [offset_eq_add,j,lv]
  have get : c u = (placed s v).coeff Q := by simp [c, u, placed_nested j l v hin hm.le, pj]
  have ht : w t = (v ⟨k-1,by omega⟩).combine .Z := by simp [w,PauliWord.combine,ut,bt]
  rw [termResponse, inv, get] at hterm
  apply (mul_eq_zero.mp hterm).resolve_left
  rw [(bond_phase w t (by simpa [next] using tr)).1, (bond_phase w t (by simpa [next] using tr)).2, next, wr, ht]
  rcases hv₁ with e | e
  · simp [e, Pauli.combine, Pauli.phase, Complex.I_ne_zero]
  · simp only [Pauli.phase, Pauli.combine, e, mul_one]
    intro he
    have := congrArg Complex.im he
    norm_num at this

/-- Chiba IV B.2: for a (k+1)-site probe with Z at both ends, its
commutator row reduces to the two bonds immediately inside the endpoints. -/
theorem inside_bond_relation {m k} (p : AxisParameters) (hJ : p.J ≠ 0) (c : PauliWord m → ℂ)
    (hc : ∀ u, ¬OpenWithin u k → c u = 0) (w : PauliWord m)
    (rows : ∑ i, rowAt p c w i = 0) (l r beforeL beforeR : Fin m) (sep : l.val + k ≤ r.val)
    (hl : w l = .Z) (hr : w r = .Z) (left : offset beforeL 1 = l) (right : offset beforeR 1 = r)
    (outsideL : w beforeL = .I) (outsideR : w (offset r 1) = .I)
    (edges : l ≠ beforeR) (distinctL : beforeL ≠ l) (distinctR : r ≠ offset r 1) :
    termResponse c w (bondWord l) + termResponse c w (bondWord beforeR) = 0 := by
  have hf := field_top_zero c hc w l r sep (by simp [hl]) (by simp [hr])
  simp only [rowAt, hf, mul_zero, add_zero, ← Finset.mul_sum] at rows
  have eq := (mul_eq_zero.mp rows).resolve_left (by exact_mod_cast hJ)
  rw [← Finset.sum_subset (Finset.subset_univ {l,beforeR})] at eq
  · simpa [edges] using eq
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    by_cases h : i = beforeL
    · subst i
      have ne : beforeL ≠ offset beforeL 1 := by simpa [left] using distinctL
      simp [termResponse, (bond_phase w beforeL ne).1, (bond_phase w beforeL ne).2,
        left, outsideL, hl, Pauli.phase]
    by_cases h' : i=r
    · subst i
      simp [termResponse, (bond_phase w r distinctR).1, (bond_phase w r distinctR).2,
        outsideR, hr, Pauli.phase]
    have nl : offset i 1 ≠ l := fun e => h ((offset_start_injective 1 i beforeL).mp (e.trans left.symm))
    have nr : offset i 1 ≠ r := fun e => hi.2 ((offset_start_injective 1 i beforeR).mp (e.trans right.symm))
    apply term_local_zero c hc _ _ l r sep
    · simp [bondWord, hl, Ne.symm hi.1, Ne.symm nl]
    · simp [bondWord, hr, Ne.symm h', Ne.symm nr]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
