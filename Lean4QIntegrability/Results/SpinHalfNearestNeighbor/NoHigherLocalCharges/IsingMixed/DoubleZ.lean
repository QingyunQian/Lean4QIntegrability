module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.SingleZ

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

theorem transverse_top_zero {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (v : PauliWord (n + 3)) (e f : Fin (n + 3)) (ends : EndPair e f)
    (he : v e ≠ .I) (hf : Transverse (v f)) : (placed s v).coeff Q = 0 := by
  by_cases z : v e = .Z
  · apply singleZ_zero hN p hp hQ s
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨z,hf⟩
    · exact Or.inr ⟨hf,z⟩
  · have tr : Transverse (v e) := by cases h : v e <;> simp_all [Transverse]
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact transverse_endpoints (by omega) hN p hp.1 hQ s v tr hf
    · exact transverse_endpoints (by omega) hN p hp.1 hQ s v hf tr

private theorem combine_I (a : Pauli) : a.combine .I = a := by cases a <;> rfl
private theorem preserveT {a b : Pauli} (h : Transverse a) (hb : b = .I ∨ b = .Z) :
    Transverse (a.combine b) := by rcases h with h | h <;> rcases hb with g | g <;> simp [h,g,Transverse,Pauli.combine]

/-- With one Z endpoint, only its internal bond and the transverse field at
the opposite endpoint can contribute to the maximal commutator equation. -/
theorem oneZ_boundary_row {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (v : PauliWord (n + 3)) (e f : Fin (n + 3)) (ends : EndPair e f)
    (he : v e = .Z) (hf : Transverse (v f))
    (b : Fin (n + 2)) (touch : ∀ i : Fin (n+2), i.castSucc=e ∨ i.succ=e → i=b) :
    let c (u : PauliWord (n+3)) := (placed s u).coeff Q
    (p.J : ℂ)*termResponse c v (bondWord b.castSucc) +
      (p.g : ℂ)*termResponse c v (fieldWord f .X) = 0 := by
  let c (u : PauliWord (n+3)) := (placed s u).coeff Q
  have nonI : v 0 ≠ .I ∧ v (Fin.last (n+2)) ≠ .I := by
    have nf : v f ≠ .I := by rcases hf with h | h <;> simp [h]
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all
  have eq := maximal_row hN p hQ s v nonI.1 nonI.2
  have kill (u : PauliWord (n+3)) (x : (v e).combine (u e) ≠ .I)
      (y : Transverse ((v f).combine (u f))) : termResponse c v u = 0 := by
    have z := transverse_top_zero hN p hp hQ s (v.combine u) e f ends x y
    simp [termResponse,c,z]
  have zfield (i : Fin (n+3)) : termResponse c v (fieldWord i .Z) = 0 := by
    by_cases h : i=e
    · subst i; simp [termResponse,(field_phase v e .Z).1,(field_phase v e .Z).2,he]
    · apply kill
      · simp [fieldWord,he,Ne.symm h,Pauli.combine]
      · apply preserveT hf; unfold fieldWord; split <;> simp
  have xfield (i : Fin (n+3)) (h : i ≠ f) : termResponse c v (fieldWord i .X) = 0 := by
    apply kill
    · by_cases g : i=e
      · subst i; simp [fieldWord,he,Pauli.combine]
      · simp [fieldWord,he,Ne.symm g,Pauli.combine]
    · simpa [fieldWord,Ne.symm h,combine_I] using hf
  have bond (i : Fin (n+2)) (ne : i ≠ b) : termResponse c v (bondWord i.castSucc) = 0 := by
    have a : e ≠ i.castSucc := fun h => ne (touch i (Or.inl h.symm))
    have d : e ≠ i.succ := fun h => ne (touch i (Or.inr h.symm))
    have nx : offset i.castSucc 1 = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
    apply kill
    · simp [bondWord,nx,a,d,he,Pauli.combine]
    · apply preserveT hf; unfold bondWord; split <;> simp
  change (∑ i : Fin (n+2), (p.J : ℂ)*termResponse c v (bondWord i.castSucc)) +
    (∑ i : Fin (n+3), ((p.g : ℂ)*termResponse c v (fieldWord i .X)+(p.h : ℂ)*termResponse c v (fieldWord i .Z))) = 0 at eq
  simp only [zfield,mul_zero,add_zero] at eq
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)
    (fun i _ h => by rw [bond i h,mul_zero]), Finset.sum_eq_single_of_mem f (Finset.mem_univ _)
    (fun i _ h => by rw [xfield i h,mul_zero])] at eq
  exact eq

def zPhase (a : Pauli) := a.phase .Z - Pauli.Z.phase a
def xPhase (a : Pauli) := a.phase .X - Pauli.X.phase a

theorem boundary_left {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (a b : Pauli) (mid : PauliWord n) (hb : Transverse b) :
    (p.J : ℂ) * (zPhase a * (placed (offset s 1) (frame (a.combine .Z) mid b)).coeff Q) +
      (p.g : ℂ) * (xPhase b * (placed s (frame .Z (Fin.cons a mid) (b.combine .X))).coeff Q) = 0 := by
  let v := frame .Z (Fin.cons a mid) b
  let r := Fin.last (n+2)
  have vs : v = Fin.cons .Z (Fin.cons a (Fin.snoc mid b)) := by
    simp only [v,frame,Fin.cons_snoc_eq_snoc_cons]
  have first : v 0 = .Z := frame_first ..
  have last : v r = b := frame_last ..
  have next : offset (0 : Fin (n+3)) 1 = (0 : Fin (n+2)).succ := Fin.ext (Nat.mod_eq_of_lt (by change 1<n+3; omega))
  have second : v (offset 0 1) = a := by rw [next,vs]; simp
  have eq := oneZ_boundary_row hN p hp hQ s v 0 r (Or.inl ⟨rfl,rfl⟩) first (last ▸ hb) 0 (by
    intro i hi; simpa using hi)
  have ne : (0 : Fin (n+3)) ≠ offset 0 1 := by rw [next]; exact Ne.symm (Fin.succ_ne_zero _)
  have factor := bond_phase v 0 ne
  have bond : v.combine (bondWord 0) = Fin.cons .I (frame (a.combine .Z) mid b) := by
    rw [vs,combine_bond_head]; rfl
  have field : v.combine (fieldWord r .X) = frame .Z (Fin.cons a mid) (b.combine .X) := by
    simp only [v,r,frame_as_snoc,combine_field_last]
  dsimp only at eq
  simp only [Fin.castSucc_zero] at eq
  rw [termResponse,termResponse,factor.1,factor.2,(field_phase v r .X).1,(field_phase v r .X).2,
    first,second,last,bond,field,placed_cons_I s _ (by omega) (by omega)] at eq
  simpa only [show Pauli.Z.phase .Z = 1 from rfl,one_mul,zPhase,xPhase] using eq

theorem boundary_right {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (a b : Pauli) (mid : PauliWord n) (hb : Transverse b) :
    (p.J : ℂ) * (zPhase a * (placed s (frame b mid (a.combine .Z))).coeff Q) +
      (p.g : ℂ) * (xPhase b * (placed s (frame (b.combine .X) (Fin.snoc mid a) .Z)).coeff Q) = 0 := by
  let v := frame b (Fin.snoc mid a) .Z
  let r := Fin.last (n+2)
  let d := Fin.last (n+1)
  have vs : v = Fin.snoc (Fin.snoc (Fin.cons b mid) a) .Z := by simp only [v,frame_as_snoc,Fin.cons_snoc_eq_snoc_cons]
  have first : v 0 = b := frame_first ..
  have last : v r = .Z := frame_last ..
  have next : offset d.castSucc 1 = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  have prev : v d.castSucc = a := by rw [vs]; simp [d]
  have eq := oneZ_boundary_row hN p hp hQ s v r 0 (Or.inr ⟨rfl,rfl⟩) last (first ▸ hb) d (by
    intro i hi; simpa [r,d] using hi)
  have ne : d.castSucc ≠ offset d.castSucc 1 := by rw [next]; exact Fin.castSucc_ne_last _
  have factor := bond_phase v d.castSucc ne
  have bond : v.combine (bondWord d.castSucc) = Fin.snoc (frame b mid (a.combine .Z)) .I := by
    rw [vs,show d=Fin.last (n+1) from rfl,combine_bond_last,frame_as_snoc]; rfl
  have field : v.combine (fieldWord 0 .X) = frame (b.combine .X) (Fin.snoc mid a) .Z :=
    combine_field_head _ _ _
  dsimp only at eq
  rw [termResponse,termResponse,factor.1,factor.2,next,(field_phase v 0 .X).1,(field_phase v 0 .X).2,
    first,last,prev,bond,field,placed_snoc_I s _ (by omega)] at eq
  simpa only [show Pauli.Z.phase .Z = 1 from rfl,mul_one,zPhase,xPhase] using eq

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
