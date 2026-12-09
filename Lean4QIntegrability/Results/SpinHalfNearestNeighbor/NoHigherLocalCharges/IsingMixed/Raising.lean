module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.ProbeRules
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Project

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

def EndPair {n} (e f : Fin (n + 3)) : Prop :=
  (e=0 ∧ f=Fin.last (n+2)) ∨ (f=0 ∧ e=Fin.last (n+2))

def singleZ {m} (e i : Fin m) : ProbeLetter := if i=e then .Z else .E

def oneLetter {m} (e : Fin m) (a : LocalProbe) (i : Fin m) : LocalProbe :=
  if i=e then a else .raising

def twoZ {m} (e f i : Fin m) : LocalProbe :=
  if i=e ∨ i=f then .literal .Z else .raising

def exceptional {m} (e f i : Fin m) : Pauli :=
  if i=e then .Z else if i=f then .Y else .X

theorem pure_at {n} (a b : Pauli) (i : Fin (n + 3)) :
    pureWord n a b i = if i=0 then a else if i=Fin.last (n+2) then b else .X := by
  refine Fin.cases ?_ (fun d => ?_) i
  · simp [pureWord]
  · refine Fin.lastCases ?_ (fun t => ?_) d
    · change pureWord n a b (Fin.last (n+2)) = _
      simp [pureWord]
    · have h : t.castSucc.succ ≠ Fin.last (n+2) := fun he => by
        have := congrArg Fin.val he; change t.val+1=n+2 at this; have := t.isLt; omega
      simp [pureWord,frame,h]

theorem exceptional_left (n : ℕ) : exceptional (0 : Fin (n+3)) (Fin.last (n+2)) = pureWord n .Z .Y := by
  funext i; simp [exceptional,pure_at]

theorem exceptional_right (n : ℕ) : exceptional (Fin.last (n+2)) (0 : Fin (n+3)) = pureWord n .Y .Z := by
  funext i; simp only [exceptional,pure_at]
  by_cases h : i=0 <;> by_cases k : i=Fin.last (n+2) <;> simp_all

theorem EndPair.ne {n} {e f : Fin (n + 3)} (h : EndPair e f) : e ≠ f := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem raising_support (a : Pauli) (h : LocalProbe.raising a ≠ 0) : Transverse a := by
  cases a <;> simp_all [LocalProbe.raising,Transverse]

theorem project_endPair {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (e f : Fin (n + 3)) (ends : EndPair e f) (A : Fin (n + 3) → LocalProbe)
    (az : A e = .literal .Z) (ae : A f = .raising) :
    placedContract Q s A = probeWeight A (exceptional e f) * (placed s (exceptional e f)).coeff Q := by
  have one (a : Pauli) (hw : A e a ≠ 0) : a = .Z := by simpa [az,LocalProbe.literal] using hw
  have two (a : Pauli) (hw : A f a ≠ 0) : Transverse a := by exact raising_support _ (ae ▸ hw)
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [exceptional_left]; exact project_leftZ hN p hJ hg hQ s A one two
  · rw [exceptional_right]; exact project_rightZ hN p hJ hg hQ s A two one

theorem singleZ_contract {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (e f : Fin (n + 3)) (ends : EndPair e f) :
    placedContract Q s (fun i => (singleZ e i).eval) =
      Complex.I * (placed s (exceptional e f)).coeff Q := by
  rw [project_endPair hN p hJ hg hQ s e f ends _ (by simp [singleZ,ProbeLetter.eval])
    (by simp [singleZ,ends.ne.symm,ProbeLetter.eval])]
  congr 1
  unfold probeWeight
  rw [Finset.prod_eq_single_of_mem f (Finset.mem_univ _)]
  · simp [singleZ,exceptional,ends.ne.symm,ProbeLetter.eval,LocalProbe.raising]
  · intro j _ jf
    by_cases h : j=e <;> simp [singleZ,exceptional,h,jf,ProbeLetter.eval,LocalProbe.literal,LocalProbe.raising]

theorem singleZ_Z_row {N m} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (e i : Fin m) :
    probeResponse (fun w => (placed s w).coeff Q) (fun t => (singleZ e t).eval) (fieldWord i .Z) =
      if i=e then 0 else -2 * placedContract Q s (fun t => (singleZ e t).eval) := by
  rw [letter_Z]
  by_cases h : i=e
  · simp [h,singleZ,ProbeLetter.sign]
  · have eq : (singleZ e i).twist.eval = (singleZ e i).eval := by simp [singleZ,h,ProbeLetter.twist]
    rw [eq]
    have same : Function.update (fun t => (singleZ e t).eval) i (singleZ e i).eval = (fun t => (singleZ e t).eval) := Function.update_eq_self _ _
    rw [same]
    simp [h,singleZ,ProbeLetter.sign,placedContract]
    ring

theorem singleZ_X_row {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (e f i : Fin (n + 3)) (ends : EndPair e f) :
    probeResponse (fun w => (placed s w).coeff Q) (fun t => (singleZ e t).eval) (fieldWord i .X) =
      if i=f then 2 * placedContract Q s (twoZ e f) else 0 := by
  rw [letter_X]
  let U := Function.update (fun t => (singleZ e t).eval) i (singleZ e i).transverseLetter
  change (singleZ e i).transverseFactor * placedContract Q s U = _
  by_cases hf : i=f
  · subst i
    have eq : U = twoZ e f := by
      funext t
      by_cases a : t=f <;> by_cases b : t=e <;>
        simp_all [U,twoZ,singleZ,ProbeLetter.transverseLetter,ProbeLetter.eval,ends.ne]
    simp [eq,singleZ,ends.ne.symm,ProbeLetter.transverseFactor]
  · rw [ite_eq_right hf]
    by_cases he : i=e
    · subst i
      have ue : U e = .literal .Y := by simp [U,singleZ,ProbeLetter.transverseLetter]
      have uf : U f = .raising := by simp [U,singleZ,ends.ne.symm,ProbeLetter.eval]
      have te (a : Pauli) (ha : U e a ≠ 0) : Transverse a := Or.inr (by simpa [ue,LocalProbe.literal] using ha)
      have tf (a : Pauli) (ha : U f a ≠ 0) : Transverse a := raising_support _ (uf ▸ ha)
      have z : placedContract Q s U = 0 := by
        rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact project_transverse hN p hJ hQ s U te tf
        · exact project_transverse hN p hJ hQ s U tf te
      rw [z,mul_zero]
    · have ue : U e = .literal .Z := by simp [U,singleZ,Ne.symm he,ProbeLetter.eval]
      have uf : U f = .raising := by simp [U,singleZ,Ne.symm hf,ends.ne.symm,ProbeLetter.eval]
      have ui : U i = .literal .Z := by simp [U,singleZ,he,ProbeLetter.transverseLetter]
      have z : probeWeight U (exceptional e f) = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [ui,exceptional,he,hf,LocalProbe.literal])
      rw [project_endPair hN p hJ hg hQ s e f ends U ue uf,z,zero_mul,mul_zero]

theorem singleZ_ZZ_row {N n} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (e : Fin (n + 3)) (i : Fin (n + 2)) :
    probeResponse (fun w => (placed s w).coeff Q) (fun t => (singleZ e t).eval) (bondWord i.castSucc) =
      if i.castSucc=e ∨ i.succ=e then -2 * placedContract Q s (oneLetter e (.literal .I)) else 0 := by
  have next : offset i.castSucc 1 = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
  have different : i.castSucc ≠ i.succ := fun he => by have := congrArg Fin.val he; change i.val=i.val+1 at this; omega
  rw [letter_ZZ _ _ _ (by simpa [next] using different),next]
  by_cases hit : i.castSucc=e ∨ i.succ=e
  · have eq : twistBond (singleZ e) i.castSucc i.succ = oneLetter e (.literal .I) := by
      funext t
      rcases hit with rfl | rfl <;> by_cases l : t=i.castSucc <;> by_cases r : t=i.succ <;>
        simp_all [twistBond,oneLetter,singleZ,ProbeLetter.twist,ProbeLetter.eval]
    rw [eq,ite_eq_left hit]
    rcases hit with rfl | rfl <;> simp [singleZ,different,different.symm,ProbeLetter.sign,placedContract] <;> ring
  · obtain ⟨hl,hr⟩ := not_or.mp hit
    simp [singleZ,hl,hr,ProbeLetter.sign]

private theorem sum_const_except {n} (e : Fin (n + 3)) (z : ℂ) :
    (∑ i : Fin (n+3), if i=e then 0 else z) = (n+2 : ℕ) * z := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
  simp only [ite_true,add_zero]
  have eq : (∑ i ∈ Finset.univ.erase e, if i=e then (0:ℂ) else z) =
      ∑ _ ∈ Finset.univ.erase e, z :=
    Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
  rw [eq]
  simp [nsmul_eq_mul]

/-- Row for Z E ... E or E ... E Z, with E=X+iY. The transverse-field
term is identical in both positions of Z. Only one internal bond contributes. -/
theorem singleZ_row {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (e f : Fin (n + 3)) (ends : EndPair e f) :
    (p.J : ℂ) * (-2 * placedContract Q s (oneLetter e (.literal .I))) +
    (p.g : ℂ) * (2 * placedContract Q s (twoZ e f)) +
    (p.h : ℂ) * ((n+2 : ℕ) * (-2 * (Complex.I * (placed s (exceptional e f)).coeff Q))) = 0 := by
  let A (t : Fin (n+3)) := (singleZ e t).eval
  have noI (i : Fin (n+3)) : A i .I = 0 := by
    by_cases h : i=e <;> simp [A,singleZ,h,ProbeLetter.eval,LocalProbe.literal,LocalProbe.raising]
  have eq := maximal_probe_row hN p hQ s A (noI _) (noI _)
  let c (u : PauliWord (n+3)) := (placed s u).coeff Q
  change (∑ i : Fin (n+2), (p.J : ℂ)*probeResponse c A (bondWord i.castSucc)) +
    (∑ i : Fin (n+3), ((p.g : ℂ)*probeResponse c A (fieldWord i .X) + (p.h : ℂ)*probeResponse c A (fieldWord i .Z))) = 0 at eq
  have B : (∑ i : Fin (n+2), probeResponse c A (bondWord i.castSucc)) =
      -2 * placedContract Q s (oneLetter e (.literal .I)) := by
    simp only [A,c,singleZ_ZZ_row]
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp
    · simp
  have X : (∑ i : Fin (n+3), probeResponse c A (fieldWord i .X)) = 2*placedContract Q s (twoZ e f) := by
    simp only [A,c,singleZ_X_row hN p hJ hg hQ s e f _ ends]
    simp
  have Z : (∑ i : Fin (n+3), probeResponse c A (fieldWord i .Z)) =
      (n+2 : ℕ) * (-2 * (Complex.I * (placed s (exceptional e f)).coeff Q)) := by
    simp only [A,c,singleZ_Z_row,sum_const_except,singleZ_contract hN p hJ hg hQ s e f ends]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,B,X,Z] at eq
  rwa [add_assoc]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
