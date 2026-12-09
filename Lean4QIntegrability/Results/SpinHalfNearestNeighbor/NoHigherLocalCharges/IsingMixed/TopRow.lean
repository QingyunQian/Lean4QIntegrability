module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.ShorterRow
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

def doubleProbe (n : ℕ) (i : Fin (n + 3)) : ProbeLetter :=
  if i=0 ∨ i=Fin.last (n+2) then .Z else .E

noncomputable def exceptionalCoeff {N} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (n : ℕ) : ℂ :=
  (placed s (pureWord n .Z .Z)).coeff Q

private theorem double_eval (n : ℕ) : (fun t => (doubleProbe n t).eval) =
    twoZ 0 (Fin.last (n+2)) := by
  funext t; unfold doubleProbe twoZ; split <;> rfl

theorem double_contract {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q) (s : Fin N) :
    placedContract Q s (twoZ 0 (Fin.last (n+2))) = exceptionalCoeff Q s n := by
  rw [project_top hN p hp hQ s _ (by simp [twoZ,LocalProbe.literal]) (by simp [twoZ,LocalProbe.literal])]
  have wt : probeWeight (twoZ 0 (Fin.last (n+2))) (pureWord n .Z .Z) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    by_cases h : i=0 <;> by_cases g : i=Fin.last (n+2) <;>
      simp [twoZ,pure_at,h,g,LocalProbe.literal,LocalProbe.raising]
  simp [wt,exceptionalCoeff]

/-- First relation between the top exceptional coefficient and the
all-raising contraction at the next lower range. -/
theorem link_lower {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q) (s : Fin N) :
    (p.J : ℂ) * lowerE Q s n = (p.g : ℂ) * exceptionalCoeff Q s n := by
  let r := Fin.last (n+2)
  have row := singleZ_row hN p hp.1 hp.2.1 hQ s r 0 (Or.inr ⟨rfl,rfl⟩)
  have hole : oneLetter r (.literal .I) = Fin.snoc (fun _ : Fin (n+2) => LocalProbe.raising) (.literal .I) := by
    funext i; refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp [r,oneLetter]
  have z : (placed s (exceptional r 0)).coeff Q = 0 := by
    rw [exceptional_right]; apply singleZ_zero hN p hp hQ s
    exact Or.inr ⟨Or.inr (frame_first ..),frame_last ..⟩
  have swap : twoZ r 0 = twoZ 0 r := by funext i; simp [twoZ,or_comm]
  rw [hole,placedContract_snoc_I _ _ _ (by omega),z,swap,double_contract hN p hp hQ s] at row
  unfold lowerE
  linear_combination -row/2

private theorem with_hole_left {n} :
    (fun t : Fin (n+3) => if t=0 then LocalProbe.literal .I else oneLetter (Fin.last (n+2)) (.literal .Z) t) =
      Fin.cons (.literal .I) (oneLetter (Fin.last (n+1)) (.literal .Z)) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · by_cases h : j=Fin.last (n+1)
    · subst j; simp [oneLetter]
    · have h' : j.succ ≠ Fin.last (n+2) := fun he => h (Fin.succ_injective _ he)
      simp [oneLetter,h,h']

private theorem with_hole_right {n} :
    (fun t : Fin (n+3) => if t=Fin.last (n+2) then LocalProbe.literal .I else oneLetter 0 (.literal .Z) t) =
      Fin.snoc (oneLetter (0 : Fin (n+2)) (.literal .Z)) (.literal .I) := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [oneLetter]

theorem double_bond {N n} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (i : Fin (n + 2)) (fits : n + 3 ≤ N) :
    probeResponse (fun w => (placed s w).coeff Q) (fun t => (doubleProbe n t).eval) (bondWord i.castSucc) =
      if i=0 then -2 * lowerEnd Q (offset s 1) (Fin.last (n+1))
      else if i=Fin.last (n+1) then -2 * lowerEnd Q s (0 : Fin (n+2)) else 0 := by
  have next : offset i.castSucc 1 = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
  have ne : i.castSucc ≠ i.succ := fun he => by have := congrArg Fin.val he; change i.val=i.val+1 at this; omega
  rw [letter_ZZ _ _ _ (by simpa [next] using ne),next]
  let r := Fin.last (n+2)
  have sr (j : Fin (n+2)) : j.succ = r ↔ j=Fin.last (n+1) := by
    simp [r,Fin.ext_iff]
  by_cases left : i=0
  · subst i
    have d : (0 : Fin (n+2)).succ ≠ r := fun he => by
      have := congrArg Fin.val he; change 1=n+2 at this; omega
    have changeProbe : twistBond (doubleProbe n) (0 : Fin (n+2)).castSucc (0 : Fin (n+2)).succ =
        Fin.cons (.literal .I) (oneLetter (Fin.last (n+1)) (.literal .Z)) := by
      rw [← with_hole_left]
      funext t
      by_cases a : t=0 <;> by_cases b : t=r <;> by_cases c : t=(0 : Fin (n+2)).succ <;>
        simp_all [twistBond,doubleProbe,r,oneLetter,ProbeLetter.twist,ProbeLetter.eval]
    rw [changeProbe]
    change _ * placedContract Q s (Fin.cons (.literal .I) (oneLetter _ (.literal .Z))) = _
    rw [placedContract_cons_I _ _ _ (by omega) fits]
    simp [doubleProbe,ProbeLetter.sign,show (1 : Fin (n+3)) ≠ Fin.last (n+2) from d,lowerEnd]; ring
  by_cases right : i=Fin.last (n+1)
  · subst i
    have d : (Fin.last (n+1)).castSucc ≠ (0 : Fin (n+3)) := by simp
    have changeProbe : twistBond (doubleProbe n) (Fin.last (n+1)).castSucc (Fin.last (n+1)).succ =
        Fin.snoc (oneLetter (0 : Fin (n+2)) (.literal .Z)) (.literal .I) := by
      rw [← with_hole_right]
      funext t
      by_cases a : t=0 <;> by_cases b : t=r <;> by_cases c : t=(Fin.last (n+1)).castSucc <;>
        simp_all [twistBond,doubleProbe,r,oneLetter,ProbeLetter.twist,ProbeLetter.eval]
    rw [changeProbe]
    change _ * placedContract Q s (Fin.snoc (oneLetter _ (.literal .Z)) (.literal .I)) = _
    rw [placedContract_snoc_I _ _ _ fits]
    simp [doubleProbe,ProbeLetter.sign,lowerEnd]
    ring
  · have h : i.succ ≠ r := fun he => right ((sr i).mp he)
    simp [doubleProbe,ProbeLetter.sign,left,right,show i.succ ≠ Fin.last (n+2) from h]

theorem double_X {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (i : Fin (n + 3)) :
    probeResponse (fun w => (placed s w).coeff Q) (fun t => (doubleProbe n t).eval) (fieldWord i .X) = 0 := by
  rw [letter_X]
  let U := Function.update (fun t => (doubleProbe n t).eval) i (doubleProbe n i).transverseLetter
  have miss (t : Fin (n+3)) : U t .I = 0 := by
    by_cases hit : t=i <;> by_cases it : i=0 ∨ i=Fin.last (n+2) <;> by_cases edge : t=0 ∨ t=Fin.last (n+2) <;>
      simp_all [U,doubleProbe,ProbeLetter.transverseLetter,ProbeLetter.eval,LocalProbe.literal,LocalProbe.raising]
  have z : probeWeight U (pureWord n .Z .Z) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases a : i=0 <;> by_cases b : i=Fin.last (n+2) <;>
      simp [U,doubleProbe,pure_at,a,b,ProbeLetter.transverseLetter,LocalProbe.literal]
  change _ * placedContract Q s U = _
  rw [project_top hN p hp hQ s U (miss _) (miss _),z,zero_mul,mul_zero]

theorem double_Z {N n} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (i : Fin (n + 3)) :
    probeResponse (fun w => (placed s w).coeff Q) (fun t => (doubleProbe n t).eval) (fieldWord i .Z) =
      if i=0 ∨ i=Fin.last (n+2) then 0 else -2 * placedContract Q s (twoZ 0 (Fin.last (n+2))) := by
  rw [letter_Z]
  by_cases edge : i=0 ∨ i=Fin.last (n+2)
  · simp [doubleProbe,edge,ProbeLetter.sign]
  · have tw : (doubleProbe n i).twist.eval = (doubleProbe n i).eval := by simp [doubleProbe,edge,ProbeLetter.twist]
    rw [tw,Function.update_eq_self,double_eval]
    simp [edge,doubleProbe,ProbeLetter.sign,placedContract]
    ring

/-- The two boundary bonds of Z E...E Z produce the shorter end probes.
Each interior E contributes the same longitudinal-field term. -/
theorem top_identity {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q) (s : Fin N) :
    (p.J : ℂ)*(lowerEnd Q (offset s 1) (Fin.last (n+1)) + lowerEnd Q s (0 : Fin (n+2))) +
      (p.h : ℂ)*(n+1 : ℕ)*exceptionalCoeff Q s n = 0 := by
  let c (u : PauliWord (n+3)) := (placed s u).coeff Q
  let A (t : Fin (n+3)) := (doubleProbe n t).eval
  have noI (i : Fin (n+3)) : A i .I = 0 := by
    by_cases h : i=0 ∨ i=Fin.last (n+2) <;> simp [A,doubleProbe,h,ProbeLetter.eval,LocalProbe.literal,LocalProbe.raising]
  have row := maximal_probe_row hN p hQ s A (noI _) (noI _)
  have bond : (∑ i : Fin (n+2), probeResponse c A (bondWord i.castSucc)) =
      -2 * lowerEnd Q (offset s 1) (Fin.last (n+1)) + -2 * lowerEnd Q s (0 : Fin (n+2)) := by
    have ne : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by simp
    rw [← Finset.sum_subset (Finset.subset_univ {0,Fin.last (n+1)})]
    · simp [c,A,ne,double_bond Q s _ (by omega : n+3 ≤ N)]
    · intro i _ hi
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      simp [c,A,double_bond Q s _ (by omega : n+3 ≤ N),hi.1,hi.2]
  have fields : (∑ i : Fin (n+3), probeResponse c A (fieldWord i .Z)) =
      (n+1 : ℕ)*(-2*exceptionalCoeff Q s n) := by
    simp only [A,c,double_Z,double_contract hN p hp hQ s]
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
    have internal (i : Fin (n+1)) : i.castSucc.succ ≠ Fin.last (n+2) := fun he => by
      have := congrArg Fin.val he; change i.val+1=n+2 at this; have := i.isLt; omega
    simp [internal,nsmul_eq_mul]
  change (∑ i : Fin (n+2), (p.J : ℂ)*probeResponse c A (bondWord i.castSucc)) +
    (∑ i : Fin (n+3), ((p.g : ℂ)*probeResponse c A (fieldWord i .X) + (p.h : ℂ)*probeResponse c A (fieldWord i .Z))) = 0 at row
  have xf (i : Fin (n+3)) : probeResponse c A (fieldWord i .X) = 0 := double_X hN p hp hQ s i
  simp only [xf,mul_zero,zero_add,← Finset.mul_sum,bond,fields] at row
  linear_combination -row/2

/-- Chiba IV C. The three raising-probe identities give the nonzero factor
(2k-3)hg multiplying the only remaining top coefficient. -/
theorem doubleZ_exceptional_zero {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (t : Fin N) : exceptionalCoeff Q t n = 0 := by
  have : NeZero N := ⟨by omega⟩
  let R (s : Fin N) := lowerEnd Q s (Fin.last (n+1))
  let D := exceptionalCoeff Q t n
  have telescope (s : Fin N) : (p.g : ℂ)*p.J*R s - (p.g : ℂ)*p.J*R (offset s 1) =
      (2*(n:ℂ)+3)*(p.g : ℂ)*p.h*D := by
    have a := top_identity hN p hp hQ s
    have b := shorter_identity hN p hp hQ s
    have d := link_lower hN p hp hQ s
    have uniform : exceptionalCoeff Q s n = D := doubleZ_site_independent hN p hp hQ s t
    rw [uniform] at a d
    dsimp [R]
    push_cast at a b
    linear_combination -(p.g : ℂ)*a + (p.J : ℂ)*b + (p.h : ℂ)*((n:ℂ)+2)*d
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun s _ => telescope s)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_offset_one,sub_self] at total
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have nn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have count : (2*(n:ℂ)+3) ≠ 0 := by exact_mod_cast (show 2*n+3 ≠ 0 by omega)
  have g : (p.g : ℂ) ≠ 0 := by exact_mod_cast hp.2.1
  have h : (p.h : ℂ) ≠ 0 := by exact_mod_cast hp.2.2
  rw [← mul_assoc] at total
  exact (mul_eq_zero.mp total.symm).resolve_left (mul_ne_zero nn (mul_ne_zero (mul_ne_zero count g) h))

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
