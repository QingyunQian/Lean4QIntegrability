module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.DoubleZShape
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

noncomputable def lowerE {N} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (n : ℕ) :=
  placedContract Q s (fun _ : Fin (n+2) => LocalProbe.raising)

noncomputable def lowerEnd {N n} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (e : Fin (n + 2)) :=
  placedContract Q s (oneLetter e (.literal .Z))

theorem shorter_open_rows {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (v : PauliWord (n + 2)) (l : Transverse (v 0)) (r : Transverse (v (Fin.last (n + 1)))) :
    let c (u : PauliWord (n+2)) := (placed s u).coeff Q
    (∑ i : Fin (n+1), (p.J : ℂ)*termResponse c v (bondWord i.castSucc)) +
    (∑ i : Fin (n+2), ((p.g : ℂ)*termResponse c v (fieldWord i .X) + (p.h : ℂ)*termResponse c v (fieldWord i .Z))) = 0 := by
  apply open_row (by omega) p hQ.2 s v
  intro j u a b wide ends
  have P (site : Fin N) (word : PauliWord (n+3))
      (h : (word 0 = .Z ∧ Transverse (word (Fin.last (n+2)))) ∨ (Transverse (word 0) ∧ word (Fin.last (n+2)) = .Z)) :
      (placed site word).coeff Q = 0 := singleZ_zero hN p hp hQ site word h
  have h : (u a = .Z ∧ Transverse (u b)) ∨ (Transverse (u a) ∧ u b = .Z) := by
    rcases ends with ⟨x,y⟩ | ⟨x,y⟩
    · exact Or.inl ⟨x,y ▸ r⟩
    · exact Or.inr ⟨x ▸ l,y⟩
  have nonI (x : Pauli) (tr : Transverse x) : x ≠ .I := by rcases tr with h | h <;> simp [h]
  apply lift_endpoint_zero (by omega : 0<n+3) (by omega : (n+4)+(n+3)≤N) hQ.1
    (fun x y => (x=.Z ∧ Transverse y) ∨ (Transverse x ∧ y=.Z)) P j a b (by omega) u _ _ h
  · rcases h with ⟨z,_⟩ | ⟨t,_⟩
    · simp [z]
    · exact nonI _ t
  · rcases h with ⟨_,t⟩ | ⟨_,z⟩
    · exact nonI _ t
    · simp [z]

theorem lower_internal_Z {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (i : Fin (n + 2)) (a : i ≠ 0) (b : i ≠ Fin.last (n + 1)) :
    lowerEnd Q s i = 0 := by
  let A := oneLetter i (.literal .Z)
  have f : ∀ x, A 0 x ≠ 0 → Transverse x := by simpa [A,oneLetter,Ne.symm a] using raising_support
  have l : ∀ x, A (Fin.last (n+1)) x ≠ 0 → Transverse x := by simpa [A,oneLetter,Ne.symm b] using raising_support
  have he := project_lower hN p hp hQ s A f l
  let v := frame .Y (fun _ : Fin n => .X) .Y
  have all_trans (d : Fin (n+2)) : v d = .X ∨ v d = .Y := by
    refine Fin.cases ?_ (fun u => ?_) d
    · simp [v]
    · refine Fin.lastCases ?_ (fun t => ?_) u <;> simp [v,frame]
  have z : probeWeight A v = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
    rcases all_trans i with t | t <;> simp [A,oneLetter,t,LocalProbe.literal])
  change placedContract Q s A = probeWeight A v * _ at he
  rwa [z,zero_mul] at he

/-- Longitudinal precession of the shorter all-E string. Its external bonds
target eliminated single-Z strings; its internal ZZ bonds commute with EE. -/
theorem shorter_identity {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q) (s : Fin N) :
    (p.g : ℂ)*(lowerEnd Q s (0 : Fin (n+2)) + lowerEnd Q s (Fin.last (n+1))) =
      (p.h : ℂ)*(n+2 : ℕ)*lowerE Q s n := by
  let A (_ : Fin (n+2)) := ProbeLetter.E
  let c (w : PauliWord (n+2)) := (placed s w).coeff Q
  have row := lift_open_rows p s (fun i => (A i).eval) (fun w hw =>
    shorter_open_rows hN p hp hQ s w (raising_support _ (weight_factor hw 0))
      (raising_support _ (weight_factor hw (Fin.last (n+1)))))
  have bonds (i : Fin (n+1)) : probeResponse c (fun t => (A t).eval) (bondWord i.castSucc) = 0 := by
    have right : offset i.castSucc 1 = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
    have distinct : i.castSucc ≠ offset i.castSucc 1 := fun h => by
      rw [right] at h; have := congrArg Fin.val h; change i.val=i.val+1 at this; omega
    rw [letter_ZZ _ _ _ distinct]; simp [A,ProbeLetter.sign]
  have xf (i : Fin (n+2)) : probeResponse c (fun t => (A t).eval) (fieldWord i .X) = 2*lowerEnd Q s i := by
    rw [letter_X]
    have eq : Function.update (fun t => (A t).eval) i (A i).transverseLetter = oneLetter i (.literal .Z) := by
      funext t; by_cases h : t=i <;> simp [h,A,oneLetter,ProbeLetter.transverseLetter,ProbeLetter.eval]
    simp [eq,A,ProbeLetter.transverseFactor,lowerEnd,placedContract,c]
  have zf (i : Fin (n+2)) : probeResponse c (fun t => (A t).eval) (fieldWord i .Z) = -2 * lowerE Q s n := by
    rw [letter_Z]
    have eq : Function.update (fun t => (A t).eval) i (A i).twist.eval = (fun _ : Fin (n+2) => LocalProbe.raising) := by
      funext t; by_cases h : t=i <;> simp [h,A,ProbeLetter.twist,ProbeLetter.eval]
    simp [eq,A,ProbeLetter.sign,c,lowerE,placedContract]; ring
  change (∑ i : Fin (n+1), (p.J : ℂ)*probeResponse c _ (bondWord i.castSucc)) +
    (∑ i : Fin (n+2), ((p.g : ℂ)*probeResponse c _ (fieldWord i .X) + (p.h : ℂ)*probeResponse c _ (fieldWord i .Z))) = 0 at row
  have sum : (∑ i : Fin (n+2), lowerEnd Q s i) = lowerEnd Q s (0 : Fin (n+2)) + lowerEnd Q s (Fin.last (n+1)) := by
    have ne : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by simp
    rw [← Finset.sum_subset (Finset.subset_univ {0, Fin.last (n+1)})]
    · simp [ne]
    · intro i _ hi
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      exact lower_internal_Z hN p hp hQ s i hi.1 hi.2
  simp only [bonds,xf,zf,mul_zero,Finset.sum_const_zero,zero_add,Finset.sum_add_distrib,
    ← Finset.mul_sum,sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at row
  linear_combination row/2

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
