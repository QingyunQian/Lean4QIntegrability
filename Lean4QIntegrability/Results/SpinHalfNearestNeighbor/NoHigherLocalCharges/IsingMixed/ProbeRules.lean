module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.MultilinearRow

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

/-- The non-Hermitian letter E = X+iY diagonalizes the longitudinal-field commutator. -/
inductive ProbeLetter | I | Z | E deriving DecidableEq

namespace ProbeLetter

def eval : ProbeLetter → LocalProbe
  | .I => .literal .I
  | .Z => .literal .Z
  | .E => .raising

def twist : ProbeLetter → ProbeLetter
  | .I => .Z
  | .Z => .I
  | .E => .E

def sign : ProbeLetter → ℂ
  | .E => -1
  | _ => 1

def transverseFactor : ProbeLetter → ℂ
  | .I => 0
  | .Z => 2 * Complex.I
  | .E => 2

def transverseLetter : ProbeLetter → LocalProbe
  | .I => .literal .I
  | .Z => .literal .Y
  | .E => .literal .Z

theorem mulZ (x : ProbeLetter) (p : Pauli) :
    x.eval.left .Z p = x.twist.eval p ∧ x.eval.right .Z p = x.sign * x.twist.eval p := by
  cases x <;> cases p <;> norm_num [eval,twist,sign,LocalProbe.right,LocalProbe.left,
    LocalProbe.literal,LocalProbe.raising,Pauli.combine,Pauli.phase]

theorem bracketX (x : ProbeLetter) (p : Pauli) :
    x.eval.right .X p - x.eval.left .X p = x.transverseFactor * x.transverseLetter p := by
  cases x <;> cases p <;> norm_num [eval,transverseFactor,transverseLetter,LocalProbe.right,LocalProbe.left,
    LocalProbe.literal,LocalProbe.raising,Pauli.combine,Pauli.phase]
  ring

end ProbeLetter

theorem probe_field_eq {m} (c : PauliWord m → ℂ) (A : Fin m → LocalProbe) (j : Fin m) (p : Pauli) :
    probeResponse c A (fieldWord j p) =
      contract c (Function.update A j (fun b => (A j).right p b - (A j).left p b)) := by
  have r : (fun i => (A i).right (fieldWord j p i)) = Function.update A j ((A j).right p) := by
    funext i; by_cases eq : i=j <;> simp [eq,fieldWord]
  have l : (fun i => (A i).left (fieldWord j p i)) = Function.update A j ((A j).left p) := by
    funext i; by_cases eq : i=j <;> simp [eq,fieldWord]
  rw [probeResponse,r,l,contract_update_sub]

theorem contract_update_scale {m} (c : PauliWord m → ℂ) (A : Fin m → LocalProbe)
    (j : Fin m) (z : ℂ) (a : LocalProbe) :
    contract c (Function.update A j (fun x => z * a x)) = z * contract c (Function.update A j a) := by
  let scal (i : Fin m) : ℂ := if i=j then z else 1
  have eq : Function.update A j (fun x => z*a x) = fun i x => scal i * Function.update A j a i x := by
    funext i p; by_cases h : i=j <;> simp [h,scal]
  rw [eq,contract_scale]
  simp [scal]

theorem letter_X {m} (c : PauliWord m → ℂ) (A : Fin m → ProbeLetter) (j : Fin m) :
    probeResponse c (fun i => (A i).eval) (fieldWord j .X) =
      (A j).transverseFactor * contract c (Function.update (fun i => (A i).eval) j (A j).transverseLetter) := by
  rw [probe_field_eq]
  simp only [ProbeLetter.bracketX,contract_update_scale]

theorem letter_Z {m} (c : PauliWord m → ℂ) (A : Fin m → ProbeLetter) (j : Fin m) :
    probeResponse c (fun i => (A i).eval) (fieldWord j .Z) =
      ((A j).sign-1) * contract c (Function.update (fun i => (A i).eval) j (A j).twist.eval) := by
  rw [probe_field_eq]
  simp only [fun b => ((A j).mulZ b).1,fun b => ((A j).mulZ b).2,← sub_one_mul,contract_update_scale]

def twistBond {m} (A : Fin m → ProbeLetter) (i j : Fin m) (t : Fin m) : LocalProbe :=
  if t=i ∨ t=j then (A t).twist.eval else (A t).eval

theorem letter_ZZ {m} (c : PauliWord m → ℂ) (A : Fin m → ProbeLetter) (i : Fin m)
    (ne : i ≠ offset i 1) :
    probeResponse c (fun t => (A t).eval) (bondWord i) =
      ((A i).sign * (A (offset i 1)).sign - 1) * contract c (twistBond A i (offset i 1)) := by
  let j := offset i 1
  let S (t : Fin m) : ℂ := if t=i then (A i).sign else if t=j then (A j).sign else 1
  have equal (t : Fin m) (p : Pauli) :
      (A t).eval.left (bondWord i t) p = twistBond A i j t p ∧
      (A t).eval.right (bondWord i t) p = S t * twistBond A i j t p := by
    change i ≠ j at ne
    by_cases h : t=i
    · subst t
      simpa [bondWord,S,twistBond,← show offset i 1=j from rfl,ne,j] using (A i).mulZ p
    by_cases g : t=j
    · subst t
      simpa [bondWord,S,twistBond,j,ne.symm] using (A j).mulZ p
    · simp [bondWord,S,twistBond,show offset i 1=j from rfl,h,g]
  have left : (fun t => (A t).eval.left (bondWord i t)) = twistBond A i j :=
    funext fun t => funext fun p => (equal t p).1
  have right : (fun t => (A t).eval.right (bondWord i t)) = fun t p => S t * twistBond A i j t p :=
    funext fun t => funext fun p => (equal t p).2
  have prod : ∏ t, S t = (A i).sign * (A j).sign := by
    classical
    rw [← Finset.prod_subset (Finset.subset_univ {i,j})]
    · simp [S,ne,Ne.symm ne,j]
    · intro t _ ht; simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
      simp [S,ht.1,ht.2]
  rw [probeResponse,right,left,contract_scale,prod]
  ring

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
