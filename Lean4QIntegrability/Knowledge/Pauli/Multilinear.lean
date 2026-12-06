module

public import Lean4QIntegrability.Knowledge.Pauli.PauliAlgebra

@[expose] public section

namespace Lean4QIntegrability

open Chain (offset)

/-- Coordinates of a one-site probe in the Pauli basis. -/
abbrev LocalProbe := Pauli → ℂ

def LocalProbe.literal (a : Pauli) : LocalProbe := fun b => if b=a then 1 else 0

def LocalProbe.raising : LocalProbe := fun a =>
  match a with
  | .X => 1
  | .Y => Complex.I
  | _ => 0

def probeWeight {m} (A : Fin m → LocalProbe) (w : PauliWord m) : ℂ := ∏ i, A i (w i)

noncomputable def contract {m} (c : PauliWord m → ℂ) (A : Fin m → LocalProbe) : ℂ :=
  ∑ w, probeWeight A w * c w

theorem contract_literal {m} (c : PauliWord m → ℂ) (u : PauliWord m) :
    contract c (fun i => LocalProbe.literal (u i)) = c u := by
  classical
  unfold contract
  rw [Finset.sum_eq_single u]
  · simp [probeWeight,LocalProbe.literal]
  · intro w _ hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have z : probeWeight (fun t => LocalProbe.literal (u t)) w = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [LocalProbe.literal,hi])
    simp [z]
  · simp

theorem combine_involution {m} (w v : PauliWord m) : (w.combine v).combine v = w := by
  funext i; change ((w i).combine (v i)).combine (v i) = _
  cases w i <;> cases v i <;> rfl

def combineEquiv {m} (v : PauliWord m) : PauliWord m ≃ PauliWord m where
  toFun w := w.combine v
  invFun w := w.combine v
  left_inv w := combine_involution w v
  right_inv w := combine_involution w v

/-- Pauli coefficients after right or left multiplication by one Pauli factor. -/
def LocalProbe.right (a : LocalProbe) (p : Pauli) : LocalProbe := fun b =>
  a (b.combine p) * (b.combine p).phase p

def LocalProbe.left (a : LocalProbe) (p : Pauli) : LocalProbe := fun b =>
  a (b.combine p) * p.phase (b.combine p)

@[simp] theorem LocalProbe.right_I (a : LocalProbe) : a.right .I = a := by
  funext b; cases b <;> simp [right,Pauli.combine,Pauli.phase]

@[simp] theorem LocalProbe.left_I (a : LocalProbe) : a.left .I = a := by
  funext b; cases b <;> simp [left,Pauli.combine,Pauli.phase]

theorem contract_mul_right {m} (c : PauliWord m → ℂ) (A : Fin m → LocalProbe) (v : PauliWord m) :
    contract c (fun i => (A i).right (v i)) =
      ∑ w, probeWeight A w * w.phase v * c (w.combine v) := by
  classical
  unfold contract
  apply Fintype.sum_equiv (combineEquiv v)
  intro w
  change _ = probeWeight A (w.combine v) * (w.combine v).phase v * c ((w.combine v).combine v)
  rw [combine_involution]
  simp [probeWeight, LocalProbe.right, PauliWord.phase, PauliWord.combine, Finset.prod_mul_distrib]

theorem contract_mul_left {m} (c : PauliWord m → ℂ) (A : Fin m → LocalProbe) (v : PauliWord m) :
    contract c (fun i => (A i).left (v i)) =
      ∑ w, probeWeight A w * v.phase w * c (w.combine v) := by
  classical
  unfold contract
  apply Fintype.sum_equiv (combineEquiv v)
  intro w
  change _ = probeWeight A (w.combine v) * v.phase (w.combine v) * c ((w.combine v).combine v)
  rw [combine_involution]
  simp [probeWeight, LocalProbe.left, PauliWord.phase, PauliWord.combine, Finset.prod_mul_distrib]

theorem contract_scale {m} (c : PauliWord m → ℂ) (A : Fin m → LocalProbe) (a : Fin m → ℂ) :
    contract c (fun i p => a i * A i p) = (∏ i, a i) * contract c A := by
  simp [contract,probeWeight,Finset.prod_mul_distrib,Finset.mul_sum,mul_assoc]

theorem contract_update_sub {m} (c : PauliWord m → ℂ) (A : Fin m → LocalProbe)
    (j : Fin m) (x y : LocalProbe) :
    contract c (Function.update A j x) - contract c (Function.update A j y) =
      contract c (Function.update A j (fun p => x p - y p)) := by
  classical
  unfold contract
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have split (b : LocalProbe) : probeWeight (Function.update A j b) w =
      b (w j) * ∏ i ∈ Finset.univ.erase j, A i (w i) := by
    unfold probeWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [split,sub_mul]

end Lean4QIntegrability
