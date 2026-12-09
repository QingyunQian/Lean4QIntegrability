module

public import Lean4QIntegrability.Knowledge.Pauli.ContractWord
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Transfer

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

def pureWord (n : ℕ) (a b : Pauli) : PauliWord (n+3) := frame a (fun _ => .X) b

theorem oneZ_other_zero {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (v : PauliWord (n + 3))
    (h : (v 0 = .Z ∧ Transverse (v (Fin.last (n + 2))) ∧ v ≠ pureWord n .Z .Y) ∨
      (Transverse (v 0) ∧ v (Fin.last (n + 2)) = .Z ∧ v ≠ pureWord n .Y .Z)) :
    (placed s v).coeff Q = 0 := by
  let mid : PauliWord (n+1) := Fin.init (Fin.tail v)
  have shape := split_frame v
  change frame (v 0) mid (v (Fin.last (n+2))) = v at shape
  have diff (a b : Pauli) (e : frame a mid b = v) (hn : v ≠ pureWord n a b) :
      ∃ i, mid i ≠ .X := by
    by_contra! h
    exact hn (e.symm.trans (congrArg (fun x : PauliWord (n+1) => frame a x b) (funext h)))
  rcases h with ⟨hl,hr,hn⟩ | ⟨hl,hr,hn⟩
  · rcases hr with hx | hy
    · exact zx_endpoints (by omega) hN p hJ hg hQ s v (Or.inl ⟨hl,hx⟩)
    · rw [hl,hy] at shape
      obtain ⟨i,hi⟩ := diff _ _ shape hn
      rw [← shape]; exact oneZ_nonX_zero hN p hJ hg hQ s mid i hi
  · rcases hl with hx | hy
    · exact zx_endpoints (by omega) hN p hJ hg hQ s v (Or.inr ⟨hx,hr⟩)
    · rw [hy,hr] at shape
      obtain ⟨i,hi⟩ := diff _ _ shape hn
      have z := oneZ_nonX_zero hN p hJ hg hQ s mid i hi
      rw [frame_antisymmetry hN p hJ hg hQ s,shape] at z
      simpa using z

theorem weight_factor {m} {A : Fin m → LocalProbe} {w : PauliWord m}
    (h : probeWeight A w ≠ 0) (i : Fin m) : A i (w i) ≠ 0 := by
  intro hi; exact h (Finset.prod_eq_zero (Finset.mem_univ i) hi)

theorem contract_one_term {N m} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (A : Fin m → LocalProbe)
    (v : PauliWord m) (h : ∀ w ≠ v, probeWeight A w ≠ 0 → (placed s w).coeff Q = 0) :
    placedContract Q s A = probeWeight A v * (placed s v).coeff Q := by
  unfold placedContract contract
  refine Finset.sum_eq_single v (fun w _ ne => ?_) (by simp)
  by_cases z : probeWeight A w = 0
  · simp [z]
  · simp [h w ne z]

theorem project_leftZ {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (A : Fin (n + 3) → LocalProbe) (first : ∀ a, A 0 a ≠ 0 → a = .Z)
    (last : ∀ a, A (Fin.last (n + 2)) a ≠ 0 → Transverse a) :
    placedContract Q s A = probeWeight A (pureWord n .Z .Y) * (placed s (pureWord n .Z .Y)).coeff Q := by
  apply contract_one_term
  intro w ne hw
  exact oneZ_other_zero hN p hJ hg hQ s w (Or.inl
    ⟨first _ (weight_factor hw _),last _ (weight_factor hw _),ne⟩)

theorem project_rightZ {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (A : Fin (n + 3) → LocalProbe) (first : ∀ a, A 0 a ≠ 0 → Transverse a)
    (last : ∀ a, A (Fin.last (n + 2)) a ≠ 0 → a = .Z) :
    placedContract Q s A = probeWeight A (pureWord n .Y .Z) * (placed s (pureWord n .Y .Z)).coeff Q := by
  apply contract_one_term
  intro w ne hw
  exact oneZ_other_zero hN p hJ hg hQ s w (Or.inr
    ⟨first _ (weight_factor hw _),last _ (weight_factor hw _),ne⟩)

theorem project_transverse {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (A : Fin (n + 3) → LocalProbe) (first : ∀ a, A 0 a ≠ 0 → Transverse a)
    (last : ∀ a, A (Fin.last (n + 2)) a ≠ 0 → Transverse a) :
    placedContract Q s A = 0 := by
  apply Finset.sum_eq_zero
  intro w _
  by_cases hw : probeWeight A w = 0
  · simp [hw]
  · have z := transverse_endpoints (by omega) hN p hJ hQ s w
      (first _ (weight_factor hw _)) (last _ (weight_factor hw _))
    simp [z]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
