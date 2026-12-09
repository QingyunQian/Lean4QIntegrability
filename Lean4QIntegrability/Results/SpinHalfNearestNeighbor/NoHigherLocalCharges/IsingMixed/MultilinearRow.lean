module

public import Lean4QIntegrability.Knowledge.Pauli.Multilinear
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.MaximalRow

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

noncomputable def probeResponse {m} (c : PauliWord m → ℂ) (A : Fin m → LocalProbe) (v : PauliWord m) : ℂ :=
  contract c (fun i => (A i).right (v i)) - contract c (fun i => (A i).left (v i))

theorem probeResponse_eq {m} (c : PauliWord m → ℂ) (A : Fin m → LocalProbe) (v : PauliWord m) :
    probeResponse c A v = ∑ w, probeWeight A w * termResponse c w v := by
  simp only [probeResponse,contract_mul_right,contract_mul_left,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  unfold termResponse
  ring

theorem lift_open_rows {N n} (p : AxisParameters) {Q : Op (Fin 2) (Fin N)} (s : Fin N) (A : Fin (n + 2) → LocalProbe)
    (physical : ∀ w : PauliWord (n+2), probeWeight A w ≠ 0 →
      let c (u : PauliWord (n+2)) := (placed s u).coeff Q
      (∑ i : Fin (n+1), (p.J : ℂ)*termResponse c w (bondWord i.castSucc)) +
      (∑ i : Fin (n+2), ((p.g : ℂ)*termResponse c w (fieldWord i .X) + (p.h : ℂ)*termResponse c w (fieldWord i .Z))) = 0) :
    let c (u : PauliWord (n+2)) := (placed s u).coeff Q
    (∑ i : Fin (n+1), (p.J : ℂ) * probeResponse c A (bondWord i.castSucc)) +
    (∑ i : Fin (n+2), ((p.g : ℂ) * probeResponse c A (fieldWord i .X) +
      (p.h : ℂ) * probeResponse c A (fieldWord i .Z))) = 0 := by
  classical
  let c (u : PauliWord (n+2)) := (placed s u).coeff Q
  have weighted (w : PauliWord (n+2)) :
      probeWeight A w * ((∑ i : Fin (n+1), (p.J : ℂ) * termResponse c w (bondWord i.castSucc)) +
        ∑ i : Fin (n+2), ((p.g : ℂ) * termResponse c w (fieldWord i .X) +
          (p.h : ℂ) * termResponse c w (fieldWord i .Z))) = 0 := by
    by_cases z : probeWeight A w = 0
    · rw [z,zero_mul]
    · rw [physical w z,mul_zero]
  let wgt := probeWeight A
  have swap {ι : Type} [Fintype ι] (g : ℂ) (words : ι → PauliWord (n+2)) :
      (∑ i, g * probeResponse c A (words i)) =
        ∑ w, wgt w * ∑ i, g * termResponse c w (words i) := by
    simp only [probeResponse_eq,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro i _
    dsimp [wgt]; ring
  change _ + (∑ i : Fin (n+2), ((p.g : ℂ)*probeResponse c A (fieldWord i .X) +
      (p.h : ℂ)*probeResponse c A (fieldWord i .Z))) = 0
  rw [Finset.sum_add_distrib,swap,swap,swap,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro w _
  simpa only [wgt,Finset.sum_add_distrib,mul_add] using weighted w

theorem maximal_probe_row {N n} (hN : 2 * (n + 2) + 3 ≤ N) (p : AxisParameters) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .periodic (n + 2) (axisHamiltonian .periodic p N) Q) (s : Fin N) (A : Fin (n + 2) → LocalProbe)
    (hl : A 0 .I = 0) (hr : A (Fin.last (n + 1)) .I = 0) :
    let c (u : PauliWord (n+2)) := (placed s u).coeff Q
    (∑ i : Fin (n+1), (p.J : ℂ) * probeResponse c A (bondWord i.castSucc)) +
    (∑ i : Fin (n+2), ((p.g : ℂ) * probeResponse c A (fieldWord i .X) +
      (p.h : ℂ) * probeResponse c A (fieldWord i .Z))) = 0 := by
  apply lift_open_rows p s A
  intro w hw
  apply maximal_row hN p hQ s w
  · intro h
    exact hw (Finset.prod_eq_zero (Finset.mem_univ 0) (h ▸ hl))
  · intro h
    exact hw (Finset.prod_eq_zero (Finset.mem_univ (Fin.last (n+1))) (h ▸ hr))

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
