module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.DoubleZTransfer

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

theorem doubleZ_nonX_zero {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (xs : PauliWord (n + 1)) (i : Fin (n + 1)) (hi : xs i ≠ .X) :
    (placed s (frame .Z xs .Z)).coeff Q = 0 := by
  apply rotation_nonX (fun s xs => (placed s (frame .Z xs .Z)).coeff Q) _ (doubleZ_transfer hN p hp hQ) s xs i hi
  intro j u hu
  have eq := doubleZ_head_zero hN p hp hQ j (u 0) (Fin.tail u) hu
  rwa [Fin.cons_self_tail] at eq

theorem doubleZ_site_independent {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s t : Fin N) : (placed s (pureWord n .Z .Z)).coeff Q = (placed t (pureWord n .Z .Z)).coeff Q :=
  rotation_constant (fun s xs => (placed s (frame .Z xs .Z)).coeff Q) (doubleZ_transfer hN p hp hQ) s t

/-- All top coefficients except Z X...X Z have now been eliminated. -/
theorem top_other_zero {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (v : PauliWord (n + 3)) (l : v 0 ≠ .I) (r : v (Fin.last (n + 2)) ≠ .I)
    (ne : v ≠ pureWord n .Z .Z) : (placed s v).coeff Q = 0 := by
  by_cases a : v 0 = .Z
  · by_cases b : v (Fin.last (n+2)) = .Z
    · let xs : PauliWord (n+1) := Fin.init (Fin.tail v)
      have eq := split_frame v
      change frame (v 0) xs (v (Fin.last (n+2))) = v at eq
      rw [a,b] at eq
      have diff : ∃ i, xs i ≠ .X := by
        by_contra! h
        exact ne (eq.symm.trans (congrArg (fun q : PauliWord (n+1) => frame .Z q .Z) (funext h)))
      obtain ⟨i,hi⟩ := diff
      rw [← eq]; exact doubleZ_nonX_zero hN p hp hQ s xs i hi
    · have tr : Transverse (v (Fin.last (n+2))) := by cases h : v (Fin.last (n+2)) <;> simp_all [Transverse]
      exact transverse_top_zero hN p hp hQ s v _ _ (Or.inl ⟨rfl,rfl⟩) l tr
  · have tr : Transverse (v 0) := by cases h : v 0 <;> simp_all [Transverse]
    exact transverse_top_zero hN p hp hQ s v _ _ (Or.inr ⟨rfl,rfl⟩) r tr

/-- Among one-shorter words with two transverse ends only Y X...X Y survives. -/
theorem lower_other_zero {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (v : PauliWord (n + 2)) (l : Transverse (v 0)) (r : Transverse (v (Fin.last (n + 1))))
    (ne : v ≠ frame .Y (fun _ : Fin n => .X) .Y) : (placed s v).coeff Q = 0 := by
  let xs : PauliWord n := Fin.init (Fin.tail v)
  have eq := split_frame v
  change frame (v 0) xs (v (Fin.last (n+1))) = v at eq
  rcases l with x | y
  · rw [x] at eq; rw [← eq]; exact lower_Xleft hN p hp hQ s xs _ r
  rcases r with x | z
  · rw [x,y] at eq; rw [← eq]; exact lower_Xright hN p hp hQ s xs .Y (Or.inr rfl)
  rw [y,z] at eq
  have diff : ∃ i, xs i ≠ .X := by
    by_contra! h
    exact ne (eq.symm.trans (congrArg (fun q : PauliWord n => frame .Y q .Y) (funext h)))
  obtain ⟨i,hi⟩ := diff
  have dz := doubleZ_nonX_zero hN p hp hQ s (Fin.snoc xs .X) i.castSucc (by simpa using hi)
  have e := YY_from_right hN p hp hQ s xs
  rw [dz,mul_zero,add_zero,eq] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast hp.1)

theorem project_top {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (A : Fin (n + 3) → LocalProbe) (l : A 0 .I = 0) (r : A (Fin.last (n + 2)) .I = 0) :
    placedContract Q s A = probeWeight A (pureWord n .Z .Z) * (placed s (pureWord n .Z .Z)).coeff Q := by
  apply contract_one_term
  intro w ne hw
  apply top_other_zero hN p hp hQ s w _ _ ne
  · intro h; exact weight_factor hw 0 (h ▸ l)
  · intro h; exact weight_factor hw _ (h ▸ r)

theorem project_lower {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (A : Fin (n + 2) → LocalProbe) (l : ∀ a, A 0 a ≠ 0 → Transverse a)
    (r : ∀ a, A (Fin.last (n + 1)) a ≠ 0 → Transverse a) :
    let w := frame .Y (fun _ : Fin n => .X) .Y
    placedContract Q s A = probeWeight A w * (placed s w).coeff Q := by
  apply contract_one_term
  intro w ne hw
  exact lower_other_zero hN p hp hQ s w (l _ (weight_factor hw _)) (r _ (weight_factor hw _)) ne

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
