module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.OneZShift
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.EndLetters

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

theorem frame_antisymmetry {N n} (hN : 2 * (n + 2) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 2) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (middle : PauliWord n) :
    (placed s (frame .Z middle .Y)).coeff Q = -(placed s (frame .Y middle .Z)).coeff Q := by
  let w := frame .Y middle .Y
  have eq := yz_antisymmetry (by omega) hN p hJ hg hQ s w (frame_first ..) (frame_last ..)
  have lh : PauliWord.combine w (fieldWord 0 .X) = frame .Z middle .Y :=
    combine_field_head .X .Y _
  have rh : PauliWord.combine w (fieldWord (Fin.last (n+1)) .X) = frame .Y middle .Z := by
    simp only [w,frame_as_snoc,combine_field_last,Pauli.combine]
  change (placed s (PauliWord.combine w (fieldWord 0 .X))).coeff Q =
    -(placed s (PauliWord.combine w (fieldWord (Fin.last (n+1)) .X))).coeff Q at eq
  rwa [lh,rh] at eq

/-- Chiba IV B.2–B.3: move an initial interior X to the other end of the
interior while translating the starting site by one. -/
theorem oneZ_transfer {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (middle : PauliWord n) :
    (placed s (frame .Z (Fin.cons .X middle) .Y)).coeff Q =
      (placed (offset s 1) (frame .Z (Fin.snoc middle .X) .Y)).coeff Q := by
  let l : Fin (n+4) := 0
  let a := (0 : Fin (n+3)).succ
  let b := (Fin.last (n+2)).castSucc
  let r := Fin.last (n+3)
  let w : PauliWord (n+4) := Fin.cons .Z (Fin.cons .X (Fin.snoc (Fin.snoc middle .X) .Z))
  have ws : w = Fin.snoc (Fin.snoc (Fin.cons .Z (Fin.cons .X middle)) .X) .Z := by
    simp only [w,Fin.cons_snoc_eq_snoc_cons]
  have la : offset l 1 = a := Fin.ext (Nat.mod_eq_of_lt (by change 1<n+4; omega))
  have br : offset b 1 = r := Fin.ext (Nat.mod_eq_of_lt (by change n+3<n+4; omega))
  have dla : l ≠ a := fun e => by have := congrArg Fin.val e; change 0=1 at this; omega
  have dbr : b ≠ r := fun e => by have := congrArg Fin.val e; change n+2=n+3 at this; omega
  have wl : w l = .Z := by simp [w,l]
  have wa : w a = .X := by simp [w,a]
  have wb : w b = .X := by rw [ws]; simp [b]
  have wr : w r = .Z := by rw [ws]; simp [r]
  have eq := maximal_bond_relation (by omega) hN p hJ hQ s w wl wr
  let c (v : PauliWord (n+4)) := (placed s v).coeff Q
  change termResponse c w (bondWord l) + termResponse c w (bondWord b) = 0 at eq
  have le : PauliWord.combine w (bondWord l) = Fin.cons .I (frame .Y (Fin.snoc middle .X) .Z) :=
    combine_bond_head .Z .X _
  have re : PauliWord.combine w (bondWord b) = Fin.snoc (frame .Z (Fin.cons .X middle) .Y) .I := by
    rw [ws,show b = (Fin.last (n+2)).castSucc from rfl,combine_bond_last]
    simp only [frame_as_snoc,Pauli.combine]
  have phl := bond_phase w l (by simpa [la] using dla)
  have phr := bond_phase w b (by simpa [br] using dbr)
  rw [termResponse,termResponse,phl.1,phl.2,phr.1,phr.2,la,br,wl,wa,wb,wr,le,re] at eq
  change _ * (placed s (Fin.cons .I (frame .Y (Fin.snoc middle .X) .Z))).coeff Q +
    _ * (placed s (Fin.snoc (frame .Z (Fin.cons .X middle) .Y) .I)).coeff Q = 0 at eq
  rw [placed_cons_I s _ (by omega) (by omega), placed_snoc_I s _ (by omega)] at eq
  have ne : Pauli.X.phase .Z - Pauli.Z.phase .X ≠ 0 := by
    intro he; have := congrArg Complex.im he; norm_num [Pauli.phase] at this
  simp only [show Pauli.Z.phase .Z = 1 from rfl, one_mul, mul_one, ← mul_add] at eq
  have sumzero := (mul_eq_zero.mp eq).resolve_left ne
  rw [frame_antisymmetry hN p hJ hg hQ (offset s 1)]
  apply eq_neg_of_add_eq_zero_left
  rwa [add_comm] at sumzero

/-- Chiba IV B.3. In a one-Z coefficient, every interior letter must be X. -/
theorem oneZ_nonX_zero {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (middle : PauliWord (n + 1)) (i : Fin (n + 1)) (diff : middle i ≠ .X) :
    (placed s (frame .Z middle .Y)).coeff Q = 0 := by
  have head_zero (j : Fin N) (xs : PauliWord (n+1)) (h : xs 0 ≠ .X) :
      (placed j (frame .Z xs .Y)).coeff Q = 0 := by
    apply zy_requires_x (by omega) hN p hJ hg hQ j _ (frame_first ..) _ (frame_last ..)
    change frame .Z xs .Y (0 : Fin (n+2)).succ ≠ .X
    simpa [frame] using h
  exact rotation_nonX (fun s xs => (placed s (frame .Z xs .Y)).coeff Q) head_zero
    (oneZ_transfer hN p hJ hg hQ) s middle i diff

/-- The exceptional single-Z coefficient is the same at every starting site. -/
theorem oneZ_site_independent {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s t : Fin N) :
    let word := frame .Z (fun _ : Fin (n+1) => .X) .Y
    (placed s word).coeff Q = (placed t word).coeff Q :=
  rotation_constant (fun s xs => (placed s (frame .Z xs .Y)).coeff Q) (oneZ_transfer hN p hJ hg hQ) s t

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
