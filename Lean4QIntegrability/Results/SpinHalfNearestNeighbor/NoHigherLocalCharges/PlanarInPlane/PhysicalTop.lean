module

public import Lean4QIntegrability.Knowledge.Pauli.RangeReduction
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.TensorRows
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.CanonicalRows

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane

open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters axis hamiltonian)
open Chain (offset)

theorem next_onto {N} : Function.Surjective (fun s : Fin N => offset s 1) :=
  Finite.surjective_of_injective (fun _ _ h => (offset_start_injective 1 _ _).mp h)

private def interiorList {n} (u : PauliWord (n + 3)) := List.ofFn (fun d : Fin (n + 1) =>
  u d.succ.castSucc)

private theorem list_on_window {n} (u : PauliWord (n + 3)) :
    List.ofFn u = u 0 :: (interiorList u ++ [u (Fin.last (n + 2))]) := by
  rw [List.ofFn_succ', List.ofFn_succ, List.concat_eq_append]
  rfl

private theorem coeff_ofFn {N k} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (u : PauliWord k) :
    (placed s u).coeff Q = listCoeff Q s (List.ofFn u) := by
  have eq : readList (List.ofFn u) (by simp : (List.ofFn u).length = k) = u := by
    funext i; simp [readList]
  rw [listCoeff, ← placed_readList _ _ (by simp : (List.ofFn u).length = k), eq]

private theorem label_of_ne_I {x : Pauli} (h : x ≠ .I) : ∃ a : Fin 3, x = axis a := by
  cases x
  · exact (h rfl).elim
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem nonplanar_axis {a : Fin 3} (h : ¬ (axis a = .X ∨ axis a = .Y)) : a = 2 := by
  fin_cases a <;> simp_all [axis]

/-- On the physical ring, the highest-range coefficient has planar endpoints
and only Z factors between them. The all-Z coefficient matrix propagates
between consecutive sites even for a position-dependent charge. -/
theorem physical_top {N n} (hN : 2 * (n + 4) ≤ N) (p : Parameters)
    (B : Blockˣ) (form : p.J.map Complex.ofReal = padPlane B)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (hamiltonian .periodic p N) Q) :
    (∀ s, TopShapeAt Q n s) ∧ (∀ s, (B.val * epsilon) * topBlock Q n (offset s 1) =
      topBlock Q n s * (epsilon * B.val)) := by
  have raw (s : Fin N) (x y : Pauli) (m : List Pauli) (hm : m.length = n) := by
    simpa only [form] using physical_extension_rows hN p hQ s x y m hm
  obtain ⟨endpts, dead⟩ := shape_of_extension_rows (fun s : Fin N => offset s 1) next_onto n
    (endpointTable Q) B (↑B⁻¹) (Units.inv_mul B) (Units.mul_inv B) raw
  constructor
  · intro s u hl hr i hi
    obtain ⟨a, ha⟩ := label_of_ne_I hl
    obtain ⟨b, hb⟩ := label_of_ne_I hr
    let m := interiorList u
    have hm : m.length = n + 1 := by simp [m, interiorList]
    rw [coeff_ofFn, list_on_window, ha, hb]
    change endpointTable Q s m a b = 0
    by_cases first : i.val = 0
    · have eq : i = 0 := Fin.ext first
      have az := nonplanar_axis (a := a) (by simpa [Allowed, eq, ha] using hi)
      rw [← endpts s m hm, az]
      fin_cases b <;> rfl
    by_cases last : i.val + 1 = n + 3
    · have eq : i = Fin.last (n + 2) := Fin.ext (by change i.val = n + 2; omega)
      have bz := nonplanar_axis (a := b) (by simpa [Allowed, eq, hb] using hi)
      rw [← endpts s m hm, bz]
      fin_cases a <;> rfl
    · let d : Fin (n + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
      have atPos : d.succ.castSucc = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
      have mem : u i ∈ m := by
        apply List.mem_ofFn.mpr
        exact ⟨d, congrArg u atPos⟩
      obtain ⟨pre,tail,split⟩ := List.append_of_mem mem
      have nz : u i ≠ .Z := by simpa only [Allowed, ite_eq_right (not_or.mpr ⟨first, last⟩)] using hi
      have zero := dead s pre (u i) tail nz (split ▸ hm)
      rw [split, zero]; rfl
  · intro s
    have e := raw s .Z .Z (zRun n) (zRun_length n)
    rw [← zRun_snoc, ← zRun_cons] at e
    rw [← endpts (offset s 1) _ (zRun_length _), ← endpts s _ (zRun_length _)] at e
    have top (s' : Fin N) : corner (endpointTable Q s' (zRun (n + 1))) = topBlock Q n s' := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have lhs (A D : Block) : corner (padPlane A * crossTable .Z * padPlane D) = A * epsilon * D := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [corner, padPlane, crossTable, epsilon, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    have projected := congrArg corner e
    rw [lhs, lhs] at projected
    simpa only [top, Matrix.mul_assoc] using projected

/-- Vanishing of the planar all-Z block eliminates the entire top range
once the other letters are excluded. -/
theorem drop_of_topBlock {N n} (room : n + 3 ≤ N) {Q : Op (Fin 2) (Fin N)}
    (rangeQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3))
    (shape : ∀ s, TopShapeAt Q n s) (zero : ∀ s, topBlock Q n s = 0) :
    Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2) := by
  apply reduce_of_top_zero room rangeQ
  intro s u first last
  by_cases bad : ∃ i : Fin (n + 3), ¬ Allowed (n + 3) i.val (u i)
  · obtain ⟨i,hi⟩ := bad
    exact shape s u first last i hi
  push Not at bad
  have allowedPlane {x : Pauli} (h : x = .X ∨ x = .Y) : ∃ i : Fin 2, x = plane i := by
    rcases h with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨a, ha⟩ := allowedPlane (show u 0 = .X ∨ u 0 = .Y by simpa [Allowed] using bad 0)
  obtain ⟨b, hb⟩ := allowedPlane (show u (Fin.last (n + 2)) = .X ∨ u (Fin.last (n + 2)) = .Y by
    simpa [Allowed] using bad (Fin.last (n + 2)))
  have middle : interiorList u = zRun (n + 1) := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp [interiorList], ?_⟩
    intro x hx
    obtain ⟨d,rfl⟩ := List.mem_ofFn.mp hx
    have inland : ¬ (d.succ.castSucc.val = 0 ∨ d.succ.castSucc.val + 1 = n + 3) := by
      change ¬ (d.val + 1 = 0 ∨ d.val + 1 + 1 = n + 3)
      have := d.isLt; omega
    simpa only [Allowed, ite_eq_right inland] using bad d.succ.castSucc
  rw [coeff_ofFn, list_on_window, ha, hb, middle]
  exact congrArg (fun M : Block => M a b) (zero s)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
