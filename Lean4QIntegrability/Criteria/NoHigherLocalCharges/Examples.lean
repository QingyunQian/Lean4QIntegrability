module

public import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Basic

@[expose] public section

namespace Lean4QIntegrability.NoHigherLocalCharges

variable {b : Boundary} {H : ChainFamily b}

/-- Exact range is the least interval bound for which the operator lies in the local space. -/
def HasExactRange {d N : ℕ} (b : Boundary) (Q : Op (Fin d) (Fin N)) (k : ℕ) : Prop :=
  IsLeast {t | Q ∈ Chain.rangeLE (Fin d) b N t} k

/-- Excluding exact ranges from three to half the size gives the threshold twice the range. -/
theorem of_half_size_window (hr : IsInteractionRange H 2)
    (exclude : ∀ N (hN : N ∈ H.sizes) ℓ, 3 ≤ ℓ → 2 * ℓ ≤ N →
      ∀ Q, Commute (H.hamiltonian N hN) Q → ¬ HasExactRange b Q ℓ) :
    (criterion b).property H := by
  classical
  refine ⟨2, hr, fun k _ => ⟨2 * k, ?_⟩⟩
  intro N hN hlarge Q charge
  let P := fun t => Q ∈ Chain.rangeLE (Fin H.dim) b N t
  have hex : ∃ t, P t := ⟨k, charge.1⟩
  have exactRange : HasExactRange b Q (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun _ => Nat.find_min' hex⟩
  have hk := Nat.find_min' hex (show P k from charge.1)
  have hsmall : Nat.find hex ≤ 2 := by
    by_contra! h
    exact exclude N hN _ h (by omega) Q charge.2 exactRange
  exact Chain.rangeLE_mono hsmall exactRange.1

/-- A fixed higher-range counterexample at cofinally many allowed lengths refutes the property. -/
theorem not_of_cofinal_charges {r k : ℕ} (hr : IsInteractionRange H r) (hk : r < k)
    (witness : ∀ B : ℕ, ∃ N, ∃ hN : N ∈ H.sizes, B ≤ N ∧
      ∃ Q, Chain.IsLocalCharge b k (H.hamiltonian N hN) Q ∧
        Q ∉ Chain.rangeLE (Fin H.dim) b N r) : ¬ (criterion b).property H := by
  rintro ⟨s, hs, absence⟩
  obtain rfl := hr.unique hs
  obtain ⟨B, bound⟩ := absence k hk
  obtain ⟨N, hN, large, Q, conserved, above⟩ := witness B
  exact above (bound N hN large Q conserved)

/-- In particular, exact range three at arbitrarily large lengths rules out the criterion at two. -/
theorem not_of_cofinal_range_three (hr : IsInteractionRange H 2)
    (witness : ∀ B : ℕ, ∃ N, ∃ hN : N ∈ H.sizes, B ≤ N ∧
      ∃ Q, Commute (H.hamiltonian N hN) Q ∧ HasExactRange b Q 3) :
    ¬ (criterion b).property H := by
  apply not_of_cofinal_charges hr (by decide : 2 < 3)
  intro B
  obtain ⟨N, hN, large, Q, comm, hQ, least⟩ := witness B
  exact ⟨N, hN, large, Q, ⟨hQ, comm⟩, fun h => (by decide : ¬ 3 ≤ 2) (least h)⟩

private theorem range_zero_diagonal {d N : ℕ} {Q : Op (Fin d) (Fin N)}
    (h : Q ∈ Chain.rangeLE (Fin d) b N 0) (s t : Fin N → Fin d) : Q s s = Q t t := by
  induction h using Submodule.span_induction with
  | mem A hA =>
    rcases hA with hA | ⟨m, hm, le, j, _, C, rfl⟩
    · obtain rfl : A = 1 := hA
      simp
    · obtain rfl : m = 0 := by omega
      simp [Op.embed_apply, show s ∘ Chain.shift j hm = t ∘ Chain.shift j hm from Subsingleton.elim _ _]
  | zero => rfl
  | add A B _ _ ha hb => simp [Matrix.add_apply, ha, hb]
  | smul a A _ ha => simp [Matrix.smul_apply, ha]

/-- Diagonal entries on two constant configurations distinguish a first-site operator from range zero. -/
theorem exists_one_site_not_range_zero (b : Boundary) {d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N) :
    ∃ Q : Op (Fin d) (Fin N), Q ∈ Chain.rangeLE (Fin d) b N 1 ∧
      Q ∉ Chain.rangeLE (Fin d) b N 0 := by
  let x : Fin d := ⟨0, by omega⟩
  let y : Fin d := ⟨1, by omega⟩
  let j : Fin N := ⟨0, hN⟩
  let A : Op (Fin d) (Fin 1) := Matrix.of fun s _ => if s 0 = x then 1 else 0
  have start : j ∈ b.starts N 1 := by cases b <;> simp [Boundary.starts, j]
  refine ⟨Op.embed (Chain.shift j hN) A, Chain.embed_shift_mem_rangeLE hN le_rfl start A, ?_⟩
  intro hz
  have eq := range_zero_diagonal hz (fun _ => x) (fun _ => y)
  have distinct : y ≠ x := fun h => by
    have he := congrArg Fin.val h
    simp [x, y] at he
  simp [Op.embed_apply, A, distinct] at eq

theorem zero_interaction_range (zeroH : ∀ N (hN : N ∈ H.sizes), H.hamiltonian N hN = 0) :
    IsInteractionRange H 0 :=
  ⟨⟨0, fun N hN _ => (zeroH N hN) ▸ Submodule.zero_mem _⟩, fun _ _ => Nat.zero_le _⟩

/-- The zero Hamiltonian has intrinsic range zero and a conserved first-site operator at every size. -/
theorem zero_fails (hd : 2 ≤ H.dim) (unbounded : ∀ B : ℕ, ∃ N ∈ H.sizes, B ≤ N)
    (zeroH : ∀ N (hN : N ∈ H.sizes), H.hamiltonian N hN = 0) :
    ¬ (criterion b).property H := by
  apply not_of_cofinal_charges (zero_interaction_range zeroH) (by decide : 0 < 1)
  intro B
  obtain ⟨N, hN, large⟩ := unbounded B
  obtain ⟨Q, hQ, above⟩ := exists_one_site_not_range_zero b hd (H.positive N hN)
  exact ⟨N, hN, large, Q, ⟨hQ, (zeroH N hN) ▸ Commute.zero_left Q⟩, above⟩

end Lean4QIntegrability.NoHigherLocalCharges
