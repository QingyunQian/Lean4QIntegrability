import Lean4QIntegrability.Criteria.CompressedLocalConservedQuantityHierarchy.Basic

open Lean4QIntegrability Lean4QIntegrability.CompressedLocalConservedQuantityHierarchy

namespace ReviewChecks

theorem selectionIsometry {L : ℕ} (p : (Fin L → Fin 2) → Prop) :
    let J : Matrix (Fin L → Fin 2) {x // p x} ℂ :=
      (1 : Op (Fin 2) (Fin L)).submatrix id Subtype.val
    J.conjTranspose * J = 1 := by
  intro J
  ext x y
  simp [J, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, Subtype.val_inj]

/-- Keep only the all-zero state. The ambient dimension is still two per site. -/
noncomputable def vacuum : PhysicalChainFamily .periodic where
  dim := 2
  sizes := {L | 0 < L}
  positive _ h := h
  labels L _ := .selected (fun x : Fin L → Fin 2 => x = fun _ => 0) inferInstance
  J L _ := (1 : Op (Fin 2) (Fin L)).submatrix id Subtype.val
  isometry L _ := selectionIsometry (fun x : Fin L → Fin 2 => x = fun _ => 0)
  hamiltonian _ _ := 0

theorem vacuumRange : Locality.IsInteractionRange vacuum.sizes vacuum.withinRange 0 :=
  ⟨⟨0, fun _ _ _ => Submodule.zero_mem _⟩, fun _ _ => Nat.zero_le _⟩

theorem vacuumScope : vacuum.LocalChargeScope :=
  ⟨le_rfl, fun m => ⟨m + 1, Nat.zero_lt_succ m, Nat.le_succ m⟩,
   fun _ _ => ⟨⟨fun _ => (0 : Fin 2), rfl⟩⟩, fun _ _ => Matrix.isHermitian_zero, 0, vacuumRange.1⟩

noncomputable def singleton : PhysicalChainFamily .periodic :=
  ChainFamily.toPhysical {
    dim := 2
    sizes := {1}
    positive := fun L h => by change L = 1 at h; omega
    hamiltonian := fun _ _ => 0
  }

/-- The ordinary computational basis with a scalar Hamiltonian at every positive length. -/
noncomputable def scalarChain (z : ℂ) : ChainFamily .periodic where
  dim := 2
  sizes := {L | 0 < L}
  positive _ h := h
  hamiltonian _ _ := z • 1

theorem scalarRange (z : ℂ) :
    Locality.IsInteractionRange (scalarChain z).toPhysical.sizes
      (scalarChain z).toPhysical.withinRange 0 :=
  ⟨⟨0, fun L hL _ => Submodule.smul_mem _ z
    ((scalarChain z).toPhysical.one_mem_localSpace L hL 0)⟩, fun _ _ => Nat.zero_le _⟩

theorem imaginaryNotHermitian :
    ¬ ((scalarChain Complex.I).toPhysical.hamiltonian 1 Nat.zero_lt_one).IsHermitian := by
  intro h
  let x : Fin 1 → Fin 2 := fun _ => 0
  have entry := congrArg (fun A : Op (Fin 2) (Fin 1) => (A x x).im)
    (show (Complex.I • (1 : Op (Fin 2) (Fin 1))).conjTranspose = Complex.I • 1 from h)
  norm_num [Matrix.conjTranspose_apply] at entry

/-- At length twelve only the second threshold is met, exactly at equality. -/
def proposal (a : ℕ) : ℕ := if a = 1 then 15 else 2 * (a + 4)

theorem proposalValid :
    ∀ a : ℕ, 1 ≤ a → a + 4 < (a + 1) + 4 ∧ 2 * (a + 4) ≤ proposal a := by
  intro a _
  unfold proposal
  split <;> omega

abbrev Inclusive (B : ℕ → ℕ) (L : ℕ) := {a : ℕ // 1 ≤ a ∧ B a ≤ L}

/-- Record the original quantifiers to compare existential properties after
a change to eligibility at a fixed threshold. -/
def InclusiveProperty (H : PhysicalChainFamily .periodic) : Prop :=
  ∃ r : ℕ, Locality.IsInteractionRange H.sizes H.withinRange r ∧
    ∃ range threshold : ℕ → ℕ,
      r < range 1 ∧
      (∀ a : ℕ, 1 ≤ a → range a < range (a + 1) ∧ 2 * range a ≤ threshold a) ∧
      ∀ L (hL : L ∈ H.sizes),
        ∃ Q : Inclusive threshold L → H.Phys L hL,
          (∀ a, (Q a).IsHermitian ∧
            (H.locality L hL).ExactRange (Q a) (range a.val) ∧
            Commute (H.hamiltonian L hL) (Q a)) ∧
          ∀ a c, Commute (Q a) (Q c)

end ReviewChecks
