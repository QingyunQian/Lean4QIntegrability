module

public import Lean4QIntegrability.Core.Blockade.WordOccupation

/-! # A separating set of one-site probes for blockade chains

Commuting with the occupations forces diagonality. Commuting also
with the flips identifies each diagonal entry with the vacuum entry,
since clearing occupied sites one at a time preserves legality. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix

variable {L : ℕ} {b : Boundary}

private theorem diagonal_of_occupations {Q : Phys b L}
    (occ : ∀ j, Commute (occupation b j) Q) : Q = diagonal (fun x => Q x x) := by
  ext x y
  rw [diagonal_apply]
  split
  · exact congrArg (Q x) (by symm; assumption)
  rename_i ne
  obtain ⟨j, diff⟩ : ∃ j, x.val j ≠ y.val j := not_forall.mp fun same =>
    ne (Subtype.ext (funext same))
  have eq := congrArg (fun A => A x y) (occ j).eq
  simp only [occupation, diagonal_mul, mul_diagonal] at eq
  by_contra nz
  rw [mul_comm (Q x y)] at eq
  have h := mul_right_cancel₀ nz eq
  exact diff (Fin.ext (by exact_mod_cast h))

private theorem invariant_clear {d : Basis b L → ℂ}
    (inv : ∀ j, Commute (flip b j) (diagonal d)) (x : Basis b L) (s : Finset (Fin L)) :
    d (eraseSites x s) = d x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [← eraseSites_insert, ← ih]
    let y := eraseSites x s
    by_cases zero : y.val i = 0
    · have same : eraseSites y {i} = y := by
        apply Subtype.ext
        funext j
        by_cases eq : j = i
        · subst j
          simp [zero]
        simp [eq]
      exact congrArg d same
    have changeAt : ChangesAt i y (eraseSites y {i}) := by
      refine ⟨fun j ne => ?_, ?_⟩
      · simp [ne.symm]
      simpa using zero
    have eq := congrArg (fun A => A y (eraseSites y {i})) (inv i).eq
    simpa only [mul_diagonal, diagonal_mul, flip_entry, ite_eq_left changeAt,
      one_mul, mul_one] using eq

/-- Occupations and flips have only scalar common commutants. This also
covers free ends and the chain of length zero. -/
theorem scalar_of_commute_flip_occupation {Q : Phys b L}
    (flips : ∀ j, Commute (flip b j) Q) (occ : ∀ j, Commute (occupation b j) Q) :
    ∃ z : ℂ, Q = z • (1 : Phys b L) := by
  let d := fun x => Q x x
  let vacuum : Basis b L := ⟨fun _ => 0, fun _ _ => Or.inl rfl⟩
  have diag : Q = diagonal d := diagonal_of_occupations occ
  have fixed : ∀ j, Commute (flip b j) (diagonal d) := by rw [← diag]; exact flips
  have constant (x : Basis b L) : d x = d vacuum := by
    have clear : eraseSites x Finset.univ = vacuum := by
      apply Subtype.ext
      funext j
      simp [vacuum]
    exact (invariant_clear fixed x Finset.univ).symm.trans (congrArg d clear)
  refine ⟨d vacuum, diag.trans ?_⟩
  ext x y
  rw [diagonal_apply, Matrix.smul_apply, Matrix.one_apply, constant x]
  split <;> simp

/-- Compression of a one-site matrix placed at `j`. -/
def siteProbe (A : Op (Fin 2) (Fin 1)) (j : Fin L) : Phys .periodic L :=
  compress .periodic L (Op.embed (Chain.shift j j.pos) A)

theorem scalar_of_commute_siteProbe {Q : Phys .periodic L}
    (comm : ∀ A j, Commute (siteProbe A j) Q) : ∃ z : ℂ, Q = z • (1 : Phys .periodic L) := by
  apply scalar_of_commute_flip_occupation (fun j => comm singleX j)
  intro j
  rw [← compress_embed_occupation]
  exact comm _ _

end
end Lean4QIntegrability.Blockade
