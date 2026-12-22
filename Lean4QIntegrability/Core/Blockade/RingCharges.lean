module

public import Lean4QIntegrability.Core.Blockade.RingVariance
public import Lean4QIntegrability.Core.Blockade.RingQuasilocal
public import Lean4QIntegrability.Core.Blockade.RingCombination

/-! # Thermodynamic independence from finite exact ranges -/

@[expose] public section

namespace Lean4QIntegrability.BlockadeFamily
noncomputable section

open Blockade Filter Physical Topology

variable {H : BlockadeFamily .periodic} {X : H.toPhysical.OperatorFamily}

/-- The allowed lengths can omit arbitrarily many rings. -/
theorem EventuallyRingSum.ql (hx : H.EventuallyRingSum X) : H.toPhysical.QL X := by
  obtain ⟨k, D, valid⟩ := hx
  obtain ⟨B, beyond⟩ := (H.toPhysical.eventually_length_iff _).mp valid
  exact H.ql_of_ringSum X D ⟨B, fun L hL _ large => (beyond L hL large).choose_spec⟩

/-- For a fixed Hermitian sum, positivity along an unbounded family is
equivalent to the absence of a scalar identity at all large lengths. -/
theorem EventuallyRingSum.positiveVariance_iff (hx : H.EventuallyRingSum X)
    (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L) (herm : ∀ L hL, (X L hL).IsHermitian) :
    H.toPhysical.PositiveVariance X ↔
      ∀ᶠ L in H.toPhysical.lengthFilter, ∀ z : ℂ,
        X L.val L.property ≠ z • 1 := by
  obtain ⟨k, D, valid⟩ := hx
  let : H.toPhysical.lengthFilter.NeBot := H.toPhysical.lengthFilter_neBot unbounded
  have grow : Tendsto (fun L : H.toPhysical.sizes => L.val)
      H.toPhysical.lengthFilter atTop := tendsto_comap
  obtain ⟨c, _, lim, test⟩ := exists_ringVariance D
  have var : Tendsto (H.toPhysical.variancePerSite X) H.toPhysical.lengthFilter (𝓝 c) := by
    refine (lim.comp grow).congr' ?_
    filter_upwards [valid] with L h
    obtain ⟨fit, eq⟩ := h
    rw [H.toPhysical.variancePerSite_eq_hsSquared X L (herm _ _), eq]
    exact dite_eq_left fit
  have yes : H.toPhysical.PositiveVariance X ↔ 0 < c := by
    refine ⟨?_, fun pos => ⟨c, pos, var⟩⟩
    rintro ⟨v, pos, limit⟩
    rwa [tendsto_nhds_unique var limit]
  rw [yes]
  have large := grow.eventually (eventually_ge_atTop (2 * k + 1))
  constructor
  · intro pos
    filter_upwards [valid, large] with L h hl
    obtain ⟨_, eq⟩ := h
    rw [eq]
    exact not_exists.mp ((test _ hl).mp pos)
  intro nonScalar
  obtain ⟨L, ⟨fit, eq⟩, hl, ne⟩ := (valid.and (large.and nonScalar)).exists
  rw [eq] at ne
  exact (test _ hl).mpr (not_exists.mpr ne)

variable {n : ℕ}

/-- An increasing list of positive exact ranges rules out every nonzero
real scalar combination. The fixed densities turn that finite statement
into strict thermodynamic independence. -/
theorem independent_of_exact_ringSums
    (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L)
    {Q : Fin n → H.toPhysical.OperatorFamily}
    (fixed : ∀ a, H.EventuallyRingSum (Q a))
    (herm : ∀ a L hL, (Q a L hL).IsHermitian)
    {R : Fin n → ℕ} (strict : StrictMono R)
    (ranges : ∀ a, ∀ᶠ L in H.toPhysical.lengthFilter,
      (H.toPhysical.locality L.val L.property).ExactRange (Q a L.val L.property) (R a)) :
    H.toPhysical.Independent Q := by
  intro v hv
  refine ((EventuallyRingSum.realCombination fixed v).positiveVariance_iff
    unbounded (PhysicalChainFamily.realCombination_hermitian herm v)).mpr ?_
  exact PhysicalChainFamily.eventually_realCombination_ne_scalar strict ranges hv

/-- A countable family of fixed sums with strictly increasing eventual ranges
gives a finite commuting group of each prescribed size. Each pair may start
commuting at a different length. -/
theorem charges_of_exact_ringSums
    (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L)
    (Q : ℕ → H.toPhysical.OperatorFamily)
    (first : Q 0 = H.toPhysical.hamiltonian)
    (fixed : ∀ a, H.EventuallyRingSum (Q a))
    (herm : ∀ a L hL, (Q a L hL).IsHermitian)
    {R : ℕ → ℕ} (strict : StrictMono R)
    (ranges : ∀ a, ∀ᶠ L in H.toPhysical.lengthFilter,
      (H.toPhysical.locality L.val L.property).ExactRange (Q a L.val L.property) (R a))
    (pair : ∀ a b, ∀ᶠ L in H.toPhysical.lengthFilter,
      Commute (Q a L.val L.property) (Q b L.val L.property))
    (n : ℕ) : H.toPhysical.Charges n := by
  let X := fun a : Fin (n + 1) => Q a.val
  have together : ∀ᶠ L in H.toPhysical.lengthFilter, ∀ a b,
      Commute (X a L.val L.property) (X b L.val L.property) :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => pair a.val b.val
  obtain ⟨B, commute⟩ := (H.toPhysical.eventually_length_iff _).mp together
  refine ⟨X, B, fun a => herm a.val, first, fun a => (fixed a.val).ql, commute, ?_⟩
  exact independent_of_exact_ringSums unbounded (fun a => fixed a.val) (fun a => herm a.val)
    (R := fun a : Fin (n + 1) => R a.val) (fun _ _ lt => strict lt) (fun a => ranges a.val)

end
end Lean4QIntegrability.BlockadeFamily
