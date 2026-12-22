module

public import Lean4QIntegrability.Core.Physical.Compression
public import Lean4QIntegrability.Core.Lattice.Family

@[expose] public section

namespace Lean4QIntegrability

namespace Physical

/-- Names for an orthonormal basis of a physical space. The labels index the columns
of an isometry, which need not be computational basis vectors. The full case keeps
the original matrix indices of an unconstrained chain. Both descriptions keep
the family in `Type`, as required by `Model` and `Criterion`. -/
inductive Labels (d L : ℕ) where
  | full
  | selected (p : (Fin L → Fin d) → Prop) (dec : DecidablePred p)

def Basis {d L : ℕ} : Labels d L → Type
  | .full => Fin L → Fin d
  | .selected p _ => {x : Fin L → Fin d // p x}

instance {d L : ℕ} : (c : Labels d L) → DecidableEq (Basis c)
  | .full => inferInstanceAs (DecidableEq (Fin L → Fin d))
  | .selected p _ => inferInstanceAs (DecidableEq {x : Fin L → Fin d // p x})

instance {d L : ℕ} : (c : Labels d L) → Fintype (Basis c)
  | .full => inferInstanceAs (Fintype (Fin L → Fin d))
  | .selected p hp => by
    letI : DecidablePred p := hp
    exact inferInstanceAs (Fintype {x : Fin L → Fin d // p x})

end Physical

/-- A Hamiltonian on an explicitly embedded physical space at each allowed size.
Nonemptiness of the spaces, unboundedness of sizes and Hermiticity are conditions
that a criterion may impose separately. -/
structure PhysicalChainFamily (b : Boundary) where
  dim : ℕ
  sizes : Set ℕ
  positive : ∀ L ∈ sizes, 0 < L
  labels : (L : ℕ) → L ∈ sizes → Physical.Labels dim L
  J : (L : ℕ) → (h : L ∈ sizes) → Matrix (Fin L → Fin dim) (Physical.Basis (labels L h)) ℂ
  isometry : ∀ L h, (J L h).conjTranspose * J L h = 1
  hamiltonian : (L : ℕ) → (h : L ∈ sizes) →
    Matrix (Physical.Basis (labels L h)) (Physical.Basis (labels L h)) ℂ

namespace PhysicalChainFamily
noncomputable section

variable {b : Boundary} (H : PhysicalChainFamily b) (L : ℕ) (hL : L ∈ H.sizes)

abbrev Basis := Physical.Basis (H.labels L hL)
abbrev Phys := Matrix (H.Basis L hL) (H.Basis L hL) ℂ

def compress : Op (Fin H.dim) (Fin L) →ₗ[ℂ] H.Phys L hL :=
  Physical.compress (H.J L hL)

/-- The image of the entire range-bounded subspace. An ambient representative
need not commute with the physical projector. -/
def localSpace (k : ℕ) : Submodule ℂ (H.Phys L hL) :=
  (Chain.rangeLE (Fin H.dim) b L k).map (H.compress L hL)

theorem localSpace_mono {k r : ℕ} (h : k ≤ r) :
    H.localSpace L hL k ≤ H.localSpace L hL r :=
  Submodule.map_mono (Chain.rangeLE_mono h)

theorem one_mem_localSpace (k : ℕ) : (1 : H.Phys L hL) ∈ H.localSpace L hL k :=
  ⟨1, Chain.one_mem_rangeLE, Physical.compress_one (H.isometry L hL)⟩

end
end PhysicalChainFamily
end Lean4QIntegrability
