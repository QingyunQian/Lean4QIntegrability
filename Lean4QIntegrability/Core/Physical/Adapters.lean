module

public import Lean4QIntegrability.Core.Blockade.Locality
public import Lean4QIntegrability.Core.Physical.Family

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

variable {b : Boundary}

namespace ChainFamily

/-- Regard each complete tensor product as its own physical space. -/
def toPhysical (H : ChainFamily b) : PhysicalChainFamily b where
  dim := H.dim
  sizes := H.sizes
  positive := H.positive
  labels := fun _ _ => .full
  J := fun L _ => (1 : Op (Fin H.dim) (Fin L))
  isometry := by
    intro L _
    have h : (1 : Op (Fin H.dim) (Fin L)).conjTranspose * (1 : Op (Fin H.dim) (Fin L)) =
        (1 : Op (Fin H.dim) (Fin L)) := by simp
    exact h
  hamiltonian := H.hamiltonian

variable (H : ChainFamily b) (L : ℕ) (hL : L ∈ H.sizes)

@[simp] theorem toPhysical_hamiltonian :
    H.toPhysical.hamiltonian L hL = H.hamiltonian L hL := rfl

@[simp] theorem toPhysical_compress (A : Op (Fin H.dim) (Fin L)) :
    H.toPhysical.compress L hL A = A :=
  Physical.compress_id A

@[simp] theorem toPhysical_localSpace (k : ℕ) :
    H.toPhysical.localSpace L hL k = Chain.rangeLE (Fin H.dim) b L k := by
  ext Q
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact (congrArg (fun X => X ∈ Chain.rangeLE (Fin H.dim) b L k)
      (toPhysical_compress H L hL A)).mpr hA
  · exact fun hQ => ⟨Q, hQ, toPhysical_compress H L hL Q⟩

end ChainFamily

namespace BlockadeFamily

/-- Use the legal configurations themselves as physical basis labels. -/
def toPhysical (H : BlockadeFamily b) : PhysicalChainFamily b where
  dim := 2
  sizes := H.sizes
  positive := H.positive
  labels := fun L _ => .selected (@Blockade.Legal b L) inferInstance
  J := fun L _ => Blockade.inclusion b L
  isometry := fun _ _ => Blockade.inclusion_isometry
  hamiltonian := H.hamiltonian

variable (H : BlockadeFamily b) (L : ℕ) (hL : L ∈ H.sizes)

@[simp] theorem toPhysical_hamiltonian :
    H.toPhysical.hamiltonian L hL = H.hamiltonian L hL := rfl

@[simp] theorem toPhysical_compress (A : Op (Fin 2) (Fin L)) :
    H.toPhysical.compress L hL A = Blockade.compress b L A :=
  (Blockade.compress_eq A).symm

@[simp] theorem toPhysical_localSpace (k : ℕ) :
    H.toPhysical.localSpace L hL k = Blockade.localSpace b L k := by
  ext Q
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, hA, (toPhysical_compress H L hL A).symm⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, hA, toPhysical_compress H L hL A⟩

end BlockadeFamily

end
end Lean4QIntegrability
