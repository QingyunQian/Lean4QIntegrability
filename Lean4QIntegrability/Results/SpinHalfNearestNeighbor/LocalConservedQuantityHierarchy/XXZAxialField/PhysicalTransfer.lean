module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.AxisHamiltonian
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.Hamiltonian
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.EndpointHamiltonian
public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Uniaxial

/-! The transfer matrix in the physical coordinates of any registered XXZ axial-field
model. A single on-site unitary aligns its simple axis, independently of chain
length and spectral parameter. The negative endpoint uses its regular additive chart. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open Lean4QIntegrability.SpinHalfNearestNeighbor
open NoHigherLocalCharges.IsingMixed (spin conj)
open XXX (Spin Aux)

/-- Choice of regular six-vertex parameter for a nonisotropic exchange. -/
inductive SpectralChart where
  | multiplicative (q : ℂ)
  | negativeEndpoint

namespace SpectralChart

/-- The selected chart realizes the two real principal exchange values. -/
def Compatible (J K : ℝ) : SpectralChart → Prop
  | .multiplicative q => q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ 2 * q * (K : ℂ) = (q ^ 2 + 1) * (J : ℂ)
  | .negativeEndpoint => K = -J

/-- The actual ordered six-vertex row in principal coordinates. -/
noncomputable def operator : SpectralChart → (N : ℕ) → ℂ → Op Spin (Fin N)
  | .multiplicative q => transfer q
  | .negativeEndpoint => NegativeEndpoint.transfer

private theorem commutes (chart : SpectralChart) (N : ℕ) (u v : ℂ) :
    Commute (chart.operator N u) (chart.operator N v) := by
  cases chart with
  | multiplicative q => exact transfer_commute q N u v
  | negativeEndpoint => exact NegativeEndpoint.transfer_commute N u v

private theorem commutes_hamiltonian {J K : ℝ} (b : ℝ) (chart : SpectralChart)
    (compatible : Compatible J K chart) {N : ℕ} (hN : 2 ≤ N) (z : ℂ) :
    Commute (hamiltonian .periodic (axisParameters J K b) N) (chart.operator N z) := by
  cases chart with
  | multiplicative q =>
    rcases compatible with ⟨nz, reg, eq⟩
    exact hamiltonian_commute_transfer hN _ J K rfl rfl rfl q z nz reg eq
  | negativeEndpoint =>
    change K = -J at compatible
    subst K
    exact NegativeEndpoint.hamiltonian_commute_transfer hN _ J rfl rfl rfl z

end SpectralChart

/-- Principal-axis data and a unitary spin change of basis for the original Hamiltonian. -/
structure PhysicalFrame (p : Parameters) where
  planar : ℝ
  axial : ℝ
  fieldStrength : ℝ
  direction : Fin 3 → ℝ
  planar_ne_zero : planar ≠ 0
  axial_ne_zero : axial ≠ 0
  distinct : planar ≠ axial
  direction_unit : dotProduct direction direction = 1
  exchange_shape : p.J = axialMatrix planar axial direction
  field_shape : ∀ i, p.b i = fieldStrength * direction i
  rotation : Aux
  hermitian : rotation.IsHermitian
  involution : rotation * rotation = 1
  aligns : rotation * spin direction * rotation = Pauli.Z.matrix
  chart : SpectralChart
  compatible : chart.Compatible planar axial

/-- The model's registered predicate provides a single frame and regular spectral chart
for all lengths. The zero field and opposite principal exchange signs are both allowed. -/
theorem exists_physicalFrame (p : Parameters) (hp : xxzAxialField p) : Nonempty (PhysicalFrame p) := by
  obtain ⟨J, K, u, hJ, hK, distinct, hu, shape⟩ :=
    (uniaxial_iff p).mp ⟨hp.1, hp.2.1, hp.2.2.1⟩
  obtain ⟨b, hb⟩ := (fieldOnSimpleAxis_iff_multiple p hu distinct shape).mp hp.2.2.2
  obtain ⟨S, herm, inv, rot⟩ := exists_axial_unitary u hu
  obtain ⟨chart, comp⟩ : ∃ c : SpectralChart, c.Compatible J K := by
    by_cases endpoint : K = -J
    · exact ⟨.negativeEndpoint, endpoint⟩
    · have positive : K / J ≠ 1 := fun e => distinct (by simpa using ((div_eq_iff hJ).mp e).symm)
      have negative : K / J ≠ -1 := fun e => endpoint (by simpa using (div_eq_iff hJ).mp e)
      obtain ⟨q, nz, reg, matchWeights, _⟩ :=
        exists_commuting_transfer (axisParameters J K b) J K rfl rfl rfl hJ positive negative
      exact ⟨.multiplicative q, nz, reg, matchWeights⟩
  exact ⟨⟨J, K, b, u, hJ, hK, distinct, hu, shape, hb, S, herm, inv, rot, chart, comp⟩⟩

namespace PhysicalFrame

variable {p : Parameters} (f : PhysicalFrame p)

/-- Conjugate a principal-coordinate operator into the physical spin coordinates. -/
noncomputable def transport {N : ℕ} (Q : Op Spin (Fin N)) : Op Spin (Fin N) := conj f.rotation f.rotation Q

/-- The common on-site change of basis is unitary. -/
theorem unitary : f.rotation.conjTranspose * f.rotation = 1 := by rw [f.hermitian.eq, f.involution]

/-- The uniform change of coordinates commutes with the adjoint. -/
theorem transport_adjoint {N : ℕ} (Q : Op Spin (Fin N)) :
    (f.transport Q).conjTranspose = f.transport Q.conjTranspose := by
  simp only [transport, NoHigherLocalCharges.IsingMixed.conj, Matrix.conjTranspose_mul,
    Op.tensor_conjTranspose, f.hermitian.eq, Matrix.mul_assoc]

/-- The spin basis change preserves every range space in both directions. -/
theorem transport_mem_range_iff {bc : Boundary} {N k : ℕ} (Q : Op Spin (Fin N)) :
    f.transport Q ∈ Chain.rangeLE Spin bc N k ↔ Q ∈ Chain.rangeLE Spin bc N k := by
  refine ⟨fun h => ?_, NoHigherLocalCharges.IsingMixed.conj_mem_rangeLE f.involution⟩
  simpa only [transport, NoHigherLocalCharges.IsingMixed.conj_conj f.involution] using
    NoHigherLocalCharges.IsingMixed.conj_mem_rangeLE f.involution h

/-- The transported principal-coordinate Hamiltonian is the original physical operator. -/
theorem transport_hamiltonian (bc : Boundary) (N : ℕ) :
    f.transport (hamiltonian bc (axisParameters f.planar f.axial f.fieldStrength) N) =
      hamiltonian bc p N := by
  rw [← hamiltonian_in_axial_frame p f.planar f.axial f.fieldStrength f.direction f.exchange_shape
    f.field_shape f.rotation f.involution f.aligns bc N]
  exact NoHigherLocalCharges.IsingMixed.conj_conj f.involution _

end PhysicalFrame

/-- Periodic six-vertex transfer in the actual spin coordinates of a registered model. -/
noncomputable def physicalTransfer (p : Parameters) (hp : xxzAxialField p) (N : ℕ) (z : ℂ) : Op Spin (Fin N) :=
  let f := Classical.choice (exists_physicalFrame p hp)
  f.transport (f.chart.operator N z)

/-- The real model's finite transfer family commutes at every spectral pair. -/
theorem physicalTransfer_commute (p : Parameters) (hp : xxzAxialField p) (N : ℕ) (u v : ℂ) :
    Commute (physicalTransfer p hp N u) (physicalTransfer p hp N v) := by
  let f := Classical.choice (exists_physicalFrame p hp)
  exact NoHigherLocalCharges.IsingMixed.commute_conj f.involution (f.chart.commutes N u v)

/-- For every registered XXZ axial-field parameter, all its physical transfers commute
with the actual finite Hamiltonian, in the original coordinates and at every allowed length. -/
theorem physicalTransfer_hamiltonian_commute (p : Parameters) (hp : xxzAxialField p) {N : ℕ} (hN : 2 ≤ N) (z : ℂ) :
    Commute (hamiltonian .periodic p N) (physicalTransfer p hp N z) := by
  let f := Classical.choice (exists_physicalFrame p hp)
  rw [← f.transport_hamiltonian .periodic N]
  exact NoHigherLocalCharges.IsingMixed.commute_conj f.involution
    (f.chart.commutes_hamiltonian f.fieldStrength f.compatible hN z)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
