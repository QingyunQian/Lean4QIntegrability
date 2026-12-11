module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Endpoint
public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.LocalCoordinates
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp

/-! A basis adapted to the identity and traceless decomposition at a site. Its
identity coordinate is the normalized trace, also when the other coordinates
are taken in an arbitrary basis of the traceless subspace. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

open Module

namespace LocalCoordinates

abbrev StrictIndex (d : ℕ) := Fin (Module.finrank ℂ (Traceless d))

abbrev Letter (d : ℕ) := Unit ⊕ StrictIndex d

noncomputable def strictBasis (d : ℕ) : Basis (StrictIndex d) ℂ (Traceless d) :=
  Module.finBasis ℂ (Traceless d)

/-- The coefficient of the scalar part of a matrix. -/
noncomputable def scalarPart {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : ℂ := X.trace / d

private theorem trace_scalar {d : ℕ} (hd : 0 < d) (X : Matrix (Fin d) (Fin d) ℂ) :
    (scalarPart X • (1 : Matrix (Fin d) (Fin d) ℂ)).trace = X.trace := by
  have nz : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [scalarPart, Matrix.trace_smul, Matrix.trace_one, nz]

noncomputable def scalarTracelessEquiv {d : ℕ} (hd : 0 < d) :
    (ℂ × Traceless d) ≃ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun p := p.1 • 1 + p.2.val
  invFun X := (scalarPart X, ⟨X - scalarPart X • 1, by
    change (X - scalarPart X • 1).trace = 0
    rw [Matrix.trace_sub, trace_scalar hd, sub_self]⟩)
  left_inv p := by
    have nz : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h : p.2.val.trace = 0 := p.2.property
    have scalar : scalarPart (p.1 • (1 : Matrix (Fin d) (Fin d) ℂ) + p.2.val) = p.1 := by
      simp [scalarPart, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, h, nz]
    exact Prod.ext scalar (Subtype.ext (by simp [scalar]))
  right_inv X := by
    change scalarPart X • 1 + (X - scalarPart X • 1) = X
    exact add_sub_cancel _ _
  map_add' X Y := by simp [add_smul]; abel
  map_smul' c X := by simp [smul_add, smul_smul]

noncomputable def siteBasis {d : ℕ} (hd : 0 < d) :
    Basis (Letter d) ℂ (Matrix (Fin d) (Fin d) ℂ) :=
  ((Basis.singleton Unit ℂ).prod (strictBasis d)).map (scalarTracelessEquiv hd)

@[simp] theorem siteBasis_unit {d : ℕ} (hd : 0 < d) :
    siteBasis hd (.inl ()) = 1 := by
  simp [siteBasis, Basis.map_apply, scalarTracelessEquiv]

@[simp] theorem siteBasis_strict {d : ℕ} (hd : 0 < d) (a : StrictIndex d) :
    siteBasis hd (.inr a) = (strictBasis d a).val := by
  simp [siteBasis, Basis.map_apply, scalarTracelessEquiv]

@[simp] theorem scalarPart_siteBasis {d : ℕ} (hd : 0 < d) (X : Matrix (Fin d) (Fin d) ℂ) :
    (siteBasis hd).repr X (.inl ()) = scalarPart X := by
  simp [siteBasis, Basis.map_repr, Basis.prod_repr_inl, scalarTracelessEquiv]

/-- Dual basis matrix for the bilinear pairing `trace (A * X)`. -/
noncomputable def dualMatrix {α : Type*} {d : ℕ} (b : Basis α ℂ (Matrix (Fin d) (Fin d) ℂ))
    (a : α) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => b.repr (Matrix.single j i 1) a

theorem coeff_eq_trace {α : Type*} {d N : ℕ} (b : Basis α ℂ (Matrix (Fin d) (Fin d) ℂ))
    (w : Fin N → α) (Q : Op (Fin d) (Fin N)) :
    coeff b w Q = ((Op.tensor fun i => dualMatrix b (w i)) * Q).trace := by
  change (∑ s : Fin N → Fin d, ∑ t : Fin N → Fin d,
    Q s t * ∏ i, b.repr (Matrix.single (s i) (t i) 1) (w i)) = _
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Op.tensor_apply, dualMatrix,
    mul_comm]

@[simp] theorem dualMatrix_unit {d : ℕ} (hd : 0 < d) :
    dualMatrix (siteBasis hd) (.inl ()) = (d : ℂ)⁻¹ • 1 := by
  ext i j
  by_cases eq : i = j
  · subst j
    simp [dualMatrix, scalarPart, Matrix.trace_single_eq_same]
  · simp [dualMatrix, scalarPart, Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm eq), eq]


/-- A scalar factor on either side makes a tensor product one-local. -/
private theorem twoSite_scalar {d : ℕ} (X : Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (i : Fin 2) (c : ℂ) (scalar : X i = c • 1) :
    Op.tensor X ∈ Chain.rangeLE (Fin d) .periodic 2 1 := by
  let j := Fin.rev i
  have eq : Op.tensor X = c • Op.site (X j) j := by
    ext s t
    fin_cases i
    · change X 0 = c • 1 at scalar
      simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, j, scalar, mul_assoc]
    · change X 1 = c • 1 at scalar
      simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, j, scalar, mul_left_comm]
  rw [eq]
  exact Submodule.smul_mem _ _ (
    Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.site_mem_rangeLE_one _ _ _)

/-- The Hilbert–Schmidt definition of the strict interaction forces every
two-site coefficient containing the identity label to vanish. -/
theorem strict_coeff_unit {d : ℕ} (hd : 0 < d) {h u : Op (Fin d) (Fin 2)}
    (strict : HokkyoNonintegrability.IsStrictPart h u) (w : Fin 2 → Letter d)
    (i : Fin 2) (unit : w i = .inl ()) : coeff (siteBasis hd) w u = 0 := by
  let D := fun j => dualMatrix (siteBasis hd) (w j)
  have scalar : (D i).conjTranspose = (star (d : ℂ)⁻¹) • 1 := by
    simp [D, unit]
  have low : (Op.tensor D).conjTranspose ∈ Chain.rangeLE (Fin d) .periodic 2 1 := by
    rw [Op.tensor_conjTranspose]
    exact twoSite_scalar _ i _ scalar
  have orth := strict.2 _ low
  rw [HokkyoNonintegrability.Orthogonal, Matrix.conjTranspose_conjTranspose] at orth
  exact (coeff_eq_trace _ _ _).trans orth


end LocalCoordinates
end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
