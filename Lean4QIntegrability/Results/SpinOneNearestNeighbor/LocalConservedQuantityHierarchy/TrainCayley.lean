module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainNear
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainInverse
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Cayley parameter law

The same identity covers multiplicative spectral parameters, the
two-color hyperbolic parametrization and the fusion conic. It remains
valid when the curvature vanishes.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Polynomial Filter Topology

def join (k a b : ℂ) := (a + b) / (1 + k * a * b)

def Law (P : Gate) (k : ℂ) (good : ℂ → Prop) : Prop :=
  ∀ x y, good x → good y → good (join k x y) → 1 + k * x * y ≠ 0 →
    Braid (specialize P x) (specialize P (join k x y)) (specialize P y)

variable {P : Gate} {k : ℂ} {good : ℂ → Prop}

theorem regular_of_value (r : specialize P 0 = 1) : regular P := by
  unfold regular
  ext s t
  have e := congrFun (congrFun r s) t
  simpa [series, specialize, Polynomial.coeff_zero_eq_eval_zero] using e

private theorem near {f : ℂ → ℂ} (hf : ContinuousAt f 0) (e : f 0 = 0) :
    Tendsto f (𝓝 0) (𝓝 0) := by
  simpa only [e] using hf.tendsto

theorem Law.localBraid (b : Law P k good) (r : specialize P 0 = 1)
    (g : ∀ᶠ z in 𝓝 (0 : ℂ), good z) : LocalBraid P := by
  intro u v
  let f := fun z : ℂ => join k (z * u) (-(z * v))
  have hf : ContinuousAt f 0 := by unfold f join; fun_prop (disch := simp)
  have zf : f 0 = 0 := by simp [f, join]
  have dn : ∀ᶠ z in 𝓝 (0 : ℂ), eval (f z) (detPoly P) ≠ 0 := by
    have e : ContinuousAt (fun z => eval (f z) (detPoly P)) 0 :=
      (detPoly P).continuous.continuousAt.comp hf
    exact e.eventually_ne (by rw [zf, eval_det, r, fuse_one, Matrix.det_one]; exact one_ne_zero)
  have dn₁ : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + k * (z * u) * (-(z * v)) ≠ 0 :=
    (show ContinuousAt (fun z : ℂ => 1 + k * (z * u) * (-(z * v))) 0 by
      fun_prop).eventually_ne (by simp)
  have dn₂ : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + k * f z * (z * v) ≠ 0 :=
    (show ContinuousAt (fun z : ℂ => 1 + k * f z * (z * v)) 0 by
      fun_prop).eventually_ne (by simp)
  have g₁ := (near (f := fun z => z * u) (by fun_prop) (by simp)).eventually g
  have g₂ := (near (f := fun z => z * v) (by fun_prop) (by simp)).eventually g
  filter_upwards [dn, dn₁, dn₂, g₁, g₂, (near hf zf).eventually g] with z nz d₁ d₂ gu gv gf
  rw [eval_det] at nz
  have eq : join k (f z) (z * v) = z * u := by
    rw [join, div_eq_iff d₂]
    have cf : f z * (1 + k * (z * u) * (-(z * v))) = z * u + -(z * v) :=
      div_mul_cancel₀ _ d₁
    linear_combination cf
  refine ⟨specialize P (f z), nz, ?_⟩
  rw [← eq]
  exact b (f z) (z * v) gf gv (by rwa [eq]) d₂

theorem Law.unitary (b : Law P k good) (r : specialize P 0 = 1)
    (g : ∀ᶠ z in 𝓝 (0 : ℂ), good z)
    (a : ∀ᶠ z in 𝓝 (0 : ℂ), (specialize P (-star z)).conjTranspose = specialize P (-z)) :
    Unitary (series P) (series (dot P)) := by
  apply unit_near
  have d : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + k * z * (-z) ≠ 0 :=
    (show ContinuousAt (fun z : ℂ => 1 + k * z * (-z)) 0 by fun_prop).eventually_ne (by simp)
  have neg := near (f := fun z => -z) (by fun_prop) (by simp)
  have g₀ := g.self_of_nhds
  filter_upwards [g, neg.eventually g, a, d, neg.eventually d] with z gz gn adj dz dn
  rw [adj]
  apply scalar_inverse
  · have e : join k z (-z) = 0 := by simp [join]
    simpa only [e, r] using b z (-z) gz gn (by rwa [e]) dz
  · have e : join k (-z) z = 0 := by simp [join]
    simpa only [e, r] using b (-z) z gn gz (by rwa [e]) (by simpa only [neg_neg] using dn)

theorem Law.compatible (b : Law P k good) (r : specialize P 0 = 1)
    (g : ∀ᶠ z in 𝓝 (0 : ℂ), good z)
    (a : ∀ᶠ z in 𝓝 (0 : ℂ), (specialize P (-star z)).conjTranspose = specialize P (-z)) :
    Compatible P :=
  compatible_near (regular_of_value r) (b.localBraid r g) (b.unitary r g a)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
