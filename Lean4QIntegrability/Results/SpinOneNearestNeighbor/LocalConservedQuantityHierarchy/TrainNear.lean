module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainCompatible
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainUnitary
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FunProp

/-!
# Local tests for polynomial rows

For each pair of spectral parameters it suffices to verify the braid
on a neighborhood of the origin on their common ray. The intertwiner
may be rational. The transfer commutator is a polynomial, hence the
conclusion holds globally. The scalar unitarity test is local too.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Polynomial Filter Topology

def LocalBraid (P : Gate) : Prop := ∀ u v : ℂ,
  ∀ᶠ z in 𝓝 (0 : ℂ), ∃ E : Bond, (fuse E).det ≠ 0 ∧
    Braid E (specialize P (z * u)) (specialize P (z * v))

theorem equal_near (p q : Poly) (h : ∀ᶠ z in 𝓝 (0 : ℂ), eval z p = eval z q) : p = q :=
  eq_of_infinite_eval_eq _ _ (infinite_of_mem_nhds 0 h)

theorem joint_near (P : Gate) (braid : LocalBraid P) (m : ℕ) (u v : ℂ) :
    Commute (value P m u) (value P m v) := by
  have same : ray P m u * ray P m v = ray P m v * ray P m u := by
    apply Matrix.ext
    intro s t
    apply equal_near
    filter_upwards [braid u v] with z hz
    obtain ⟨E,nz,eq⟩ := hz
    have comm := smul_right_injective _ nz (from_braid eq (m + 1))
    have e := congrArg (fun A : Endo (m + 1) => A s t) comm
    rw [← value_eq, ← value_eq, ← eval_ray, ← eval_ray] at e
    simpa [Matrix.mul_apply, Polynomial.eval_finsetSum] using e
  have eq := congrArg (fun A => Matrix.map A (evalRingHom (1 : ℂ))) same
  unfold Commute SemiconjBy
  simpa only [Matrix.map_mul, eval_ray, one_mul] using eq

theorem scalar_near (A : Gate) (h : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ d : ℂ, specialize A z = d • (1 : Bond)) :
    ScalarSeries (series A) := by
  let i : Config 2 := fun _ => 0
  let p := A i i
  have eq (s t : Config 2) : A s t = p * C ((1 : Bond) s t) := by
    apply equal_near
    filter_upwards [h] with z hz
    obtain ⟨d,ed⟩ := hz
    change (specialize A z) s t = _
    rw [ed, Matrix.smul_apply, smul_eq_mul, eval_mul, eval_C]
    change _ = specialize A z i i * _
    rw [ed, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  intro k
  refine ⟨p.coeff k, ?_⟩
  ext s t
  rw [series, PowerSeries.coeff_mk, Matrix.map_apply, eq s t, coeff_mul_C,
    Matrix.smul_apply, smul_eq_mul]

theorem unit_near (P : Gate)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ d : ℂ, specialize P z * (specialize P (-star z)).conjTranspose = d • (1 : Bond)) :
    Unitary (series P) (series (dot P)) := by
  apply unit_of_product
  rw [← reversed_series, ← series_mul]
  apply scalar_near
  filter_upwards [h] with z hz
  have e : specialize (P * reversed P) z = specialize P z * specialize (reversed P) z :=
    Matrix.map_mul
  rw [e, reversed_eval]
  exact hz

theorem compatible_near {P : Gate} (r : regular P) (braid : LocalBraid P)
    (u : Unitary (series P) (series (dot P))) : Compatible P := by
  have joint {m j k : ℕ} (hj : j + 2 ≤ m + 1) (hk : k + 2 ≤ m + 1) :
      Commute (localTerm P m j) (localTerm P m k) := by
    apply commute_total r _ _ j hj
    intro i
    symm
    apply commute_total r _ _ k hk
    intro l
    apply eval_commute _ _ l
    intro y
    exact (eval_commute _ (fun z => joint_near P braid m z y) i).symm
  refine ⟨fun a b => joint a b, ?_⟩
  intro m j k hj hk
  obtain ⟨a,b,e⟩ := star_local r u hk
  rw [e]
  exact ((joint hj hk).smul_right a).add_right ((Commute.one_right _).smul_right b)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
