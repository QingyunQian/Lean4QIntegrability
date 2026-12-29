module

public import Lean4QIntegrability.Models.RydbergBlockade4.Conditions
public import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.Basic
import Mathlib.Tactic.Ring

/-! Identification of the PXP representative up to the scalar shift in the criterion. -/

namespace Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition

open Lean4QIntegrability.RydbergBlockade4
open Lean4QIntegrability.ConstrainedReshetikhinCondition
open Blockade (Basis)

private def empty6 : Basis .periodic 6 := ⟨![0, 0, 0, 0, 0, 0], by decide⟩
private def single6 : Basis .periodic 6 := ⟨![1, 0, 0, 0, 0, 0], by decide⟩
private def pair6 : Basis .periodic 6 := ⟨![1, 0, 1, 0, 0, 0], by decide⟩

local macro "probe_entry" : tactic => `(tactic| (
  simp [three, densitySum, Chain.translationSum, Boundary.starts, Fin.sum_univ_six, Chain.offset,
    Op.embed_apply, Op.tensor_apply, Fin.forall_fin_succ, Function.comp_def,
    Fin.prod_univ_three, Matrix.smul_apply, Pauli.matrix, P, n, empty6, single6, pair6]
  <;> ring))

private theorem flip_entry (v b c : ℝ) :
    densitySum (show 3 ≤ 6 by decide) (three v b c) single6 empty6 = (b : ℂ) := by
  probe_entry

private theorem vac_entry (v b c : ℝ) :
    densitySum (show 3 ≤ 6 by decide) (three v b c) empty6 empty6 = 6 * (v : ℂ) := by
  probe_entry

private theorem single_entry (v b c : ℝ) :
    densitySum (show 3 ≤ 6 by decide) (three v b c) single6 single6 = 3 * (v : ℂ) + c := by
  probe_entry

private theorem pair_entry (v b c : ℝ) :
    densitySum (show 3 ≤ 6 by decide) (three v b c) pair6 pair6 = (v : ℂ) + 2 * c := by
  probe_entry

private theorem identify (a v b c s : ℝ)
    (hs : densitySum (show 3 ≤ 6 by decide) (three 0 a 0) -
      densitySum (show 3 ≤ 6 by decide) (three v b c) = (s : ℂ) • 1) :
    v = 0 ∧ b = a ∧ c = 0 := by
  have flip := congrArg (fun A : Blockade.Phys .periodic 6 => A single6 empty6) hs
  have diag (x : Basis .periodic 6) : densitySum (show 3 ≤ 6 by decide) (three 0 a 0) x x -
      densitySum (show 3 ≤ 6 by decide) (three v b c) x x = (s : ℂ) := by
    simpa [Matrix.sub_apply, Matrix.smul_apply] using
      congrArg (fun A : Blockade.Phys .periodic 6 => A x x) hs
  have h0 := diag empty6
  have h1 := diag single6
  have h2 := diag pair6
  simp only [Matrix.sub_apply, flip_entry, Matrix.smul_apply, Matrix.one_apply,
    ite_eq_right (show single6 ≠ empty6 by decide), smul_zero, sub_eq_zero] at flip
  simp only [vac_entry, single_entry, pair_entry, Complex.ofReal_zero, mul_zero, add_zero,
    zero_sub] at h0 h1 h2
  have hv : (v : ℂ) = 0 := by
    calc
      _ = -(-(6 * (v : ℂ))) + 2 * (-(3 * (v : ℂ) + c)) - (-(v + 2 * c : ℂ)) := by ring
      _ = 0 := by rw [h0, h1, h2]; ring
  have hc : (c : ℂ) = 0 := by
    calc
      _ = 3 * (v : ℂ) + (-(6 * (v : ℂ))) - (-(3 * (v : ℂ) + c)) := by ring
      _ = 0 := by rw [h0, h1, hv]; ring
  exact ⟨by exact_mod_cast hv, by exact_mod_cast flip.symm, by exact_mod_cast hc⟩

/-- A PXP Hamiltonian has a unique representing density. Six sites fix all three
coefficients, and eight sites rule out the four-site alternative by minimality. -/
public theorem pxp_unique {p : Parameters} (_hp : RydbergBlockade4.pxp p)
    (sum : ∀ L (hL : L ∈ (family p).sizes), (family p).hamiltonian L hL =
      densitySum (show 3 ≤ L by change 6 ≤ L at hL; omega) (three 0 p.a 0))
    {r : ℕ} {q : Density r} (hr : Represents (family p) r q) :
    ∀ goal : (r : ℕ) → Density r → Prop, goal 3 (three 0 p.a 0) → goal r q := by
  intro goal base
  obtain ⟨form, hs⟩ := hr
  unfold HamiltonianForm at form
  split at form
  · obtain ⟨v, b, c, _, rfl⟩ := form
    have h6 : 6 ∈ (family p).sizes := show 6 ≤ 6 by decide
    obtain ⟨s, eq⟩ := (hs 6 h6 (by decide)).1
    rw [sum 6 h6] at eq
    obtain ⟨rfl, rfl, rfl⟩ := identify _ _ _ _ _ eq
    exact base
  · exfalso
    have h8 : 8 ∈ (family p).sizes := show 6 ≤ 8 by decide
    apply (hs 8 h8 (by decide)).2
    refine ⟨three 0 p.a 0, ?_, (sum 8 h8).symm⟩
    simp only [three, Complex.ofReal_zero, zero_smul, zero_add, add_zero]
    exact (densitySpace 3).smul_mem _ (Submodule.subset_span (Or.inr ⟨Pauli.matrix .X, rfl⟩))
  · exact form.elim

end Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition
