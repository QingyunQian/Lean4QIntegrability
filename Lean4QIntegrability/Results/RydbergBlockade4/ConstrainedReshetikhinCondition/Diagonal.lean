module

public import Lean4QIntegrability.Tasks.RydbergBlockade4.ConstrainedReshetikhinCondition
public import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.Basic
public import Lean4QIntegrability.Core.Catalog.NotApplicable
import Lean4QIntegrability.Models.RydbergBlockade4.Lemmas
import Mathlib.Tactic.Ring

/-! One allowed ring already rules out all representing pairs for diagonal parameters. -/

namespace Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition

open Lean4QIntegrability.RydbergBlockade4
open Lean4QIntegrability.ConstrainedReshetikhinCondition
open Blockade (Basis)

private def empty8 : Basis .periodic 8 := ⟨![0,0,0,0,0,0,0,0], by decide⟩
private def one8 : Basis .periodic 8 := ⟨![1,0,0,0,0,0,0,0], by decide⟩
private def next8 : Basis .periodic 8 := ⟨![0,1,0,0,0,0,0,0], by decide⟩
private def two8 : Basis .periodic 8 := ⟨![0,0,1,0,0,0,0,0], by decide⟩
private def both8 : Basis .periodic 8 := ⟨![1,0,1,0,0,0,0,0], by decide⟩

local macro "compute_entry" : tactic => `(tactic| (
  simp [densitySum, Chain.translationSum, Boundary.starts, Fin.sum_univ_eight, Chain.offset,
    Op.embed_apply, Op.tensor_apply, Fin.forall_fin_succ, Function.comp_def,
    Fin.prod_univ_three, Fin.prod_univ_four, Matrix.smul_apply, Pauli.matrix, P, n,
    empty8, one8, next8, two8, both8]
  <;> ring))

private theorem three_flip (a b c : ℝ) :
    densitySum (show 3 ≤ 8 by decide) (three a b c) one8 empty8 = (b : ℂ) := by
  unfold three
  compute_entry

private theorem four_flip (a b c d e f : ℝ) :
    densitySum (show 4 ≤ 8 by decide) (four a b c d e f) one8 empty8 = (b : ℂ) + 2 * e := by
  unfold four
  compute_entry

private theorem four_blocked (a b c d e f : ℝ) :
    densitySum (show 4 ≤ 8 by decide) (four a b c d e f) both8 two8 = (b : ℂ) + e := by
  unfold four
  compute_entry

private theorem four_hop (a b c d e f : ℝ) :
    densitySum (show 4 ≤ 8 by decide) (four a b c d e f) one8 next8 = (f : ℂ) := by
  unfold four
  compute_entry

private theorem no_representation (B : BlockadeFamily .periodic) (h8 : 8 ∈ B.sizes)
    (diag : (B.hamiltonian 8 h8).IsDiag) (r : ℕ) (h : Density r) (rep : Represents B r h) :
    False := by
  obtain ⟨form, hs⟩ := rep
  have off (hr : 2 * r ≤ 8) {x y : Basis .periodic 8} (hne : x ≠ y) :
      densitySum (show r ≤ 8 by omega) h x y = 0 := by
    obtain ⟨c, eq⟩ := (hs 8 h8 hr).1
    have e := congrArg (fun A : Blockade.Phys .periodic 8 => A x y) eq
    simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hne, diag hne] using e
  unfold HamiltonianForm at form
  split at form
  · obtain ⟨a, b, c, hb, rfl⟩ := form
    have eq := off (by decide) (show one8 ≠ empty8 by decide)
    rw [three_flip] at eq
    exact hb (by exact_mod_cast eq)
  · obtain ⟨a, b, c, d, e, f, hn, rfl⟩ := form
    have hv := off (by decide) (show one8 ≠ empty8 by decide)
    have ht := off (by decide) (show both8 ≠ two8 by decide)
    have hf := off (by decide) (show one8 ≠ next8 by decide)
    rw [four_flip] at hv
    rw [four_blocked] at ht
    rw [four_hop] at hf
    have he : (e : ℂ) = 0 := by
      calc
        _ = ((b : ℂ) + 2 * e) - (b + e) := by ring
        _ = 0 := by rw [hv, ht, sub_zero]
    rw [he, add_zero] at ht
    exact hn (by simp [show b = 0 by exact_mod_cast ht, show e = 0 by exact_mod_cast he,
      show f = 0 by exact_mod_cast hf])
  · exact form

public theorem periodicDiagonal :
    Tasks.RydbergBlockade4.ConstrainedReshetikhinCondition.periodic.diagonal where
  nonempty := ⟨⟨0, 0, 0, 0, 0, 0⟩, rfl, rfl, rfl⟩
  outside p hp := by
    rintro ⟨B, eq, _, _, r, h, rep⟩
    have diag : ∃ h8 : 8 ∈ (RydbergBlockade4.periodic.family p).sizes,
        ((RydbergBlockade4.periodic.family p).hamiltonian 8 h8).IsDiag :=
      ⟨show 6 ≤ 8 by decide, hamiltonian_isDiag hp (by decide)⟩
    rw [eq] at diag
    obtain ⟨h8, hd⟩ := diag
    exact no_representation B h8 hd r h rep

end Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition
