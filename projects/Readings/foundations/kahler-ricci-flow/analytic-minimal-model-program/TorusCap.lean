/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StripCircle
import RicciFlow.Analysis.Elliptic.FlatChord
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! # The input on the square torus

A uniformly Lipschitz family of measurable functions descends to a
jointly measurable potential when the endpoint values of the cap agree.
The half-open representatives are used only to identify the slices.
-/

open MeasureTheory Function AddCircle Set

namespace Real

variable {X : Type*} [MeasurableSpace X] {R L C K : ℝ} {v : X → ℝ → ℝ}

/-- Pull the closed real family to the torus and obtain both the
measurability required for the equation and the squared chord bound. -/
theorem exists_torus_stripCap (hr : 0 < R) (hl : 0 ≤ L) (hc : 0 ≤ C)
    (meas : ∀ r, |r| ≤ R → Measurable (fun x => v x r))
    (bound : ∀ x r s, |r| ≤ R → |s| ≤ R → |v x r - v x s| ≤ L * |r - s|)
    (seam : ∀ x, stripCap v C K x (-R) = stripCap v C K x R) :
    let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
    ∃ V : X → AddCircle (2 * R) × AddCircle (2 * R) → ℝ, Measurable (uncurry V) ∧
      (∀ x r, |r| ≤ R → ∀ q, V x (squareQuotient (2 * R) (r, q)) = stripCap v C K x r) ∧
      ∀ x z y, (V x y - V x z) ^ 2 ≤ ((L + 4 * C * R) * R) ^ 2 * chordSq z y := by
  let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
  obtain ⟨W, same, lip, penalty⟩ := exists_circle_stripCap hr hl hc bound seam
  have cont (x : X) : Continuous (W x) := by
    suffices LipschitzWith ⟨L + 4 * C * R, by positivity⟩ (W x) from this.continuous
    apply LipschitzWith.of_dist_le_mul
    intro z y
    rw [Real.dist_eq, abs_sub_comm]
    exact lip x z y
  have slices (z : AddCircle (2 * R)) : Measurable (fun x => W x z) := by
    let r := (equivIco (2 * R) (-R) z).val
    have rep : (r : AddCircle (2 * R)) = z := coe_equivIco
    have h : r ∈ Ico (-R) (-R + 2 * R) := (equivIco (2 * R) (-R) z).property
    have b : |r| ≤ R := abs_le.mpr ⟨h.1, by linarith [h.2]⟩
    have e : (fun x => W x z) = fun x => stripCap v C K x r :=
      funext fun x => rep ▸ same x r b
    rw [e]
    exact ((meas r b).sub measurable_const).max measurable_const
  have pair := measurable_uncurry_of_continuous_of_measurable
    (u := fun z x => W x z) cont slices
  refine ⟨fun x z => W x z.1, ?_, fun x r h _ => same x r h, ?_⟩
  · exact pair.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  · intro x z y
    unfold chordSq
    rw [show π * dist z.1 y.1 / (2 * R) = π / 2 * (dist z.1 y.1 / R) by ring]
    exact penalty x z.1 y.1

end Real
