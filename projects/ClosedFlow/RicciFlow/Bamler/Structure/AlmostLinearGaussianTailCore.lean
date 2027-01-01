/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostLinearGaussianTailHerbst
import RicciFlow.Analysis.Heat.Evolving.Concentration
import RicciFlow.Analysis.Heat.Evolving.Poincare
import RicciFlow.Analysis.Calculus.SmoothTruncation

/-! # The one-sided Gaussian tail of an almost linear function

Bamler III, arXiv:2009.03243v2, proof of `Lem_almost_linear_Gaussian`, for a super-Ricci
family. The truncation is the smooth odd truncation at level `2 Z r`, so that the
log-Sobolev inequality applies to smooth positive data.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving ProbabilityTheory
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

/-- A monotone truncation with slope at most one, equal to the identity on `[-ρ, ρ]`,
moves each point by at most `s ^ 2 / ρ` and keeps `[ρ, ∞)` above `ρ`. -/
theorem truncation_sub_le_and_ge {η : ℝ → ℝ} (hη : Differentiable ℝ η)
    (hodd : ∀ x, η (-x) = -η x) (hd : ∀ x, deriv η x ∈ Icc (0 : ℝ) 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hid : ∀ x, |x| ≤ ρ → η x = x) :
    (∀ s, |η s - s| ≤ s ^ 2 / ρ) ∧ (∀ s, ρ ≤ s → ρ ≤ η s) := by
  have hmono : Monotone η := monotone_of_deriv_nonneg hη (fun x => (hd x).1)
  have hsub : Monotone (fun x => x - η x) := by
    apply monotone_of_deriv_nonneg (differentiable_id.sub hη)
    intro x
    rw [deriv_sub differentiableAt_id (hη x), deriv_id]
    linarith [(hd x).2]
  have hρη : η ρ = ρ := hid ρ (by rw [abs_of_pos hρ])
  have hpos (s : ℝ) (hs : ρ ≤ s) : |η s - s| ≤ s ^ 2 / ρ := by
    have h1 : ρ ≤ η s := hρη ▸ hmono hs
    have h2 : ρ - η ρ ≤ s - η s := hsub hs
    rw [abs_sub_comm, abs_of_nonneg (by linarith), le_div_iff₀ hρ]
    nlinarith
  refine ⟨fun s => ?_, fun s hs => hρη ▸ hmono hs⟩
  rcases le_or_gt |s| ρ with h | h
  · rw [hid s h, sub_self, abs_zero]
    positivity
  · rcases le_or_gt 0 s with hs | hs
    · exact hpos s (by rw [abs_of_nonneg hs] at h; exact h.le)
    · have := hpos (-s) (by rw [abs_of_neg hs] at h; exact h.le)
      rw [hodd, neg_sq, show -η s - -s = -(η s - s) by ring, abs_neg] at this
      exact this

end RicciFlow.Bamler.Structure
