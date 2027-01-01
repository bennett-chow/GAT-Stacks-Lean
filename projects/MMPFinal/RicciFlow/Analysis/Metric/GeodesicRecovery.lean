/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Metric.ScalarDistanceRecovery

/-!
# Global recovery from selected geodesic steps

The marking map initially has an arbitrary finite Lipschitz constant.
Unit-speed minimizing segments in the source and almost-everywhere selected
target-step bounds sharpen it to one. The reverse comparison then gives an
isometry. Source and target use distinct metric spaces, avoiding an implicit
identification of their two metrics. Segment existence is an explicit dependency.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal
namespace Metric

/-- Geodesic selected-step bounds sharpen a preliminary Lipschitz constant to one. -/
theorem lipschitzWith_one_of_geodesic_selected_steps
    {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]
    {f : X → Z} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hsegments : ∀ p q : X, ∃ γ : ℝ → X,
      LipschitzWith 1 γ ∧ γ 0 = p ∧ γ (dist p q) = q)
    (hsteps : ∀ (p q : X) (γ : ℝ → X), LipschitzWith 1 γ →
      γ 0 = p → γ (dist p q) = q →
      ∀ᵐ a ∂volume.restrict (Set.Icc 0 (dist p q)),
        HasSelectedStepBound (fun s => f (γ s)) a 1) :
    LipschitzWith 1 f := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  obtain ⟨γ, hγ, hp, hq⟩ := hsegments p q
  have hcomp : LipschitzWith C (fun s => f (γ s)) := by
    simpa only [mul_one, Function.comp_def] using hf.comp hγ
  have h := dist_endpoints_le_of_ae_selected_steps hcomp dist_nonneg
    (hsteps p q γ hγ hp hq)
  simpa only [hp, hq, sub_zero, one_mul, NNReal.coe_one] using h

/-- Sharp local recovery and the reverse distance comparison give an isometry. -/
theorem isometry_of_geodesic_selected_steps
    {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]
    {f : X → Z} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hsegments : ∀ p q : X, ∃ γ : ℝ → X,
      LipschitzWith 1 γ ∧ γ 0 = p ∧ γ (dist p q) = q)
    (hsteps : ∀ (p q : X) (γ : ℝ → X), LipschitzWith 1 γ →
      γ 0 = p → γ (dist p q) = q →
      ∀ᵐ a ∂volume.restrict (Set.Icc 0 (dist p q)),
        HasSelectedStepBound (fun s => f (γ s)) a 1)
    (hreverse : ∀ p q : X, dist p q ≤ dist (f p) (f q)) :
    Isometry f := by
  rw [isometry_iff_dist_eq]
  intro p q
  apply le_antisymm
  · simpa only [NNReal.coe_one, one_mul] using
      (lipschitzWith_one_of_geodesic_selected_steps hf hsegments hsteps).dist_le_mul p q
  · exact hreverse p q
end Metric

