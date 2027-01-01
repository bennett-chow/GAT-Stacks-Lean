/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartUniformChartRiemannianChart

/-! # The one-slice Riemannian uniform chart over its two children

The chart of `SliceChartNormalChartStatement` agrees with `exp_x ∘ L` on its ball, so on
the smaller ball of radius `min ρ₀ ρ₁ r` the chart derivatives of `f ∘ ψ` are those of
`f ∘ exp_x ∘ L`, controlled by `SliceChartNormalOscillationStatement`. The chart child is
proved (`sliceChartNormalChart`), so the statement rests on the oscillation child alone
(`sliceChartUniformChartRiemannian_of_oscillation`).
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The one-slice uniform chart from the normal chart and the normal-coordinate
oscillation bound. -/
theorem sliceChartUniformChartRiemannian_of_children
    (hC : SliceChartNormalChartStatement.{u, uE})
    (hO : SliceChartNormalOscillationStatement.{u, uE}) :
    SliceChartUniformChartRiemannianStatement.{u, uE} := by
  intro c K θ hc hθ
  obtain ⟨ρC, hρC, hCh⟩ := hC c θ hc hθ
  obtain ⟨ρO, hρO, hOs⟩ := hO K θ hθ
  refine ⟨min (min ρC ρO) (1 / 10), ⟨by positivity, min_le_right _ _⟩, ?_⟩
  intro E _ _ _ hE M _ _ _ _ _ _ _ _ _ _ g e x r hr hcurv hvol g4
  obtain ⟨ψ, L, hL, h0, hsrc, hexp, hbd⟩ := hCh E hE M g e x r hr hcurv hvol
  have hρ : min (min ρC ρO) (1 / 10) * r ≤ ρC * r :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hr.le
  have hρ' : min (min ρC ρO) (1 / 10) * r ≤ ρO * r :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hr.le
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (min (min ρC ρO) (1 / 10) * r) ⊆
      Metric.ball 0 (ρC * r) := Metric.ball_subset_ball hρ
  refine ⟨ψ, h0, (Metric.ball_subset_ball hρ).trans hsrc, fun v hv ev => hbd v (hsub hv) ev, ?_⟩
  intro f hf hfb v hv
  have hev : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρC * r),
      (fun v => f (ψ v)) =ᶠ[𝓝 w]
        fun v => f (expMap g x (show TangentSpace 𝓘(ℝ, E) x from L v)) := by
    intro w hw
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
    rw [hexp y hy]
  have h0mem : (0 : EuclideanSpace ℝ (Fin 4)) ∈ Metric.ball 0 (ρC * r) :=
    Metric.mem_ball_self (by positivity)
  obtain ⟨hdiff, hosc⟩ := hOs E hE M g x r hr hcurv L hL f hf hfb v
    (Metric.ball_subset_ball hρ' hv)
  refine ⟨hdiff.congr_of_eventuallyEq (hev v (hsub hv)), ?_⟩
  rw [(hev v (hsub hv)).fderiv_eq, (hev 0 h0mem).fderiv_eq]
  exact hosc

/-- The one-slice uniform chart over its only open child, the normal-coordinate
oscillation bound. -/
theorem sliceChartUniformChartRiemannian_of_oscillation
    (hO : SliceChartNormalOscillationStatement.{u, uE}) :
    SliceChartUniformChartRiemannianStatement.{u, uE} :=
  sliceChartUniformChartRiemannian_of_children sliceChartNormalChart hO

end RicciFlow.Bamler.Structure
