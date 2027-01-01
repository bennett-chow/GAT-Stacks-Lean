/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGradient
import OriginalDiscAveragesSources

/-! # Differential comparison for a metric potential -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- Take the derivative at the origin using the scalar Hessian there.
Control both slots together with one real directional bound. -/
def nativeMetricGradientContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (y : E) (s : ℝ) (f : E → ℂ) (v : E → ℝ),
    let B := Metric.ball y s
    let S := {x | x ∈ B ∧ f x ≠ 0}
    AnalyticOnNhd ℂ f (Metric.closedBall y s) → Measurable v →
    (∃ C : ℝ, ∀ x ∈ B, |v x| ≤ C) →
    (∀ x d : E, ∀ r : ℝ, 0 < r → (∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • d ∈ B) →
      0 ≤ Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 r) →
    ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (p d : X → E) (R : ℝ), Measurable p → Measurable d → 0 < R →
      let D := Metric.ball (0 : ℂ) R
      let A := fun (b : ℂ) w => p w + b • d w
      (∀ᵐ w ∂μ, ∀ z ∈ Metric.closedBall (0 : ℂ) R, A z w ∈ B) →
      (∀ b ∈ D, ∀ᵐ w ∂μ, f (A b w) ≠ 0) →
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
        {W : Type*} [TopologicalSpace W] [ChartedSpace V W] [IsManifold 𝓘(ℝ, V) ∞ W]
        [RegularSpace W] [PreconnectedSpace W] (h : SmoothRiemannianMetric 𝓘(ℝ, V) W)
        (F : E → W),
        let H := fun x e =>
          let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x e
          h.inner (F x) Y Y
        (∀ x ∈ S, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F x ∧ ContDiffAt ℝ 2 v x ∧
          ∀ e : E, let Q := fderiv ℝ (fderiv ℝ v) x
                   H x e = (Q e e + Q (Complex.I • e) (Complex.I • e)) / 2) →
        let : PseudoMetricSpace W := h.toPseudoMetricSpace
        ∀ (z : Completion W) (u : E → ℝ),
          (∀ x ∈ S, u x = dist z (F x : Completion W)) →
          let U := fun b => ∫ w, u (A b w) ∂μ
          let P := fun b => ∫ w, v (A b w) ∂μ
          (∀ b ∈ D, Integrable (fun w => u (A b w)) μ) → ContinuousOn U D →
          DifferentiableAt ℝ U 0 → ContDiffAt ℝ 2 P 0 →
          let J := fderiv ℝ U 0
          let Q := fderiv ℝ (fderiv ℝ P) 0
          let m := (Q 1 1 + Q Complex.I Complex.I) / 2
          (∀ e : ℂ, (J e) ^ 2 ≤ ‖e‖ ^ 2 * m) ∧
          (J 1) ^ 2 + (J Complex.I) ^ 2 ≤ m

open Metric

/-- Shrink the entire disc after fixing the tolerance. All
restrictions preserve the very same law and scalar functions. -/
theorem native_metric_gradient : nativeMetricGradientContract := by
  intro E _ _ _ _ _ y s f v B S hf hv hbd hc X _ μ _ p d R hp hd hR D A hA ha
    V _ _ W _ _ _ _ _ h F H hF _ z u hu U P hi hU hdu hP J Q m
  refine native_disc_gradient U m hdu ?_
  intro M hM
  let T := fun b => fderiv ℝ (fderiv ℝ P) b
  let L := fun b => (T b 1 1 + T b Complex.I Complex.I) / 2
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ P) 0 := hP.fderiv_right (by norm_num)
  have h₂ : ContDiffAt ℝ 0 T 0 := h₁.fderiv_right (by norm_num)
  have hT := h₂.continuousAt
  have hl : ContinuousAt L 0 := by
    unfold L
    fun_prop
  have hsm : ∀ᶠ b in 𝓝 (0 : ℂ), ContDiffAt ℝ 2 P b ∧ L b < M ∧ b ∈ D := by
    have he : ∀ᶠ b in 𝓝 (0 : ℂ), L b < M := hl.eventually (gt_mem_nhds hM)
    exact (hP.eventually (by norm_num)).and (he.and (ball_mem_nhds _ hR))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.mp hsm
  let δ := min R r
  have hδ : 0 < δ := lt_min hR hr
  have hsub : Metric.ball (0 : ℂ) δ ⊆ D := ball_subset_ball (min_le_left _ _)
  have hmap : ∀ᵐ w ∂μ, ∀ b ∈ closedBall (0 : ℂ) δ, A b w ∈ B :=
    hA.mono fun w hw b hb => hw b (closedBall_subset_closedBall (min_le_left _ _) hb)
  have hg := native_metric_disc y s f v hf hv hbd hc μ p d δ hp hd hδ hmap
    (fun b hb => ha b (hsub hb)) h F hF z u M hu
    (fun b hb => hi b (hsub hb)) (hU.mono hsub) (by
      intro b hb
      have h' := hr' b (ball_subset_ball (min_le_right _ _) hb)
      exact ⟨h'.1, h'.2.1.le⟩)
  filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with b hb
  simpa only [sub_zero] using hg 0 (mem_ball_self hδ) b hb

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_metric_gradient))

end DifferentialGeometry.PDE.RicciFlow
end
