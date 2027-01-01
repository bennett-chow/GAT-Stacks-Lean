/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.ApproximationPullback
import RicciFlow.Geometry.Metric.Convergence.RelativeToStage

/-! # Transferring a smooth compact chart limit through stage comparisons -/

open Set Filter
open scoped Manifold ContDiff Topology
noncomputable section
universe u
namespace DifferentialGeometry.CheegerGromovCompactness
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X Y : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J ∞ W] [T2Space W]
  [SigmaCompactSpace W]

/-- If a sequence of closed-stage charts has a smooth limit, composing it with
partial diffeomorphisms of vanishing metric error through increasing orders gives
the same smooth limit on the actual target. -/
theorem metricCInfConvergenceOnCompacts_composed_charts
    (V : ℕ → TopologicalSpace.Opens X) (e : ∀ n, W ≃ₘ⟮J, I⟯ V n)
    (Φ : ℕ → PartialDiffeomorph I I X Y ∞) {K : ℕ → Set X}
    (hV : ∀ n, (V n : Set X) ⊆ K n) (hsrc : ∀ n, K n ⊆ (Φ n).source)
    (g : ℕ → SmoothRiemannianMetric I X) (h : ℕ → SmoothRiemannianMetric I Y)
    {ε : ℕ → ℝ} {order : ℕ → ℕ} (hε : Tendsto ε atTop (𝓝 0))
    (ho : Tendsto order atTop atTop)
    (hcomp : ∀ n, Nonempty (MapMetricApproximationOn (K n) (ε n) (order n) (Φ n) (g n) (h n)))
    (gLim : SmoothRiemannianMetric J W)
    (hg : MetricCInfConvergenceOnCompacts
      (fun n => Diffeomorph.pullbackMetricCross ((g n).restrictOpen (V n)) (e n)) gLim gLim) :
    MetricCInfConvergenceOnCompacts (fun n => Diffeomorph.pullbackMetricCross
      (PartialDiffeomorph.pullbackMetricOn (Φ n) (V n) ((hV n).trans (hsrc n)) (h n)) (e n))
      gLim gLim := by
  apply hg.of_stage_relative
  intro A hA p δ hδ
  filter_upwards [ho.eventually_ge_atTop p, hε.eventually_lt_const hδ] with n hn hsmall
  intro z _ j hj
  obtain ⟨D⟩ := hcomp n
  exact (D.metricDerivNorm_chart_pullback (V n) (hV n) ((hV n).trans (hsrc n)) (e n)
    j (hj.trans hn) z).trans hsmall.le

end DifferentialGeometry.CheegerGromovCompactness
