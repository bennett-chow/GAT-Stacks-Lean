/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.ChartDistanceComparison
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-!
# The continuous seminorm of the original metric frozen in a chart

Pull the actual tangent norm at the chart center back by the native inverse
trivialization. Smoothness of the metric gives near-one transport estimates;
the native local distance comparison uses precisely the same seminorm.
-/

open Bundle Manifold Filter Set
open scoped ContDiff Topology ENNReal

namespace DifferentialGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
/-- The original metric determines a continuous real seminorm in the chart, independently
of the near-one comparison factor. Both transport bounds are derived from smoothness. -/
theorem exists_continuous_frozenChartSeminorm
    (g : SmoothRiemannianMetric I M) (c : M) :
    ∃ p : Seminorm ℝ E, Continuous p ∧
      (∀ v : E, p v = Real.sqrt (g.inner c
        ((trivializationAt E (TangentSpace I) c).symmL ℝ c v)
        ((trivializationAt E (TangentSpace I) c).symmL ℝ c v))) ∧
      ∀ K : ℝ, 1 < K →
        ∀ᶠ y in 𝓝 c, y ∈ (chartAt H c).source ∧
          (∀ v : E, Real.sqrt (g.inner y
            ((trivializationAt E (TangentSpace I) c).symmL ℝ y v)
            ((trivializationAt E (TangentSpace I) c).symmL ℝ y v)) ≤ K * p v) ∧
          ∀ v : TangentSpace I y,
            p ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ y v) ≤
              K * Real.sqrt (g.inner y v v) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let e := trivializationAt E (TangentSpace I) c
  let p := (normSeminorm ℝ (TangentSpace I c)).comp (e.symmL ℝ c).toLinearMap
  have hp : Continuous p := (e.symmL ℝ c).continuous.norm
  have hform (v : E) : p v = Real.sqrt (g.inner c (e.symmL ℝ c v) (e.symmL ℝ c v)) := by
    change ‖e.symmL ℝ c v‖ = _
    rw [norm_eq_sqrt_real_inner]
    rfl
  refine ⟨p, hp, hform, fun K hK ↦ ?_⟩
  filter_upwards [Geometry.Metric.eventually_tangent_transport_le g c hK] with y hy
  refine ⟨hy.1, ?_, ?_⟩
  · intro v
    have h := hy.2.2 (e.symmL ℝ c v)
    have he : e.continuousLinearMapAt ℝ c (e.symmL ℝ c v) = v :=
      e.continuousLinearMapAt_symmL (FiberBundle.mem_baseSet_trivializationAt' c) v
    change Real.sqrt (g.inner y
      (e.symmL ℝ y (e.continuousLinearMapAt ℝ c (e.symmL ℝ c v)))
      (e.symmL ℝ y (e.continuousLinearMapAt ℝ c (e.symmL ℝ c v)))) ≤ _ at h
    rw [he, ← hform v] at h
    exact h
  · intro v
    rw [hform]
    exact hy.2.1 v

/-- The original native local distance comparison is expressed in the continuous
seminorm determined by the same frozen metric and chart. -/
theorem exists_open_frozenChartSeminorm_comparison
    [RegularSpace M] (g : SmoothRiemannianMetric I M) (c : M) :
    ∃ p : Seminorm ℝ E, Continuous p ∧
      (∀ v : E, p v = Real.sqrt (g.inner c
        ((trivializationAt E (TangentSpace I) c).symmL ℝ c v)
        ((trivializationAt E (TangentSpace I) c).symmL ℝ c v))) ∧
      ∀ K : ℝ, 1 < K → ∃ U : TopologicalSpace.Opens M,
        c ∈ U ∧ (U : Set M) ⊆ (chartAt H c).source ∧
        ∀ x ∈ U, ∀ y ∈ U,
          ENNReal.ofReal (p (extChartAt I c y - extChartAt I c x)) ≤
            ENNReal.ofReal K * riemannianEDistOf g x y ∧
          riemannianEDistOf g x y ≤ ENNReal.ofReal K *
            ENNReal.ofReal (p (extChartAt I c y - extChartAt I c x)) := by
  obtain ⟨p, hp, hform, _⟩ := exists_continuous_frozenChartSeminorm g c
  refine ⟨p, hp, hform, fun K hK ↦ ?_⟩
  obtain ⟨U, hcU, hU, hcomp⟩ := Geometry.Metric.exists_open_riemannianEDistOf_comparison g c hK
  refine ⟨U, hcU, hU, fun x hx y hy ↦ ?_⟩
  rw [hform]
  exact hcomp x hx y hy

end DifferentialGeometry
