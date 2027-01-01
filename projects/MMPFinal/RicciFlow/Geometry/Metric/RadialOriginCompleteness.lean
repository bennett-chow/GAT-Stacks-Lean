/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RadialOriginDistance
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Completeness for the actual origin-filled radial metric

Compact actual balls and the actual induced uniformity give completeness.
The ambient Euclidean completeness instance is not used as the conclusion.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal Bundle
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every finite actual Riemannian closed ball is compact in the original topology. -/
theorem radialOriginMetric_isCompact_closedBall (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0)
    (p : E) {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (riemannianClosedBallOf (radialOriginMetric A hA h0 hne) p R) := by
  have hc : Continuous (fun x : E =>
      riemannianEDistOf (radialOriginMetric A hA h0 hne) p x) :=
    continuous_riemannianEDist (radialOriginMetric A hA h0 hne) p
  apply (isCompact_closedBall (0 : E) (‖p‖ + R)).of_isClosed_subset
    (isClosed_le hc continuous_const)
  intro x hx
  have hb := (radialOriginMetric_radius_edist_le A hA h0 hne p x).trans hx
  rw [edist_dist] at hb
  have hd := (ENNReal.ofReal_le_ofReal_iff hR).mp hb
  rw [Real.dist_eq] at hd
  rw [Metric.mem_closedBall, dist_zero_right]
  have hh := (abs_sub_le_iff.mp hd).2
  linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual Riemannian metric completeness follows from the radial distance bound. -/
theorem radialOriginMetric_complete (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) :
    DifferentialGeometry.RiemannianMetricComplete (radialOriginMetric A hA h0 hne (E := E)) := by
  let g := radialOriginMetric A hA h0 hne (E := E)
  have hc : ∀ p : E, IsCompact (riemannianClosedBallOf g p 1) :=
    fun p => radialOriginMetric_isCompact_closedBall A hA h0 hne p (by norm_num)
  refine ⟨?_⟩
  let : Bundle.RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let metricG : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : UniformSpace E := metricG.toUniformSpace
  apply EMetric.complete_of_cauchySeq_tendsto (γ := E)
  intro u hu
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu 1 (by norm_num)
  have he : ∀ᶠ n in atTop, u n ∈ riemannianClosedBallOf g (u N) 1 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    change edist (u N) (u n) ≤ ENNReal.ofReal 1
    simpa only [ENNReal.ofReal_one] using (hN N le_rfl n hn).le
  obtain ⟨x, _, φ, hφ, ht⟩ := (hc (u N)).tendsto_subseq' he.frequently
  exact ⟨x, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop ht⟩


end DifferentialGeometry.Geometry.Riemannian
