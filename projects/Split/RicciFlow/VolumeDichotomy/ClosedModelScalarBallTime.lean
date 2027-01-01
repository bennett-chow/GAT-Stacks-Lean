/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalRebaseAtPole
import RicciFlow.VolumeDichotomy.SpatialScalarNaturality

/-! # A time-zero volume estimate supplies the full canonical interval

The actual canonical diffeomorphism and exact homothety preserve the same
coefficient. Positive canonical times require no future source charts.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- Time zero suffices for all `t < 1`, with exactly the same coefficient. -/
theorem scalarBallNoncollapse_all_canonical_times
    (hn : normalizedGradientRicciSoliton g f) {κ : ℝ}
    (hzero : ScalarBallNoncollapse (scalarCanonicalMetric hn 0) κ) :
    ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) κ := by
  intro t ht
  have hpull : ScalarBallNoncollapse
      (Diffeomorph.pullbackMetric (scalarCanonicalMetric hn 0)
        (canonicalPoleDiffeomorph hn t)) κ := by
    rw [← Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
    exact SpatialScalarNoncollapse.pullbackMetricCross _ _ rfl hzero
  have hmetric := scalarCanonicalMetric_rebase hn ht (by norm_num : (0:ℝ) < 1)
  simp only [mul_zero,add_zero] at hmetric
  rw [hmetric]
  exact hpull.scaleMetric (1 - t) (sub_pos.mpr ht)

/-- This is exactly the existential all-time volume input used by Proposition
2.2, reduced to the single time-zero slice by witnessed self-similarity. -/
theorem exists_scalarBallNoncollapse_all_canonical_times
    (hn : normalizedGradientRicciSoliton g f)
    (hzero : ∃ κ : ℝ, 0 < κ ∧ ScalarBallNoncollapse (scalarCanonicalMetric hn 0) κ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) κ := by
  obtain ⟨κ,hκ,hv⟩ := hzero
  exact ⟨κ,hκ,scalarBallNoncollapse_all_canonical_times hn hv⟩
end RicciFlow.VolumeDichotomy
