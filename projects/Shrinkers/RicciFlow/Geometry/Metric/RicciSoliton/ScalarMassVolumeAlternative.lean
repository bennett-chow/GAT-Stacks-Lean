/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.VolumeRemainder
import RicciFlow.Geometry.Metric.RicciSoliton.PotentialVolumeLimit
import RicciFlow.Geometry.Metric.RicciSoliton.BallVolumeGrowth

/-! # The ball-volume alternative conditional on linear scalar mass

This file does not prove the scalar-mass estimate for singularity models.
It closes the implication from that estimate to the volume upper alternative.
An independent positive linear lower bound is a separate obligation.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Linear scalar sublevel mass implies either a common positive quartic
ball-volume coefficient or eventual quadratic ball-volume upper bounds.
The scalar-mass hypothesis is explicit; this is not the unrestricted
singularity-model volume dichotomy. -/
theorem normalizedGradientRicciSoliton_positive_quartic_or_quadratic_growth_of_scalar_mass
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) {b A : ℝ} (hb : 3 < b)
    (hmass : ∀ s ≥ b, (∫ x in {x | f x < s}, metricScalarAt g x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤ A * s) :
    (∃ L > 0, ∀ p : M, Tendsto (fun r =>
      (riemannianVolumeMeasure (I := I) (M := M) g).real (riemannianBallOf g p r) / r ^ 4)
      atTop (𝓝 L)) ∨
    (∃ K > 0, ∀ p : M, ∀ᶠ r : ℝ in atTop,
      (riemannianVolumeMeasure (I := I) (M := M) g).real (riemannianBallOf g p r)
        ≤ K * r ^ 2) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
  obtain ⟨L, hL0, hV, hrem⟩ :=
    normalizedGradientRicciSoliton_exists_sublevel_quadratic_asymptote_of_scalar_mass hsol hb hmass
  rcases eq_or_lt_of_le hL0 with hL | hL
  · right
    apply normalizedGradientRicciSoliton_exists_quadratic_ball_bound_of_linear_sublevel_bound
      hsol (b := b) (A := A)
    intro s hs
    simpa only [← hL, zero_mul, sub_zero] using (hrem s hs).2
  · exact Or.inl ⟨L / 16, by positivity,
      fun p => normalizedGradientRicciSoliton_ball_volume_limit_of_sublevel_limit hsol p hV⟩

end DifferentialGeometry.Geometry
