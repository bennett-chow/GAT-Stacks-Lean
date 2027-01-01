/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.OuterTangentChartBallVolume
import RicciFlow.VolumeDichotomy.TangentSmoothSlice
import RicciFlow.VolumeDichotomy.CarrilloNiFourDimensional

/-! # Gaussian detection on the outer tangent directly from closed-row balls -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On a complete shrinking tangent with nonnegative Ricci tensor, one uniform
fourth-power volume constant on the original closed-row balls forces Gaussianity.
The chart and its row sequence may depend on the test radius. -/
theorem ShrinkerSliceRealization.gaussian_of_regular_chart_ball_volumes
    {X : Type u} [MetricSpace X] [CompleteSpace X] (R : ShrinkerSliceRealization (I := 𝓡 4) X)
    (ric : ∀ p, ∀ v : TangentSpace (𝓡 4) p, 0 ≤ ricciTensor R.model.metric p v v)
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (μ : ℕ → Measure N) (m : Set R.model.M → ℝ)
    (κ : ℝ) (positive : 0 < κ)
    (charts : ∀ r > (0 : ℝ),
      ∃ A : RegularSliceComparison R.model.metric R.model.basepoint G μ m,
        riemannianClosedBallOf R.model.metric R.model.basepoint (2 * r) ⊆ A.domain ∧
          ∀ᶠ i in atTop, κ * r ^ 4 ≤ (riemannianVolumeMeasure 𝓘(ℝ, E) N (G (A.seq i))).real
            (riemannianBallOf (G (A.seq i)) (A.embed i ⟨R.model.basepoint, A.contains⟩) r)) :
    isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
      R.model.metric R.potential R.sigma := by
  let : ConnectedSpace R.model.M := R.connected
  have complete := R.toRiemannianSliceRealization.riemannianMetricComplete
  have bound (r : ℝ) (pos : 0 < r) :
      ENNReal.ofReal (κ * r ^ 4) ≤ riemannianVolumeMeasure (𝓡 4) R.model.M R.model.metric
        (riemannianClosedBallOf R.model.metric R.model.basepoint (2 * r)) := by
    obtain ⟨A, inside, rows⟩ := charts r pos
    exact (ENNReal.ofReal_le_ofReal (A.volume_lower_from_closed_row_balls pos
      (complete.closedEBall_isCompact _ _) inside rows)).trans ENNReal.ofReal_toReal_le
  by_contra nonGaussian
  have zero := zero_volume_ratio_of_nonGaussian_shrinker complete R.soliton R.sigma_pos
    ric nonGaussian (carrilloNiFourDimensional R.model R.potential R.sigma) R.model.basepoint
  rw [finrank_euclideanSpace_fin] at zero
  have incompatible : ENNReal.ofReal (κ / 3 ^ 4) ≤ 0 := by
    apply ge_of_tendsto zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have ball : riemannianClosedBallOf R.model.metric R.model.basepoint (2 * (r/3)) ⊆
        riemannianBallOf R.model.metric R.model.basepoint r :=
      fun _ hx => hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
    have lower := (bound (r/3) (by positivity)).trans (measure_mono ball)
    rw [show κ * (r/3) ^ 4 = (κ / 3 ^ 4) * r ^ 4 by ring,
      ENNReal.ofReal_mul (by positivity)] at lower
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr lower
  exact (not_lt_of_ge incompatible) (ENNReal.ofReal_pos.mpr (by positivity))

end RicciFlow.VolumeDichotomy
