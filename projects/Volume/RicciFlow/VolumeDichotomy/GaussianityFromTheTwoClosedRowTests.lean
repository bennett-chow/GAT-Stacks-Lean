/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.GaussianTangentFromClosedRowBallVolumes
import RicciFlow.VolumeDichotomy.RegularChartPositiveKernelNeighborhood
import RicciFlow.VolumeDichotomy.RetainedChartRicciPinching

/-! # Gaussianity from the two closed-row tests on balls with positive heat mass -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Closed-row pinching at every heat-mass center and the fourth-power lower
bound at the heat-mass centers of each fixed radius suffice for the actual tangent.
The mass threshold for the volume estimate is fixed before the test radius. -/
theorem ShrinkerSliceRealization.gaussian_of_ricci_and_volume_at_closed_heat_centers
    {X : Type*} [MetricSpace X] [CompleteSpace X] (R : ShrinkerSliceRealization (I := 𝓡 4) X)
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (μ : ℕ → Measure N) (m : Set R.model.M → ℝ)
    (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i))
    (support : ∀ x, 0 < m (riemannianClosedBallOf R.model.metric x 1))
    (charts : ∀ x (K : Set R.model.M), IsCompact K →
      ∃ A : RegularSliceComparison R.model.metric x G μ m, K ⊆ A.domain)
    (ric : ∀ β > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ z,
      β ≤ (μ i).real (riemannianClosedBallOf (G i) z 3) → ∀ v : TangentSpace 𝓘(ℝ, E) z,
        -ε * (G i).inner z v v ≤ ricciTensor (G i) z v v)
    (vol : ∀ β > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ r > (0 : ℝ), ∀ᶠ i in atTop, ∀ z,
      β ≤ (μ i).real (riemannianClosedBallOf (G i) z 3) →
        κ * r^4 ≤ (riemannianVolumeMeasure 𝓘(ℝ, E) N (G i)).real (riemannianBallOf (G i) z r)) :
    isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
      R.model.metric R.potential R.sigma := by
  let : ConnectedSpace R.model.M := R.connected
  have complete := R.toRiemannianSliceRealization.riemannianMetricComplete
  have compact (x : R.model.M) (r : ℝ) : IsCompact (riemannianClosedBallOf R.model.metric x r) :=
    complete.closedEBall_isCompact x r
  let β (x : R.model.M) := m (riemannianClosedBallOf R.model.metric x 1) / 2
  have positive x : 0 < β x := half_pos (support x)
  have small x : β x < m (riemannianClosedBallOf R.model.metric x 1) := half_lt_self (support x)
  have nonnegative (x : R.model.M) (v : TangentSpace (𝓡 4) x) :
      0 ≤ ricciTensor R.model.metric x v v := by
    obtain ⟨A,inside⟩ := charts x _ (compact x 2)
    apply A.ricci_nonnegative_of_closed_row_pinching ⟨x,A.contains⟩ _ v
    intro ε he
    filter_upwards [A.strict.tendsto_atTop.eventually (ric _ (positive x) ε he),
      A.eventually_retains_basepoint_heat_mass prob (compact x) inside (small x)] with i pin heat
    exact pin _ heat
  let p := R.model.basepoint
  obtain ⟨κ,hκ,volumes⟩ := vol _ (positive p)
  apply R.gaussian_of_regular_chart_ball_volumes nonnegative G μ m κ hκ
  intro r hr
  obtain ⟨A,inside⟩ := charts p _ (compact p (max 2 (2*r)))
  have contains {s : ℝ} (hs : s ≤ max 2 (2*r)) :
      riemannianClosedBallOf R.model.metric p s ⊆ A.domain :=
    fun _ h => inside (h.trans (ENNReal.ofReal_le_ofReal hs))
  refine ⟨A,contains (le_max_right _ _),?_⟩
  filter_upwards [A.strict.tendsto_atTop.eventually (volumes r hr),
    A.eventually_retains_basepoint_heat_mass prob (compact p) (contains (le_max_left _ _))
      (small p)] with i lower heat
  exact lower _ heat

end RicciFlow.VolumeDichotomy
