/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.GaussianityFromTheTwoClosedRowTests
import RicciFlow.VolumeDichotomy.ShrinkingPotentialOnThePrescribedSlice

/-! # The closed heat-center tests on the smooth model carrying the actual chart exhaustion -/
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

/-- A shrinking realization of the native slice and its actual full-support probability
give a Gaussian realization on the prescribed smooth model if the closed heat-center
tests hold along its compact chart exhaustion. -/
theorem RiemannianSliceRealization.exists_gaussian_from_closed_heat_centers
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
    (V : RiemannianSliceRealization (I := 𝓡 4) X) [ConnectedSpace V.model.M]
    (R : ShrinkerSliceRealization (I := 𝓡 4) X) (law : ProbabilityMeasure X)
    (support : law.toMeasure.support = univ)
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (μ : ℕ → Measure N)
    (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i))
    (charts : ∀ x (K : Set V.model.M), IsCompact K →
      ∃ A : RegularSliceComparison V.model.metric x G μ
        (fun B => law.toMeasure.real (V.identify '' B)), K ⊆ A.domain)
    (ric : ∀ β > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ z,
      β ≤ (μ i).real (riemannianClosedBallOf (G i) z 3) → ∀ v : TangentSpace 𝓘(ℝ, E) z,
        -ε * (G i).inner z v v ≤ ricciTensor (G i) z v v)
    (vol : ∀ β > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ r > (0 : ℝ), ∀ᶠ i in atTop, ∀ z,
      β ≤ (μ i).real (riemannianClosedBallOf (G i) z 3) →
        κ * r^4 ≤ (riemannianVolumeMeasure 𝓘(ℝ, E) N (G i)).real (riemannianBallOf (G i) z r)) :
    ∃ Y : ShrinkerSliceRealization (I := 𝓡 4) X, Y.toRiemannianSliceRealization = V ∧
      isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
        Y.model.metric Y.potential Y.sigma := by
  obtain ⟨F,_,sol⟩ := V.shrinking_potential_of_same_metric_slice R
  let Y : ShrinkerSliceRealization (I := 𝓡 4) X :=
    { toRiemannianSliceRealization := V, potential := F, sigma := R.sigma,
      sigma_pos := R.sigma_pos, soliton := sol }
  refine ⟨Y,rfl,Y.gaussian_of_ricci_and_volume_at_closed_heat_centers G μ
    (fun B => law.toMeasure.real (V.identify '' B)) prob ?_ charts ric vol⟩
  intro x
  have pos := (Measure.mem_support_iff_forall (V.identify x)).mp
    (support.symm ▸ mem_univ _) _ (Metric.ball_mem_nhds _ zero_lt_one)
  have sub : Metric.ball (V.identify x) 1 ⊆
      V.identify '' riemannianClosedBallOf V.model.metric x 1 := by
    intro y hy
    refine ⟨V.identify.symm y,?_,V.identify.apply_symm_apply y⟩
    change riemannianEDistOf V.model.metric x (V.identify.symm y) ≤ ENNReal.ofReal 1
    rw [← V.edist_eq,V.identify.apply_symm_apply,edist_comm]
    exact (edist_lt_ofReal.mpr hy).le
  exact ENNReal.toReal_pos (pos.trans_le (measure_mono sub)).ne' (measure_ne_top _ _)

end RicciFlow.VolumeDichotomy
