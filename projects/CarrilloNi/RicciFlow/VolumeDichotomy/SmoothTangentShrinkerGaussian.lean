/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CarrilloNiAVR
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! Actual smooth rescaled limits with a bounded-distance positive reference
ball are Gaussian whenever they are complete shrinking solitons with Ric ≥ 0.
The only unproved volume input is the explicitly named Carrillo--Ni theorem.
No limit-volume convergence or positive-AVR conclusion is supplied. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
universe u uE uH
namespace RicciFlow.VolumeDichotomy
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) : BorelSpace P.M := ⟨rfl⟩


/-- Bishop--Gromov and native smooth convergence force a complete shrinking
limit to be Gaussian, conditional on the precise published Carrillo--Ni input. -/
theorem smooth_tangent_shrinker_isGaussian_of_reference_ball
    (X : PointedRiemannianSeq.{u, uE, uH} I) (w : ∀ i, (X.obj i).M)
    (hc_source : ∀ i, RiemannianMetricComplete (X.obj i).metric)
    (hRic : ∀ i y, ∀ v : TangentSpace I y, 0 ≤ ricciTensor (X.obj i).metric y v v)
    {D r₀ v : ℝ} (hD : 0 ≤ D) (hr₀ : 0 < r₀) (hv : 0 < v)
    (hdist : ∀ i, riemannianEDistOf (X.obj i).metric (X.obj i).basepoint (w i) ≤
      ENNReal.ofReal D)
    (hvolume : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure I (X.obj i).M (X.obj i).metric
      (riemannianBallOf (X.obj i).metric (w i) r₀))
    (ℓ : ℕ → ℝ) (hℓ : ∀ i, 0 < ℓ i) (hzero : Tendsto ℓ atTop (𝓝 0))
    {P : PointedRiemannianManifold.{u, uE, uH} I} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (Φ : PointedRiemannianConvergenceMaps (lengthRescaledPointedSequence X ℓ hℓ) P φ)
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Φ i)
    (hcomplete : MetricComplete P) [ConnectedSpace P.M]
    (f : C^∞⟮I, P.M; ℝ⟯) (σ : ℝ)
    (hsol : gradientRicciSoliton P.metric f σ) (hσ : 0 < σ)
    (hRicLimit : ∀ x, ∀ v : TangentSpace I x, 0 ≤ ricciTensor P.metric x v v)
    (hCN : CarrilloNiShrinkerZeroAVRStatement P.metric f σ) :
    isGaussianGradientRicciSoliton (E := E) P.metric f σ := by
  by_contra hnot
  have hc : RiemannianMetricComplete P.metric := ⟨MetricComplete.complete P hcomplete⟩
  exact smooth_tangent_not_zero_volume_ratio_of_reference_ball X w hc_source hRic
    hD hr₀ hv hdist hvolume ℓ hℓ hzero hφ Φ C hcanonical hcomplete
    (zero_volume_ratio_of_nonGaussian_shrinker hc hsol hσ hRicLimit hnot hCN P.basepoint)

end RicciFlow.VolumeDichotomy
