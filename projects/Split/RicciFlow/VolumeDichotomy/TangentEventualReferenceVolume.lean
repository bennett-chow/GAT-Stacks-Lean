/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SmoothTangentShrinkerGaussian
import RicciFlow.VolumeDichotomy.TangentRicciClosure
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! Actual smooth rescaled limits with a bounded-distance positive reference
ball are Gaussian whenever they are complete shrinking solitons with Ric ≥ 0.
Eventual reference-ball and distance bounds suffice; finite prefixes are irrelevant.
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
limit to be Gaussian. Ricci nonnegativity of the target is proved from the
actual rescaled source convergence; Carrillo--Ni remains an explicit input. -/
theorem smooth_tangent_isGaussian_of_eventual_reference_ball
    (X : PointedRiemannianSeq.{u, uE, uH} I) (w : ∀ i, (X.obj i).M)
    (hc_source : ∀ i, RiemannianMetricComplete (X.obj i).metric)
    (hRic : ∀ i y, ∀ v : TangentSpace I y, 0 ≤ ricciTensor (X.obj i).metric y v v)
    {D r₀ v : ℝ} (hD : 0 ≤ D) (hr₀ : 0 < r₀) (hv : 0 < v)
    (hdist : ∀ᶠ i in atTop, riemannianEDistOf (X.obj i).metric (X.obj i).basepoint (w i) ≤
      ENNReal.ofReal D)
    (hvolume : ∀ᶠ i in atTop, ENNReal.ofReal v ≤
      riemannianVolumeMeasure I (X.obj i).M (X.obj i).metric
      (riemannianBallOf (X.obj i).metric (w i) r₀))
    (ℓ : ℕ → ℝ) (hℓ : ∀ i, 0 < ℓ i) (hzero : Tendsto ℓ atTop (𝓝 0))
    {P : PointedRiemannianManifold.{u, uE, uH} I} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (Φ : PointedRiemannianConvergenceMaps (lengthRescaledPointedSequence X ℓ hℓ) P φ)
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Φ i)
    (hcomplete : MetricComplete P) [ConnectedSpace P.M]
    (f : C^∞⟮I, P.M; ℝ⟯) (σ : ℝ)
    (hsol : gradientRicciSoliton P.metric f σ) (hσ : 0 < σ)
    (hCN : CarrilloNiShrinkerZeroAVRStatement P.metric f σ) :
    isGaussianGradientRicciSoliton (E := E) P.metric f σ := by
  by_contra hnot
  have hc : RiemannianMetricComplete P.metric := ⟨MetricComplete.complete P hcomplete⟩
  apply pointed_limit_not_zero_volume_ratio_of_source_ball_lower Φ C hcanonical hcomplete
    (κ := v / (D+r₀+1)^Module.finrank ℝ E) (div_pos hv (pow_pos (by linarith) _))
    _ (zero_volume_ratio_of_nonGaussian_shrinker hc hsol hσ
      (length_rescaled_pointed_limit_ricci_nonneg X ℓ hℓ Φ C hcanonical hRic) hnot hCN P.basepoint)
  intro A hA
  have hs : ∀ᶠ i in atTop, ℓ (φ i)*A ≤ D+r₀+1 := by
    have ht := (hzero.comp hφ.tendsto_atTop).mul_const A
    have he : ∀ᶠ i in atTop, ℓ (φ i)*A < D+r₀+1 :=
      ht.eventually (gt_mem_nhds (by simpa using (show 0 < D+r₀+1 by linarith)))
    exact he.mono (fun _ hi => hi.le)
  filter_upwards [hs,hφ.tendsto_atTop.eventually hdist,hφ.tendsto_atTop.eventually hvolume]
    with i hi hd hvv
  exact length_rescaled_ball_lower_of_reference (X.obj (φ i)).metric (X.obj (φ i)).basepoint
    (w (φ i)) (hc_source (φ i)) (hRic (φ i)) hD hr₀ hv hd hvv (hℓ (φ i)) hA hi

end RicciFlow.VolumeDichotomy
