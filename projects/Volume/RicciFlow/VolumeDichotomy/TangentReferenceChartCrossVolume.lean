/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentReferenceChartVolume
import RicciFlow.VolumeDichotomy.TangentMovingVolumeContinuity
import DifferentialGeometry.Geometry.Measure.LocalIsometry

/-! A fixed genuine regular-chart core produces a positive-volume reference
ball in the actual complete good slices. Moving-volume continuity and actual
local-isometry volume transport are proved inputs of the pinned library;
no source-ball volume lower bound is assumed. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Measure RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology ENNReal
universe u uE uH
namespace RicciFlow.VolumeDichotomy
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) : BorelSpace P.M := ⟨rfl⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {Jmodel : ModelWithCorners ℝ F K} [Jmodel.Boundaryless]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Actual local-isometry volume transport allows distinct chart and slice models. -/
theorem eventually_reference_ball_volume_lower_of_cross_chart
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : LocallySmoothOn g J) (hJ : IsCompact J) {a : ℝ} (ha : a ∈ J)
    (p : M) {K : Set M} (hK : IsCompact K) (hKp : K ∈ 𝓝 p)
    (time : ℕ → ℝ) (htime : Tendsto time atTop (𝓝 a)) (hmem : ∀ᶠ i in atTop, time i ∈ J)
    (X : PointedRiemannianSeq.{u} Jmodel) (w : ∀ i, (X.obj i).M)
    (ι : ∀ i, M → (X.obj i).M)
    (hι : ∀ᶠ i in atTop, IsLocalDiffeomorph I Jmodel ∞ (ι i))
    (hinj : ∀ᶠ i in atTop, Function.Injective (ι i))
    (hmetric : ∀ᶠ i in atTop, ∀ x, ∀ v u : TangentSpace I x,
      (g (time i)).inner x v u = (X.obj i).metric.inner (ι i x)
        (mfderiv I Jmodel (ι i) x v) (mfderiv I Jmodel (ι i) x u))
    (r : ℝ) (himage : ∀ᶠ i in atTop,
      ι i '' K ⊆ riemannianBallOf (X.obj i).metric (w i) r) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal v ≤ riemannianVolumeMeasure Jmodel (X.obj i).M (X.obj i).metric
        (riemannianBallOf (X.obj i).metric (w i) r) := by
  obtain ⟨v,hv,hvol⟩ := eventually_compact_reference_volume_lower
    g hg hJ ha p hK hKp time htime hmem
  refine ⟨v,hv,?_⟩
  filter_upwards [hvol,himage,hι,hinj,hmetric] with i hi him hlocal hin hiMet
  have he := riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (g (time i)) (X.obj i).metric (ι i) hlocal hin hiMet hK.measurableSet
  exact hi.trans (he.trans_le (measure_mono him))

end RicciFlow.VolumeDichotomy
