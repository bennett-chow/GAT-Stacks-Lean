/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentGoodSlice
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

omit [CompleteSpace E] [I.Boundaryless] in
/-- A compact neighborhood has uniformly positive actual volume along every
sequence of times approaching an admitted time of a smooth metric family. -/
theorem eventually_compact_reference_volume_lower
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : LocallySmoothOn g J) (hJ : IsCompact J) {a : ℝ} (ha : a ∈ J)
    (p : M) {K : Set M} (hK : IsCompact K) (hKp : K ∈ 𝓝 p)
    (time : ℕ → ℝ) (htime : Tendsto time atTop (𝓝 a)) (hmem : ∀ᶠ i in atTop, time i ∈ J) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal v ≤ riemannianVolumeMeasure I M (g (time i)) K := by
  let μ := riemannianVolumeMeasure I M (g a)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g a)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g a)
  have hp : 0 < μ.real K := ENNReal.toReal_pos
    (Measure.measure_pos_of_mem_nhds μ hKp).ne' hK.measure_ne_top
  have hc := tangent_continuousOn_setIntegral_moving_volume_compact hg hJ (g a) hK
    (F := fun _ _ => (1 : ℝ)) continuousOn_const
  have hc' : ContinuousOn (fun t => (riemannianVolumeMeasure I M (g t)).real K) J := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using hc
  have ht : Tendsto time atTop (𝓝[J] a) := tendsto_nhdsWithin_iff.mpr ⟨htime,hmem⟩
  have hl := (hc' a ha).tendsto.comp ht
  have he : ∀ᶠ i in atTop, μ.real K / 2 < (riemannianVolumeMeasure I M (g (time i))).real K :=
    hl.eventually (lt_mem_nhds (by change μ.real K / 2 < μ.real K; linarith))
  refine ⟨μ.real K / 2, half_pos hp, ?_⟩
  filter_upwards [he] with i hi
  have hf : riemannianVolumeMeasure I M (g (time i)) K ≠ (∞ : ℝ≥0∞) := by
    let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M (g (time i))) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g (time i))
    exact hK.measure_ne_top
  exact (ENNReal.ofReal_le_ofReal hi.le).trans_eq (ENNReal.ofReal_toReal hf)

omit [CompleteSpace E] in
/-- Genuine regular-chart embeddings into the actual good slices transport
that positive compact-core volume to fixed-radius reference balls. The sole
local geometric bound is that the actual chart core lies in the stated ball. -/
theorem eventually_reference_ball_volume_lower_of_regular_chart
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : LocallySmoothOn g J) (hJ : IsCompact J) {a : ℝ} (ha : a ∈ J)
    (p : M) {K : Set M} (hK : IsCompact K) (hKp : K ∈ 𝓝 p)
    (time : ℕ → ℝ) (htime : Tendsto time atTop (𝓝 a)) (hmem : ∀ᶠ i in atTop, time i ∈ J)
    (X : PointedRiemannianSeq.{u, uE, uH} I) (w : ∀ i, (X.obj i).M)
    (ι : ∀ i, M → (X.obj i).M)
    (hι : ∀ᶠ i in atTop, IsLocalDiffeomorph I I ∞ (ι i))
    (hinj : ∀ᶠ i in atTop, Function.Injective (ι i))
    (hmetric : ∀ᶠ i in atTop, ∀ x, ∀ v u : TangentSpace I x,
      (g (time i)).inner x v u = (X.obj i).metric.inner (ι i x)
        (mfderiv I I (ι i) x v) (mfderiv I I (ι i) x u))
    (r : ℝ) (himage : ∀ᶠ i in atTop,
      ι i '' K ⊆ riemannianBallOf (X.obj i).metric (w i) r) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal v ≤ riemannianVolumeMeasure I (X.obj i).M (X.obj i).metric
        (riemannianBallOf (X.obj i).metric (w i) r) := by
  obtain ⟨v,hv,hvol⟩ := eventually_compact_reference_volume_lower
    g hg hJ ha p hK hKp time htime hmem
  refine ⟨v,hv,?_⟩
  filter_upwards [hvol,himage,hι,hinj,hmetric] with i hi him hlocal hin hiMet
  have he := riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (g (time i)) (X.obj i).metric (ι i) hlocal hin hiMet hK.measurableSet
  exact hi.trans (he.trans_le (measure_mono him))

end RicciFlow.VolumeDichotomy
