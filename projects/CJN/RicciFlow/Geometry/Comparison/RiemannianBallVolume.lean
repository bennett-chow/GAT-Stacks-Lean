/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SmoothBallVolumeContinuity
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Riemannian volume of metric spheres

Positive-radius ball volume is continuous on a complete connected smooth
Riemannian manifold. The proof uses the polar-coordinate theorem in the pinned
foundation. The first two public statements come from the CheegerColdingNaber
VolumeContinuity module. The null-shell result is used for weighted measures
at the lower endpoint of the singular-scale interval.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ENNReal Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual ball volume is continuous at every positive radius on a complete
connected smooth manifold of positive dimension. No curvature bound is required. -/
theorem continuousAt_riemannianBallOf_volume
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 < R) :
    ContinuousAt (fun r => riemannianVolumeMeasure I M g (riemannianBallOf g p r)) R := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  exact PDE.RicciFlow.Perelman.KappaSolutions.smooth_segBall_vol_cont g hEnorm p hR

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Positive-radius closed and open balls have equal actual Riemannian volume. -/
theorem riemannianClosedBallOf_volume_eq_ball
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 < R) :
    riemannianVolumeMeasure I M g (riemannianClosedBallOf g p R) =
      riemannianVolumeMeasure I M g (riemannianBallOf g p R) := by
  apply le_antisymm ?_ (measure_mono (show riemannianBallOf g p R ⊆
    riemannianClosedBallOf g p R from fun x hx =>
      (show riemannianEDistOf g p x < ENNReal.ofReal R from hx).le))
  have ht : Tendsto (fun r => riemannianVolumeMeasure I M g (riemannianBallOf g p r))
      (𝓝[>] R) (𝓝 (riemannianVolumeMeasure I M g (riemannianBallOf g p R))) :=
    (continuousAt_riemannianBallOf_volume g hg p hR).tendsto.mono_left inf_le_left
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  apply measure_mono
  intro x hx
  exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hR.trans hr)).mpr hr)

/-- Every positive-radius distance sphere has zero Riemannian volume.
The shell is formed using the distance of the supplied smooth metric. -/
theorem riemannianVolumeMeasure_closedBall_sdiff_ball
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 < R) :
    riemannianVolumeMeasure I M g (riemannianClosedBallOf g p R \ riemannianBallOf g p R) = 0 := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hsub : riemannianBallOf g p R ⊆ riemannianClosedBallOf g p R :=
    fun y h => (show riemannianEDistOf g p y < ENNReal.ofReal R from h).le
  have hopen : IsOpen (riemannianBallOf g p R) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hfin := (hg.closedEBall_isCompact p R).measure_lt_top (μ := riemannianVolumeMeasure I M g)
  rw [measure_sdiff hsub hopen.nullMeasurableSet (lt_of_le_of_lt (measure_mono hsub) hfin).ne,
    riemannianClosedBallOf_volume_eq_ball g hg p hR, tsub_self]

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
