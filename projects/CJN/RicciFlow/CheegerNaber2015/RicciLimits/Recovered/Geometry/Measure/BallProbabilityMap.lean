/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Actual closed-ball masses through the original conditional-volume isometries. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
open _root_.Metric Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The actual ambient closed-ball mass is normalized volume of its intersection
with the reference ball, including centers at the boundary. -/
theorem map_riemannianBallProbability_closedBall_inter
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : riemannianClosedBallOf g o R → Z)
    (he : ∀ x y, edist (e x) (e y) = riemannianEDistOf g (x : M) (y : M))
    (x : riemannianClosedBallOf g o R) :
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    ((riemannianBallProbability g hg o R hR).map e : Measure Z) (closedBall (e x) a) =
      (riemannianVolumeMeasure I M g (riemannianBallOf g o R))⁻¹ *
        riemannianVolumeMeasure I M g
          (riemannianBallOf g o R ∩ riemannianBallOf g (x : M) a) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hed (x y : M) : edist x y = riemannianEDistOf g x y :=
    IsRiemannianManifold.out (I := I) x y
  have heiso : Isometry e := fun x y => (he x y).trans (hed x y).symm
  dsimp only
  rw [ProbabilityMeasure.map_apply' _ heiso.continuous.measurable.aemeasurable
    measurableSet_closedBall]
  have hpre : e ⁻¹' closedBall (e x) a =
      (Subtype.val : riemannianClosedBallOf g o R → M) ⁻¹'
        riemannianClosedBallOf g (x : M) a := by
    ext y
    change dist (e y) (e x) ≤ a ↔ riemannianEDistOf g (x : M) y ≤ ENNReal.ofReal a
    rw [← edist_le_ofReal ha.le, he, riemannianEDistOf_comm]
  rw [hpre]
  have hmap := congrArg (fun μ : Measure M => μ (riemannianClosedBallOf g (x : M) a))
    (map_subtype_riemannianBallProbability g hg o R hR)
  have hclosed : MeasurableSet (riemannianClosedBallOf g (x : M) a) :=
    (isClosed_le (continuous_riemannianEDist g (x : M)) continuous_const).measurableSet
  rw [Measure.map_apply measurable_subtype_coe hclosed] at hmap
  have hopen : MeasurableSet (riemannianBallOf g o R) :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  rw [hmap, ProbabilityTheory.cond_apply hopen]
  congr 1
  have hmass := (riemannianVolumeMeasure I M g).measure_inter_eq_of_measure_eq hopen
    (riemannianClosedBallOf_volume_eq_ball g hg (x : M) ha).symm
    (show riemannianBallOf g (x : M) a ⊆ riemannianClosedBallOf g (x : M) a from
      fun y hy => (show riemannianEDistOf g (x : M) y < ENNReal.ofReal a from hy).le)
    (riemannianBall_volume_ne_zero_ne_top g hg (x : M) ha).2
  simpa only [inter_comm] using hmass.symm

/-- The original isometry computes the mass of an ambient closed ball as full
source-ball volume divided by the reference volume, when the full closed source
ball lies inside the open conditioning ball. -/
theorem map_riemannianBallProbability_closedBall_of_subset
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : riemannianClosedBallOf g o R → Z)
    (he : ∀ x y, edist (e x) (e y) = riemannianEDistOf g (x : M) (y : M))
    (x : riemannianClosedBallOf g o R)
    (hsub : riemannianClosedBallOf g (x : M) a ⊆ riemannianBallOf g o R) :
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    ((riemannianBallProbability g hg o R hR).map e : Measure Z) (closedBall (e x) a) =
      (riemannianVolumeMeasure I M g (riemannianBallOf g o R))⁻¹ *
        riemannianVolumeMeasure I M g (riemannianBallOf g (x : M) a) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  rw [map_riemannianBallProbability_closedBall_inter g hg o hR ha e he x]
  have hsub' : riemannianBallOf g (x : M) a ⊆ riemannianBallOf g o R := by
    intro y hy
    exact hsub (show riemannianEDistOf g (x : M) y ≤ ENNReal.ofReal a from hy.le)
  rw [inter_eq_right.mpr hsub']

end DifferentialGeometry
