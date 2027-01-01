/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SurfaceCurvatureNeighborhoodNormed
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import Mathlib.Geometry.Manifold.Metrizable

/-! # Bounded scalar curvature from finite total surface curvature

Finite total scalar-curvature measure is the precise established
Gauss–Bonnet/Cohn–Vossen input. The curvature-scale neighborhoods and their
positive mass are proved from the actual scalar differential bound and actual
spatial noncollapse. No scalar bound or ordinary global flow is assumed.
-/
noncomputable section
open Bundle Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Positive scalar on a complete connected surface is bounded if its total
scalar-curvature measure is finite, its scalar differential has the geometric
S^(3/2) bound and it is spatially noncollapsed. -/
theorem surface_scalar_bounded_of_finite_total_curvature_normed
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    (hcomplete : RiemannianMetricComplete g) {η κ : ℝ}
    (hη : 0 < η) (hηtwo : 2 ≤ η) (hκ : 0 < κ)
    (hpos : ∀ x, 0 < metricScalarAt g x)
    (hgrad : ∀ x (v : TangentSpace I x),
      |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) (metricScalarAt g) x v)| ≤
        η * metricScalarAt g x * Real.sqrt (metricScalarAt g x) *
          Real.sqrt (g.inner x v v))
    (hnc : SpatialScalarNoncollapse g κ)
    [IsFiniteMeasure ((riemannianVolumeMeasure I M g).withDensity
      (fun z => ENNReal.ofReal (metricScalarAt g z)))] (p : M) :
    ∃ B : ℝ, ∀ x, metricScalarAt g x ≤ B := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  let : MetricSpace M := riemMetricSpace (I := I) (M := M)
  let : ProperSpace M := properSpace_riemMetric_of_complete_metric g hcomplete
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := (riemannianVolumeMeasure I M g).withDensity
    (fun z => ENNReal.ofReal (metricScalarAt g z))
  have hε : 0 < ENNReal.ofReal ((4/9:ℝ) * (κ / η ^ 2)) :=
    ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (div_pos hκ (sq_pos_of_pos hη)))
  apply surface_scalar_bounded_of_finite_curvature_mass μ (metricScalarAt g)
    (metricScalar_smooth g).continuous p 1 _ hε
  intro x hx
  obtain ⟨A,hA,hsub,hmass⟩ := surface_curvature_scale_mass_normed g hdim hη hηtwo hκ.le
    hpos hgrad hnc x hx
  apply hmass.trans (measure_mono (hsub.trans ?_))
  intro y hy
  change dist y x < 1
  rw [dist_comm,riemMetric_dist_eq_of_complete_metric g hcomplete x y]
  change (riemannianEDistOf g x y).toReal < 1
  have hfin := riemannianEDistOf_ne_top g x y
  change riemannianEDistOf g x y < ENNReal.ofReal 1 at hy
  have hh := (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr
    (show riemannianEDistOf g x y < 1 by simpa only [ENNReal.ofReal_one] using hy)
  simpa only [ENNReal.toReal_one] using hh

end RicciFlow.VolumeDichotomy
