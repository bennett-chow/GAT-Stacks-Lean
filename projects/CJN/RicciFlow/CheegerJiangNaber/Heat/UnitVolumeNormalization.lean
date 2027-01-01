/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Heat.ReferenceMeasureNormalization
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! The normalization in source 4.15 uses actual positive finite unit-ball volume. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Complete smooth geometry supplies the normalization constant, with no
Ricci or uniform noncollapse assumption. The unit ball gets mass one and every
heat distribution is unchanged under the corresponding density conversion. -/
theorem PositiveHeatKernel.unitVolume_normalization (K : PositiveHeatKernel g)
    (hg : RiemannianMetricComplete g) (p : M) :
    let c := (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1)
    0 < c ∧ renormalizedRiemannianVolume g c (riemannianBallOf g p 1) = 1 ∧
      ∀ t : ℝ, ∀ x : M, (renormalizedRiemannianVolume g c).withDensity
        (fun y => ENNReal.ofReal (K.renormalizedDensity c t x y)) =
          kernelMeasure g K.density t x := by
  let c := (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1)
  have hm := riemannianBall_volume_ne_zero_ne_top g hg p (by norm_num : (0 : ℝ) < 1)
  have hc : 0 < c := ENNReal.toReal_pos hm.1 hm.2
  exact ⟨hc, renormalizedRiemannianVolume_unitBall g p hc,
    fun t x => K.renormalized_kernelMeasure hc t x⟩

end CheegerJiangNaber
