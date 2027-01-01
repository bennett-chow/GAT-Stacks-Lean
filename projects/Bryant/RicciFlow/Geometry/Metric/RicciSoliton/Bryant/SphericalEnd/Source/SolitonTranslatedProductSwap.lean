/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Metric.Pullback.Product

/-! # Intrinsic product distances under interchange of the link and the axis -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff
namespace BryantBlueprint.SteadyTranslation
variable {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- Swapping the ordered factors preserves the full intrinsic Riemannian distance. -/
theorem riemannianEDistOf_prod_swap (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (x y : M × N) :
    riemannianEDistOf (h.prod g) x.swap y.swap = riemannianEDistOf (g.prod h) x y := by
  let e := _root_.Diffeomorph.prodComm I J M N ∞
  have hd (x : M × N) (v : TangentSpace (I.prod J) x) :
      mfderiv (I.prod J) (J.prod I) e x v = (v.2,v.1) := by
    have hh := ((hasMFDerivAt_snd (I := I) (I' := J) x).prodMk (hasMFDerivAt_fst x)).mfderiv
    exact congrArg (fun L : E × F →L[ℝ] F × E => L v) hh
  have he : DifferentialGeometry.Diffeomorph.pullbackMetricCross (h.prod g) e = g.prod h := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner,hd,hd]
    exact (SmoothRiemannianMetric.prod_inner h g (e x) (v.2,v.1) (w.2,w.1)).trans
      ((add_comm _ _).trans (SmoothRiemannianMetric.prod_inner g h x v w).symm)
  have hh := Metric.edistOf_pullbackMetricCross (h.prod g) e x y
  rw [he] at hh
  exact hh.symm

end BryantBlueprint.SteadyTranslation
