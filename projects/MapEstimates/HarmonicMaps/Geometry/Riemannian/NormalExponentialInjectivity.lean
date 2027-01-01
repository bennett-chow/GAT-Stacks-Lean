/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Comparison.InjectivityRadius.Basic


/-! # Framed and metric exponential injectivity -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Framed exponential injectivity is precisely injectivity on the ball in the
actual tangent metric, with the identical radius. -/
theorem injOn_framedExpMap_iff
    (g : SmoothRiemannianMetric I M) (p : M) (R : ℝ) :
    InjOn (framedExpMap g p) (Metric.ball (0 : E) R) ↔
      InjOn (expMap g p)
        {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R} := by
  constructor
  · intro h v hv w hw heq
    obtain ⟨z, rfl⟩ := (normalFrame g p).surjective v
    obtain ⟨z', rfl⟩ := (normalFrame g p).surjective w
    apply congrArg (normalFrame g p)
    apply h
    · simpa only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, normalFrame_sqrt] using hv
    · simpa only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, normalFrame_sqrt] using hw
    · exact heq
  · intro h z hz w hw heq
    apply (normalFrame g p).injective
    apply h
    · simpa only [Set.mem_ofPred_eq, normalFrame_sqrt, Metric.mem_ball, dist_zero_right] using hz
    · simpa only [Set.mem_ofPred_eq, normalFrame_sqrt, Metric.mem_ball, dist_zero_right] using hw
    · exact heq


end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
