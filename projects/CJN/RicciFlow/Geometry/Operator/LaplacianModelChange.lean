/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.ModelChange
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback

/-!
# The geometric scalar Laplacian is unchanged by a linear change of model

The actual metric is transported by the identity diffeomorphism, and the
Laplacian identity follows from cross-model pullback naturality.
-/
noncomputable section
open Manifold Bundle Set
open scoped _root_.Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem laplacian_transContinuousLinearEquiv
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (x : M) :
    laplacian (LeviCivita (g.transContinuousLinearEquiv e)) (g.transContinuousLinearEquiv e) f x =
      laplacian (LeviCivita g) g f x := by
  let Φ := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm
  exact laplacian_pullbackCross g Φ (hf x)
end DifferentialGeometry.Geometry.Operator
