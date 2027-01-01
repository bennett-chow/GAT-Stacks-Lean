/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.EuclideanModel
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean models from arbitrary inner-product targets

An actual global Euclidean identification may take values in any finite
dimensional real inner-product space. Its orthonormal coordinate map gives
the existing Euclidean metric model without changing the source metric.
The construction retains the actual composed diffeomorphism.
-/

set_option autoImplicit false
noncomputable section

open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A linear isometry between different model spaces preserves their
actual Euclidean metrics under the cross-model pullback. -/
theorem LinearIsometryEquiv.pullbackMetricCross_euclidean (e : V ≃ₗᵢ[ℝ] W) :
    Diffeomorph.pullbackMetricCross (euclideanMetric (E := W))
      e.toContinuousLinearEquiv.toDiffeomorph = euclideanMetric (E := V) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetricCross_inner, euclideanMetric_inner, euclideanMetric_inner]
  change @inner ℝ W _
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) (e : V → W) x v : W)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) (e : V → W) x w : W) =
    @inner ℝ V _ v w
  rw [mfderiv_eq_fderiv]
  change @inner ℝ W _
      ((fderiv ℝ e.toContinuousLinearEquiv.toContinuousLinearMap x) v)
      ((fderiv ℝ e.toContinuousLinearEquiv.toContinuousLinearMap x) w) =
    @inner ℝ V _ v w
  rw [ContinuousLinearMap.fderiv]
  exact e.inner_map_map v w

end DifferentialGeometry

namespace RicciFlow.Geometry.Metric.EuclideanMetricModel

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Express a given Euclidean diffeomorphism in orthonormal coordinates.
The source metric and the actual global map are preserved by composition;
no positive-dimension, connectedness or completeness hypothesis is added. -/
def ofEuclideanDiffeomorph (g : SmoothRiemannianMetric I M)
    (Phi : M ≃ₘ⟮I, 𝓘(ℝ, V)⟯ V)
    (hPhi : Diffeomorph.pullbackMetricCross euclideanMetric Phi = g) :
    EuclideanMetricModel g (Module.finrank ℝ V) where
  equiv := Phi.trans (stdOrthonormalBasis ℝ V).repr.toContinuousLinearEquiv.toDiffeomorph
  metric_eq := by
    rw [← Diffeomorph.pullbackMetricCross_trans,
      LinearIsometryEquiv.pullbackMetricCross_euclidean, hPhi]

/-- The constructed Euclidean model uses exactly the given map followed
by the standard orthonormal coordinate isometry. -/
@[simp] theorem ofEuclideanDiffeomorph_equiv_apply (g : SmoothRiemannianMetric I M)
    (Phi : M ≃ₘ⟮I, 𝓘(ℝ, V)⟯ V)
    (hPhi : Diffeomorph.pullbackMetricCross euclideanMetric Phi = g) (x : M) :
    (ofEuclideanDiffeomorph g Phi hPhi).equiv x = (stdOrthonormalBasis ℝ V).repr (Phi x) :=
  rfl

end RicciFlow.Geometry.Metric.EuclideanMetricModel
