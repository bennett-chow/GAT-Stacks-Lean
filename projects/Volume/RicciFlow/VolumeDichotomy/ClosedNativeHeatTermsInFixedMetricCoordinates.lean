/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
import DifferentialGeometry.Geometry.Operator.Scaling

/-! # Pulling the native heat terms into a fixed metric model on the regular overlap -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 4) ∞ N] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N]

/-- For the local map from the metric model into the native regular slice, the
Laplacian, drift pairing and scalar curvature are the inverse age times their
fixed-model values. Only the native solution on an open neighborhood enters. -/
theorem native_heat_terms_on_scaled_model_overlap (g : SmoothRiemannianMetric (𝓡 4) M)
    (h : SmoothRiemannianMetric (𝓡 4) N) (k : M → N) (hk : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ k)
    (a : ℝ) (ha : 0 < a) (metric : localPullMetric h k hk = scaleMetric a ha g)
    (u f : N → ℝ) (x : M) {U : Set N} (op : IsOpen U) (inside : k x ∈ U)
    (smooth : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ u U) (df : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f (k x)) :
    laplacian (LeviCivita h) h u (k x) = a⁻¹ * laplacian (LeviCivita g) g (u ∘ k) x ∧
      h.inner (k x) (gradientFun h u (k x)) (gradientFun h f (k x)) =
        a⁻¹ * g.inner x (gradientFun g (u ∘ k) x) (gradientFun g (f ∘ k) x) ∧
      metricScalarAt h (k x) = a⁻¹ * metricScalarAt g x := by
  have native := smooth.contMDiffAt (op.mem_nhds inside)
  have pull := native.comp x hk.contMDiff.contMDiffAt
  have lap := laplacian_localPull_of_contMDiffOn h k hk op smooth x inside
  have lc : LeviCivita (scaleMetric a ha g) = LeviCivita g := lcConn_scaleMetric a ha g
  rw [metric,lc,laplacian_scaleMetric a ha (LeviCivita g) g
    ((gradientFun_contMDiffAt g pull).mdifferentiableAt (by simp))] at lap
  have scalar := metricScalarAt_localPull h k hk x
  rw [metric,metricScalarAt_scaleMetric] at scalar
  refine ⟨lap.symm,?_,scalar.symm⟩
  let m := localPullMetric h k hk
  have pair : m.inner x (gradientFun m (u ∘ k) x) (gradientFun m (f ∘ k) x) =
      h.inner (k x) (gradientFun h u (k x)) (gradientFun h f (k x)) := by
    rw [gradientFun_localPull h k hk u x (native.mdifferentiableAt (by simp)),
      gradientFun_localPull h k hk f x df,localPullMetric_inner,
      ← hk.mfderivToContinuousLinearEquiv_coe (by simp)]
    simp
  dsimp only [m] at pair
  rw [metric,inner_gradientFun,gradientFun_scale,map_smul] at pair
  rw [inner_gradientFun g]
  exact pair.symm

end RicciFlow.VolumeDichotomy
