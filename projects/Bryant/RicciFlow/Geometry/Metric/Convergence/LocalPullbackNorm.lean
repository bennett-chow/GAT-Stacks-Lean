/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # Fiber tensor norms under local pullback between different manifold models

Transport an orthonormal basis by the differential of the local diffeomorphism
and evaluate the Hilbert–Schmidt sum in the two bases. The argument also applies
when a Cartesian chart presents a metric on a product manifold.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Tensor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

omit [T2Space N] in
/-- For a related pair of covariant tensors of any rank the norms agree at
corresponding points, including for distinct smooth manifold models. -/
theorem normSq0S_localPullMetric_cross (g : SmoothRiemannianMetric J N) (u : M → N)
    (hu : IsLocalDiffeomorph I J ∞ u) (x : M) {r : ℕ} (A : Tensor0SSpace r I x)
    (B : Tensor0SSpace r J (u x))
    (hAB : ∀ v, A v = B (fun j => mfderiv I J u x (v j))) :
    normSq0S (localPullMetric g u hu) x r A = normSq0S g (u x) r B := by
  classical
  let G := localPullMetric g u hu
  obtain ⟨b,hb⟩ := exists_orthonormal_basis G x
  let d := hu.mfderivToContinuousLinearEquiv (by simp) x
  let c := b.map d.toLinearEquiv
  have he (j) : c j = mfderiv I J u x (b j) := by
    change (b.map d.toLinearEquiv) j = _
    rw [Module.Basis.map_apply]
    exact congrArg (fun a : TangentSpace I x →L[ℝ] TangentSpace J (u x) => a (b j))
      (hu.mfderivToContinuousLinearEquiv_coe (x := x) (by simp))
  have hc (i j) : g.inner (u x) (c i) (c j) = if i = j then (1 : ℝ) else 0 := by
    rw [he,he,← localPullMetric_inner g u hu]
    exact hb i j
  rw [normSq0S_identity_eq_sum_sq G x r b (metricInverseInBasis_of_orthonormal G b hb),
    normSq0S_identity_eq_sum_sq g (u x) r c (metricInverseInBasis_of_orthonormal g c hc)]
  refine Finset.sum_congr rfl fun v _ => congrArg (fun a : ℝ => a ^ 2) ?_
  change A (fun j => b (v j)) = B (fun j => c (v j))
  simpa only [he] using hAB (fun j => b (v j))

end DifferentialGeometry.Geometry.Tensor
