/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.VolumeRateNaturality
import RicciFlow.Geometry.Metric.Family.TimeCoefficients
import RicciFlow.Geometry.Metric.CoreAnalyticTransport

/-! # The same core map preserves the actual endpoint volume rate -/

noncomputable section
open Set Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Metric
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [I.Boundaryless] [J.Boundaryless] in
/-- Exact core metric agreement for the same fixed diffeomorphism identifies
actual volume rates throughout the original closed slab, including its endpoints.
The target family need satisfy no equation outside the core. -/
theorem volumeRateWithin_core_eq
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hG : LocallySmoothOn G (Icc a b))
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : ∀ r ∈ Icc a b,
      Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ = (g r).restrictOpen U)
    (x : U) :
    volumeRateWithin g a b t (x : M) = volumeRateWithin G a b t (Φ x).val := by
  let e : TangentSpace I (x : M) ≃ₗ[ℝ] TangentSpace J (Φ x).val :=
    (Diffeomorph.mfderivToContinuousLinearEquiv Φ (by decide) x).toLinearEquiv
  have he (v : TangentSpace I (x : M)) : e v = mfderiv I J Φ x v := by
    exact congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace J (Φ x) => f v)
      (Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Φ) (x := x) (by decide))
  apply volumeRateWithin_eq_of_fiber_equiv g G ht hab x.val (Φ x).val e
  · intro v w
    exact ((hG.contDiffOn_inner (Φ x).val v w).differentiableOn (by simp)) t ht
  · intro r hr v w
    have hh := congrArg (fun m : SmoothRiemannianMetric I U => m.inner x v w) (hmetric r hr)
    erw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
      SmoothRiemannianMetric.restrictOpen_inner] at hh
    rw [he, he]
    exact hh.symm
end RicciFlow.Geometry.Metric
