/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointPullback
import RicciFlow.Geometry.Metric.Family.VolumeRateNaturality
import RicciFlow.Geometry.Metric.Family.TimeCoefficients
import RicciFlow.Geometry.Measure.Pullback
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback

/-! # Actual heat geometry under a cross-model diffeomorphism

The manifolds, model vector spaces and chart targets may all differ. The
metric is the genuine pullback, and time is unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [FiniteDimensional ℝ F] [T2Space N] in
/-- Actual local endpoint witnesses survive a cross-model metric pullback. -/
theorem MetricFamilyLocallySmoothOn.pullbackCross [I.Boundaryless]
    {g : ℝ → SmoothRiemannianMetric J N} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a < b)
    (Φ : M ≃ₘ⟮I, J⟯ N) :
    MetricFamilyLocallySmoothOn (fun t => Diffeomorph.pullbackMetricCross (g t) Φ) a b := by
  apply RicciFlow.Geometry.Metric.Family.locallySmoothOn_of_pullback_inner
    g hab hg (fun t => Diffeomorph.pullbackMetricCross (g t) Φ) Φ Φ.contMDiff
  intro t _ x v w
  exact Diffeomorph.pullbackMetricCross_inner (g t) Φ x v w

omit [T2Space N] in
/-- A fixed cross-model diffeomorphism preserves the endpoint-safe volume rate. -/
theorem volumeRateWithin_pullbackCross
    {g : ℝ → SmoothRiemannianMetric J N} {a b t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a < b) (ht : t ∈ Icc a b)
    (Φ : M ≃ₘ⟮I, J⟯ N) (x : M) :
    volumeRateWithin (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) a b t x =
      volumeRateWithin g a b t (Φ x) := by
  let L := Φ.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0) x
  apply RicciFlow.Geometry.Metric.Family.volumeRateWithin_eq_of_fiber_equiv
    _ g ht hab x (Φ x) L.toLinearEquiv
  · intro v w
    exact ((RicciFlow.Geometry.Metric.Family.LocallySmoothOn.contDiffOn_inner hg
      (Φ x) v w).differentiableOn (by simp)) t ht
  · intro r _ v w
    have hL : (L : TangentSpace I x →L[ℝ] TangentSpace J (Φ x)) = mfderiv I J Φ x :=
      Φ.mfderivToContinuousLinearEquiv_coe (by simp)
    have hv := congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace J (Φ x) => A v) hL
    have hw := congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace J (Φ x) => A w) hL
    change L v = mfderiv I J Φ x v at hv
    change L w = mfderiv I J Φ x w at hw
    change (Diffeomorph.pullbackMetricCross (g r) Φ).inner x v w =
      (g r).inner (Φ x) (L v) (L w)
    rw [hv, hw]
    exact Diffeomorph.pullbackMetricCross_inner (g r) Φ x v w

/-- The actual slice Laplacian intertwines composition with the diffeomorphism. -/
theorem sliceLaplacian_pullbackCross [I.Boundaryless] [J.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (t : ℝ)
    {f : N → ℝ} {x : M} (hf : ContMDiffAt J 𝓘(ℝ, ℝ) 2 f (Φ x)) :
    sliceLaplacian (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) t (f ∘ Φ) x =
      sliceLaplacian g t f (Φ x) :=
  laplacian_pullbackCross (g t) Φ hf

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Change of variables for the actual source volume. No integrability premise
is necessary for equality of the total Bochner integrals under this bijection. -/
theorem integral_sliceVolume_pullbackCross [I.Boundaryless]
    [CompactSpace M] [CompactSpace N]
    (g : ℝ → SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (t : ℝ) (f : N → ℝ) :
    (∫ x, f (Φ x) ∂sliceVolume (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) t) =
      ∫ y, f y ∂sliceVolume g t :=
  (Diffeomorph.measurePreserving_pullbackMetricCross (g t) Φ).integral_comp
    Φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding f

end RicciFlow.Analysis.Heat.Evolving
