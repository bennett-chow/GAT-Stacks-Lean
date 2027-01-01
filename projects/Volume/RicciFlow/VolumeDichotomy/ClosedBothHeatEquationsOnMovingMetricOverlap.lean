/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNativeHeatTermsInFixedMetricCoordinates
import RicciFlow.VolumeDichotomy.ClosedHeatAlongPhysicalSolitonTrajectories

/-! # The two heat equations in the metric at age one -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Geometry
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 4) ∞ N] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N]

/-- At a physical negative time, the native heat equation on a calibrated
trajectory becomes the forward weighted Laplacian in the unit metric. -/
theorem forward_heat_on_unit_metric_overlap (g : SmoothRiemannianMetric (𝓡 4) M)
    (h : ℝ → SmoothRiemannianMetric (𝓡 4) N) {c d t : ℝ} (cd : c ≤ d)
    (ht : t ∈ Ioo c d) (neg : t < 0) (u : ℝ → N → ℝ)
    (heat : IsHeatOn (RealTimeInterval.closed c d cd) (leviCivitaFamily h) u)
    (f : N → ℝ) (γ : ℝ → N) (k : M → N) (hk : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ k)
    (metric : localPullMetric (h t) k hk = scaleMetric (-t) (neg_pos.mpr neg) g)
    (x : M) (point : γ t = k x) (df : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f (k x))
    (velocity : HasMFDerivAt 𝓘(ℝ) (𝓡 4) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (h t) f (γ t)))) :
    HasDerivAt (fun s => u s (γ s))
      ((-t)⁻¹ * (laplacian (LeviCivita g) g (u t ∘ k) x -
        g.inner x (gradientFun g (u t ∘ k) x) (gradientFun g (f ∘ k) x))) t := by
  obtain ⟨lap,drift,_⟩ := native_heat_terms_on_scaled_model_overlap g (h t) k hk
    (-t) (neg_pos.mpr neg) metric (u t) f x isOpen_univ (mem_univ _)
    (heat.sliceSmooth t (Ioo_subset_Icc_self ht)).contMDiffOn df
  have rate := forward_heat_derivative_on_physical_soliton_trajectory h cd heat f γ ht velocity
  apply rate.congr_deriv
  rw [point,sliceLaplacian,lap,drift,mul_sub]

/-- For the conjugate solution the backward-age equation in the same unit metric
has positive potential-gradient drift and the negative scalar-curvature term. -/
theorem conjugate_heat_on_unit_metric_overlap (g : SmoothRiemannianMetric (𝓡 4) M)
    (h : ℝ → SmoothRiemannianMetric (𝓡 4) N) {c d a : ℝ} (ha : 0 < a) (ht : -a ∈ Ioo c d)
    {J : Set ℝ} (flow : IsRicciFlowOn h J) (inside : Ioo c d ⊆ J) (v : ℝ → N → ℝ)
    (heat : IsConjugateHeatOn h c d v) (f : N → ℝ) (γ : ℝ → N) (k : M → N)
    (hk : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ k)
    (metric : localPullMetric (h (-a)) k hk = scaleMetric a ha g)
    (x : M) (point : γ (-a) = k x) (df : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f (k x))
    (velocity : HasMFDerivAt 𝓘(ℝ) (𝓡 4) γ (-a)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (h (-a)) f (γ (-a))))) :
    HasDerivAt (fun s => v (-s) (γ (-s)))
      (a⁻¹ * (laplacian (LeviCivita g) g (v (-a) ∘ k) x +
        g.inner x (gradientFun g (v (-a) ∘ k) x) (gradientFun g (f ∘ k) x) -
        metricScalarAt g x * v (-a) (k x))) a := by
  obtain ⟨lap,drift,scalar⟩ := native_heat_terms_on_scaled_model_overlap g (h (-a)) k hk
    a ha metric (v (-a)) f x isOpen_univ (mem_univ _)
    (heat.sliceSmooth (-a) (Ioo_subset_Icc_self ht)).contMDiffOn df
  have rate := conjugate_heat_age_derivative_on_physical_soliton_trajectory h flow inside heat
    f γ ht velocity
  apply rate.congr_deriv
  dsimp only
  rw [point,sliceLaplacian,lap,drift,scalar]
  ring

end RicciFlow.VolumeDichotomy
