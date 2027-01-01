/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.BoundaryEnvelope
import RicciFlow.CheegerJiangNaber.Heat.KernelIntegration
import RicciFlow.Geometry.Comparison.CurvatureScaleVolume
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! The Gaussian cutoff-boundary estimate from actual pointwise heat estimates.
Kernel/cutoff construction and proof of the heat estimates remain separate. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrate the actual boundary density over its proved support and apply the
absolute curvature-scale volume bound. Positive finite volume is derived. -/
theorem EntropyCutoff.boundary_integral_abs_le_modelVolume
    (A : EntropyCutoff g p δ Ccut) (K : PositiveHeatKernel g) (hg : RiemannianMetricComplete g)
    {C t : ℝ} (hC : 0 ≤ C) (hCcut : 0 ≤ Ccut) (hδ : 0 < δ) (ht : 0 < t)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {x : M} (hx : x ∈ riemannianBallOf g p (δ⁻¹ / 2))
    (hlog : ∀ y ∈ riemannianBallOf g p (3 * δ⁻¹),
      GaussianLogBoundsAt g (Module.finrank ℝ E) K.density C t x y) :
    |∫ y, pointedEntropyDensity g (Module.finrank ℝ E) K.density t x y *
      laplacian (LeviCivita g) g A.value y ∂kernelMeasure g K.density t x| ≤
      entropyBoundaryEnvelope (Module.finrank ℝ E) C Ccut δ t *
        ((δ⁻¹) ^ Module.finrank ℝ E * modelVolume (-1) (Module.finrank ℝ E) 3) := by
  let μ := riemannianVolumeMeasure I M g
  let S := riemannianBallOf g p (3 * δ⁻¹)
  let F := fun y => pointedEntropyDensity g (Module.finrank ℝ E) K.density t x y *
    laplacian (LeviCivita g) g A.value y * K.density t x y
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_riemannianEDist g p) continuous_const).measurableSet
  have hfin : μ S < ⊤ :=
    (riemannianBall_volume_ne_zero_ne_top g hg p (by positivity : 0 < 3 * δ⁻¹)).2.lt_top
  have hzero : ∀ y, y ∉ S → F y = 0 := by
    intro y hy
    have hΔ : laplacian (LeviCivita g) g A.value y = 0 := by
      by_contra hh
      exact hy (A.laplacian_support_subset_triple hδ hh)
    simp only [F, hΔ, mul_zero, zero_mul]
  have hb := norm_setIntegral_le_of_norm_le_const_ae (f := F)
    (C := entropyBoundaryEnvelope (Module.finrank ℝ E) C Ccut δ t) hfin
    (ae_restrict_of_forall_mem hS (fun y _ => by
      simpa only [Real.norm_eq_abs] using
        A.boundary_integrand_abs_le K (Module.finrank ℝ E) hC hCcut hδ ht hx hlog y))
  have hV := curvatureScaleBall_volume_le_model g hg hδ (by norm_num : (0 : ℝ) < 3) hRic p
  have hE : 0 ≤ entropyBoundaryEnvelope (Module.finrank ℝ E) C Ccut δ t := by
    unfold entropyBoundaryEnvelope
    positivity
  rw [K.integral_kernelMeasure ht x]
  change |∫ y, F y ∂μ| ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact (show |∫ y in S, F y ∂μ| ≤ entropyBoundaryEnvelope (Module.finrank ℝ E) C Ccut δ t *
      μ.real S from by simpa only [Real.norm_eq_abs] using hb).trans
    (mul_le_mul_of_nonneg_left hV hE)

end CheegerJiangNaber
