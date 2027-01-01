/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Analysis.Calculus.PositiveAffineTime
import RicciFlow.Geometry.Metric.Family.ParabolicScaling
import RicciFlow.Geometry.Integration.DensityScaling
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling
import DifferentialGeometry.Geometry.Operator.LaplacianLinearity
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-!
# Actual metric, measure and evolution under parabolic scaling

The exact affine time change transports the original local endpoint metric
witnesses. Its constant spatial scaling acts on the actual volume and scalar
Laplacian. The explicit inverse volume density factor cancels in the genuine
kernel evolution, including the identity at equal time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Calculus RicciFlow.Geometry.Integration
open scoped ContDiff Topology Manifold ENNReal
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- The exact original local endpoint metric hypothesis survives the physical
positive time and metric rescaling, on the exact rescaled closed slab. -/
theorem rescaledMetricFamily_locallySmooth
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    MetricFamilyLocallySmoothOn (rescaledMetricFamily g c hc t₀)
      (c * (a - t₀)) (c * (b - t₀)) := by
  have h := RicciFlow.Geometry.Metric.Family.LocallySmoothOn.parabolic
    (show RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b) from hg) c hc t₀
  change RicciFlow.Geometry.Metric.Family.LocallySmoothOn (rescaledMetricFamily g c hc t₀)
    ((parabolicTime c hc t₀).symm ⁻¹' Icc a b) at h
  change RicciFlow.Geometry.Metric.Family.LocallySmoothOn (rescaledMetricFamily g c hc t₀)
    (Icc (c * (a - t₀)) (c * (b - t₀)))
  simpa only [OrderIso.preimage_Icc, OrderIso.symm_symm, parabolicTime_apply] using h

/-- The actual Riemannian volume has its exact dimensional scaling factor. -/
theorem sliceVolume_rescaledMetricFamily
    (g : ℝ → SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (t₀ t : ℝ) :
    sliceVolume (rescaledMetricFamily g c hc t₀) t =
      ENNReal.ofReal (Real.sqrt c) ^ Module.finrank ℝ E • sliceVolume g (t₀ + t / c) :=
  volume_scaleMetric c hc (g (t₀ + t / c))

/-- Genuine integrability survives the inverse-volume scaling of the density. -/
theorem integrable_inverseVolume_rescaled
    (g : ℝ → SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (t₀ t : ℝ)
    {v : M → ℝ} (hv : Integrable v (sliceVolume g (t₀ + t / c))) :
    Integrable (fun x => c ^ (-(Module.finrank ℝ E : ℝ) / 2) * v x)
      (sliceVolume (rescaledMetricFamily g c hc t₀) t) := by
  rw [sliceVolume_rescaledMetricFamily]
  exact (hv.const_mul _).smul_measure (ENNReal.pow_ne_top (by simp))

/-- Exact cancellation in the actual whole-manifold signed density integral. -/
theorem integral_inverseVolume_rescaled
    (g : ℝ → SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (t₀ t : ℝ) (v : M → ℝ) :
    (∫ x, c ^ (-(Module.finrank ℝ E : ℝ) / 2) * v x
      ∂sliceVolume (rescaledMetricFamily g c hc t₀) t) =
      ∫ x, v x ∂sliceVolume g (t₀ + t / c) := by
  simpa only [setIntegral_univ, sliceVolume, rescaledMetricFamily] using
    setIntegral_inverse_volume_scaled_density (g (t₀ + t / c)) hc v univ

/-- The exact rescaled evolution is the original evolution at the inverse
physical times. The equality also includes the explicit equal-time identity. -/
theorem kernelEvolution_rescaled
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (c : ℝ) (hc : 0 < c) (t₀ s t : ℝ) (φ : M → ℝ) (x : M) :
    kernelEvolution (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀) s φ t x =
        kernelEvolution g K (t₀ + s / c) φ (t₀ + t / c) x := by
  have hiff : t₀ + t / c = t₀ + s / c ↔ t = s :=
    (parabolicTime c hc t₀).symm.injective.eq_iff
  by_cases hts : t = s
  · simp only [kernelEvolution, hts, ite_true]
  · simp only [kernelEvolution, ite_eq_right hts, ite_eq_right (mt hiff.mp hts),
      rescaledKernel, mul_assoc]
    exact integral_inverseVolume_rescaled g c hc t₀ s
      (fun y => K x (t₀ + t / c) y (t₀ + s / c) * φ y)

omit [T2Space M] [CompactSpace M] in
/-- The actual Levi-Civita scalar Laplacian scales reciprocally on the original
finite C2 class; no smooth replacement of a uniqueness-class function is used. -/
theorem sliceLaplacian_rescaledMetricFamily
    (g : ℝ → SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (t₀ t : ℝ)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    sliceLaplacian (rescaledMetricFamily g c hc t₀) t f x =
      c⁻¹ * sliceLaplacian g (t₀ + t / c) f x := by
  dsimp only [sliceLaplacian, rescaledMetricFamily]
  have hconn : LeviCivita (scaleMetric c hc (g (t₀ + t / c))) =
      LeviCivita (g (t₀ + t / c)) := lcConn_scaleMetric c hc (g (t₀ + t / c))
  rw [hconn]
  exact laplacian_scaleMetric c hc _ _
    ((gradientFun_contMDiffAt_one _ hf).mdifferentiableAt one_ne_zero)

omit [T2Space M] [CompactSpace M] in
/-- Scalar multiplication of an actual finite-C2 function commutes with the
original slice Laplacian. -/
theorem sliceLaplacian_const_mul
    (g : ℝ → SmoothRiemannianMetric I M) (t c : ℝ) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    sliceLaplacian g t (fun y => c * f y) x = c * sliceLaplacian g t f x := by
  exact laplacian_smul_at (LeviCivita (g t)) (g t) c
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf).mono
      fun y hy => hy.mdifferentiableAt (by norm_num))
    ((gradientFun_contMDiffAt_one (g t) hf).mdifferentiableAt one_ne_zero)

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
