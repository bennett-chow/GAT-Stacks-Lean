/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.MeasurableNormalCoordinates
import RicciFlow.Geometry.Metric.Family.NormalChartTube
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Exact parabolic rescaling of an actual normal-ball integral

The original earlier volume is converted using its actual ratio to the terminal
volume and the canonical Gram density of the retained exponential map. The heat
normalization cancels the Euclidean dilation exactly, for measurable inputs.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal Pointwise
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact normal-ball integration at parabolic scale, retaining signed
integrability, the actual Gram density and the actual earlier-volume ratio. -/
theorem NormalChartTube.rescaled_closedBall_integral
    {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {p : ℝ × M} (hp : p ∈ T.base)
    (s : ℝ) {τ A : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A)
    (hr : A * Real.sqrt τ < T.radius) (f : M → ℝ)
    (hfi : IntegrableOn f (riemannianClosedBallOf (g p.1) p.2 (A * Real.sqrt τ))
      (riemannianVolumeMeasure I M (g s))) :
    let Y (v : E) := expMap (g p.1) p.2
      (orthonormalFrameVector b (coordinateMetricFrame g α) p (Real.sqrt τ • v))
    let F (v : E) := normalCoordinateDensity b (coordinateMetricFrame g α) g p (Real.sqrt τ • v) *
      riemannianVolumeDensity (g p.1) (g s) (Y v) *
        ((4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) * f (Y v))
    IntegrableOn F (Metric.closedBall 0 A) ∧
      (∫ y in riemannianClosedBallOf (g p.1) p.2 (A * Real.sqrt τ),
        f y ∂riemannianVolumeMeasure I M (g s)) =
        (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          ∫ v in Metric.closedBall (0 : E) A, F v := by
  let Y (v : E) := expMap (g p.1) p.2
    (orthonormalFrameVector b (coordinateMetricFrame g α) p v)
  let F (v : E) := normalCoordinateDensity b (coordinateMetricFrame g α) g p v *
    riemannianVolumeDensity (g p.1) (g s) (Y v) * f (Y v)
  let k : ℝ := (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2)
  let S := Metric.closedBall (0 : E) A
  let K := Metric.closedBall (0 : E) (A * Real.sqrt τ)
  have hrτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsmul : Real.sqrt τ • S = K := by
    rw [smul_closedBall' hrτ.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hrτ, mul_comm]
  have hmaps {v : E} (hv : v ∈ S) : Real.sqrt τ • v ∈ K := by
    rw [← hsmul]
    exact smul_mem_smul_set hv
  obtain ⟨Ψ, hsrc, htgt, hY⟩ := T.slice p hp
  have him : Y '' K = riemannianClosedBallOf (g p.1) p.2 (A * Real.sqrt τ) :=
    normalCoordinate_image_closedBall b (coordinateMetricFrame g α) g p
      (mul_nonneg hA hrτ.le) hr Ψ hsrc htgt hY (T.radial_distance p hp)
  have hsm : ContMDiffOn 𝓘(ℝ, E) I 1 Y (Metric.ball 0 T.radius) := by
    have h := Ψ.contMDiffOn_toFun.of_le
      (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by decide)
    rwa [hsrc, hY] at h
  have hinj : InjOn Y K := by
    have h := Ψ.toPartialEquiv.injOn
    change InjOn Ψ.toFun Ψ.source at h
    rw [hsrc, hY] at h
    exact h.mono (Metric.closedBall_subset_ball hr)
  have h := actual_normal_setIntegral b (coordinateMetricFrame g α) g p s
    (isCompact_closedBall _ _) (Metric.closedBall_subset_ball hr) hsm hinj f (him.symm ▸ hfi)
  have hcomp : IntegrableOn (fun v => F (Real.sqrt τ • v)) S := by
    have hi := (h.1.integrable_indicator measurableSet_closedBall).comp_smul hrτ.ne'
    apply hi.integrableOn.congr
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with v hv
    exact Set.indicator_of_mem (hmaps hv) _
  have hscale := Measure.setIntegral_comp_smul_of_pos volume F S hrτ
  rw [hsmul, smul_eq_mul] at hscale
  have hpref : (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * k =
      Real.sqrt τ ^ Module.finrank ℝ E := by
    dsimp only [k]
    rw [Real.mul_rpow (by positivity) hτ.le, ← mul_assoc, ← Real.rpow_add (by positivity)]
    simp only [neg_div, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [Real.rpow_div_two_eq_sqrt _ hτ.le, Real.rpow_natCast]
  have hnorm (v : E) :
      normalCoordinateDensity b (coordinateMetricFrame g α) g p (Real.sqrt τ • v) *
        riemannianVolumeDensity (g p.1) (g s) (Y (Real.sqrt τ • v)) *
          (k * f (Y (Real.sqrt τ • v))) = k * F (Real.sqrt τ • v) := by
    dsimp only [F]
    ring
  constructor
  · change IntegrableOn (fun v =>
      normalCoordinateDensity b (coordinateMetricFrame g α) g p (Real.sqrt τ • v) *
        riemannianVolumeDensity (g p.1) (g s) (Y (Real.sqrt τ • v)) *
          (k * f (Y (Real.sqrt τ • v)))) S
    simpa only [hnorm, IntegrableOn] using hcomp.const_mul k
  · change (∫ y in riemannianClosedBallOf (g p.1) p.2 (A * Real.sqrt τ),
      f y ∂riemannianVolumeMeasure I M (g s)) =
        (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          ∫ v in S, normalCoordinateDensity b (coordinateMetricFrame g α) g p (Real.sqrt τ • v) *
            riemannianVolumeDensity (g p.1) (g s) (Y (Real.sqrt τ • v)) *
              (k * f (Y (Real.sqrt τ • v)))
    rw [← him, h.2]
    simp_rw [hnorm]
    rw [integral_const_mul, ← mul_assoc, hpref, hscale, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hrτ.ne'), one_mul]

end DifferentialGeometry.Integral.Measure
