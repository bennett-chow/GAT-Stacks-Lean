/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ByParts.CompactLipschitzGreen

/-! # First-order flux bounds for compact weak tests -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.ByParts
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- A squared-gradient bound controls the actual scalar gradient pairing. -/
theorem abs_gradient_pairing_le_of_gradient_sq_le
    (g : SmoothRiemannianMetric I M) {χ u : M → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hχ : ∀ x, g.inner x (gradientFun g χ x) (gradientFun g χ x) ≤ A ^ 2) (x : M) :
    |g.inner x (gradientFun g χ x) (gradientFun g u x)| ≤
      A * Real.sqrt (g.inner x (gradientFun g u x) (gradientFun g u x)) := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hA (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (metric_inner_self_nonneg g x _)]
  exact (SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x _ _).trans
    (mul_le_mul_of_nonneg_right (hχ x) (metric_inner_self_nonneg g x _))

/-- The integral of a compact weak cutoff against the Laplacian is bounded
using only the cutoff gradient and the integrable gradient norm of the solution. -/
theorem abs_integral_cutoff_laplacian_le
    (g : SmoothRiemannianMetric I M) {χ u : M → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hχ : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (χ ∘ (extChartAt I α).symm))
    (hχc : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hgrad : ∀ x, g.inner x (gradientFun g χ x) (gradientFun g χ x) ≤ A ^ 2)
    (hui : Integrable (fun x =>
      Real.sqrt (g.inner x (gradientFun g u x) (gradientFun g u x)))
      (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => χ x * laplacian (LeviCivita g) g u x)
      (riemannianVolumeMeasure I M g) ∧
    |∫ x, χ x * laplacian (LeviCivita g) g u x ∂riemannianVolumeMeasure I M g| ≤
      A * ∫ x, Real.sqrt (g.inner x (gradientFun g u x) (gradientFun g u x))
        ∂riemannianVolumeMeasure I M g := by
  obtain ⟨hpair, hprod, hgreen⟩ :=
    green_identity_of_compact_nonneg_locallyLipschitz g hχ hχc hχ0 hu
  refine ⟨hprod, ?_⟩
  have hb := integral_mono_ae hpair.abs (hui.const_mul A)
    (Eventually.of_forall (abs_gradient_pairing_le_of_gradient_sq_le g hA hgrad))
  rw [integral_const_mul] at hb
  have ha := abs_integral_le_integral_abs.trans hb
  rwa [hgreen, abs_neg] at ha

end RicciFlow.Analysis.Integration.ByParts
