/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Heat.Equation
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Spatial integrability of localized entropy

A genuine positive heat kernel and a smooth compactly supported cutoff give
finite spatial integrals at every positive time. Integrability of the correction
in time down to zero remains open; later modules justify the cutoff derivative.
-/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection
  Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual pointed entropy density is continuous at each positive time. -/
theorem PositiveHeatKernel.entropyDensity_continuous (K : PositiveHeatKernel g)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    Continuous (pointedEntropyDensity g n K.density t x) := by
  let f := heatLogDensity n K.density t x
  have hf := K.heatLogDensity_smooth n ht x
  have hlap : Continuous (fun y => laplacian (LeviCivita g) g f y) := by
    have heq : (fun y => laplacian (LeviCivita g) g f y) =
        (fun y => ΔG g ⟨f, hf⟩ y) := funext (fun y => laplacian_levi_eq g hf y)
    rw [heq]
    exact (Δ_g_contMDiff g ⟨f, hf⟩).continuous
  have hgrad : Continuous (fun y => g.inner y (gradFun g f y) (gradFun g f y)) :=
    (normGradSqFun_contMDiff g hf).continuous
  have hh := (((hlap.const_mul (2 * t)).sub (hgrad.const_mul t)).add hf.continuous).sub
    (continuous_const (y := (n : ℝ)))
  convert hh using 1
  funext y
  exact pointedEntropyDensity_eq g n K.density t x y

/-- The cutoff entropy term is integrable for the actual heat distribution. -/
theorem PositiveHeatKernel.integrable_localEntropyDensity (K : PositiveHeatKernel g)
    (n : ℕ) {p : M} {δ C : ℝ} (φ : EntropyCutoff g p δ C)
    {t : ℝ} (ht : 0 < t) (x : M) :
    Integrable (fun y => pointedEntropyDensity g n K.density t x y * φ.value y)
      (kernelMeasure g K.density t x) := by
  let : IsProbabilityMeasure (kernelMeasure g K.density t x) := K.isProbabilityMeasure ht x
  exact ((K.entropyDensity_continuous n ht x).mul φ.smooth.continuous)
    |>.integrable_of_hasCompactSupport φ.compact_support.mul_left

/-- The cutoff gradient energy is integrable at every fixed positive time. -/
theorem PositiveHeatKernel.integrable_localizedGradientEnergy (K : PositiveHeatKernel g)
    (n : ℕ) {p : M} {δ C : ℝ} (φ : EntropyCutoff g p δ C)
    {t : ℝ} (ht : 0 < t) (x : M) :
    Integrable (fun y => g.inner y (gradFun g (heatLogDensity n K.density t x) y)
      (gradFun g (heatLogDensity n K.density t x) y) * φ.value y)
      (kernelMeasure g K.density t x) := by
  let : IsProbabilityMeasure (kernelMeasure g K.density t x) := K.isProbabilityMeasure ht x
  have hc := (normGradSqFun_contMDiff g (K.heatLogDensity_smooth n ht x)).continuous
  exact (hc.mul φ.smooth.continuous).integrable_of_hasCompactSupport φ.compact_support.mul_left

omit [I.Boundaryless] in
/-- The gradient correction has the expected nonnegative sign. -/
theorem localizedGradientEnergy_nonneg (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) {φ : M → ℝ} (hφ : ∀ y, 0 ≤ φ y) (t : ℝ) (x : M) :
    0 ≤ localizedGradientEnergy g n ρ φ t x := by
  apply integral_nonneg
  intro y
  exact mul_nonneg (metric_inner_self_nonneg g y _) (hφ y)

end CheegerJiangNaber
