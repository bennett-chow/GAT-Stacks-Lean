/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.Basic
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The complete-manifold heat-kernel interface

This is data for the actual scalar heat equation and Riemannian volume, not a
kernel existence theorem. Positivity, normalization, symmetry, semigroup and
initial-value behavior are explicit. No Gaussian bound, entropy monotonicity or
sharp Hessian estimate is assumed in this interface.
-/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The measure with the proposed kernel density against actual Riemannian
volume. Statements about it require the kernel properties below. -/
def kernelMeasure (g : SmoothRiemannianMetric I M) (ρ : ℝ → M → M → ℝ)
    (t : ℝ) (x : M) : Measure M :=
  (riemannianVolumeMeasure I M g).withDensity (fun y => ENNReal.ofReal (ρ t x y))

/-- A positive conservative smooth heat kernel for the Levi-Civita Laplacian.
Existence on complete lower-Ricci manifolds remains a separate analytic goal. -/
structure PositiveHeatKernel (g : SmoothRiemannianMetric I M) where
  density : ℝ → M → M → ℝ
  positive : ∀ t, 0 < t → ∀ x y, 0 < density t x y
  spatial_smooth : ∀ t, 0 < t → ∀ x, ContMDiff I 𝓘(ℝ, ℝ) ∞ (density t x)
  joint_smooth : ∀ x, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => density p.1 x p.2) (Ioi 0 ×ˢ univ)
  heat_equation : ∀ t, 0 < t → ∀ x y,
    HasDerivAt (fun s => density s x y) (laplacian (LeviCivita g) g (density t x) y) t
  symmetric : ∀ t, 0 < t → ∀ x y, density t x y = density t y x
  mass_one : ∀ t, 0 < t → ∀ x,
    (∫⁻ y, ENNReal.ofReal (density t x y) ∂riemannianVolumeMeasure I M g) = 1
  semigroup_integrable : ∀ s, 0 < s → ∀ t, 0 < t → ∀ x y,
    Integrable (fun z => density s x z * density t z y) (riemannianVolumeMeasure I M g)
  semigroup : ∀ s, 0 < s → ∀ t, 0 < t → ∀ x y,
    density (s + t) x y =
      ∫ z, density s x z * density t z y ∂riemannianVolumeMeasure I M g
  initial : ∀ x (φ : M → ℝ), Continuous φ → HasCompactSupport φ →
    Tendsto (fun t => ∫ y, φ y ∂kernelMeasure g density t x) (𝓝[>] 0) (𝓝 (φ x))

variable {g : SmoothRiemannianMetric I M}

/-- Positive-time heat distributions are probability measures. -/
theorem PositiveHeatKernel.isProbabilityMeasure (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x : M) : IsProbabilityMeasure (kernelMeasure g K.density t x) := by
  constructor
  rw [kernelMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact K.mass_one t ht x

/-- The logarithmic density is well-defined in the positive-time domain. -/
theorem PositiveHeatKernel.density_ne_zero (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x y : M) : K.density t x y ≠ 0 :=
  (K.positive t ht x y).ne'

/-- Smoothness gives measurable positive-time scalar densities. -/
theorem PositiveHeatKernel.measurable_density (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x : M) : Measurable (K.density t x) :=
  (K.spatial_smooth t ht x).continuous.measurable

end CheegerJiangNaber
