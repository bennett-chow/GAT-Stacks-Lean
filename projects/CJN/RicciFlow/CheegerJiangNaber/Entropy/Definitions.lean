/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Heat.Kernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Actual pointed and localized entropy expressions

These definitions follow source labels `e:logheat`, `e:entropydef1` and
`d:local_entropy` (Definitions 4.18 and 4.20). The error exponent is read as `-1 / (100 δ² s)`.
Integrability is recorded separately: a totalized real integral is never itself
evidence of finiteness, differentiability or monotonicity. Later modules prove
the pointwise and compact-cutoff identities and the compact global case.
Complete noncompact kernel construction and the uniform geometric estimates
remain open.
-/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The logarithmic density in `ρ = (4πt)^(-n/2) exp(-f)`. -/
def heatLogDensity (n : ℕ) (ρ : ℝ → M → M → ℝ) (t : ℝ) (x y : M) : ℝ :=
  -Real.log (ρ t x y) - (n : ℝ) / 2 * Real.log (4 * Real.pi * t)

/-- The weighted Laplacian `Δ_f h = Δh - ⟨∇f, ∇h⟩`. -/
def weightedLaplacian (g : SmoothRiemannianMetric I M) (f h : M → ℝ) (y : M) : ℝ :=
  laplacian (LeviCivita g) g h y - g.inner y (gradFun g f y) (gradFun g h y)

/-- The entropy density `W_t = 2t Δ_f f + t |∇f|² + f - n`. -/
def pointedEntropyDensity (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) (t : ℝ) (x y : M) : ℝ :=
  let f := heatLogDensity n ρ t x
  2 * t * weightedLaplacian g f f y + t * g.inner y (gradFun g f y) (gradFun g f y) +
    f y - n

/-- Pointed entropy; analytic results also require integrability of its density. -/
def pointedEntropy (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  ∫ y, pointedEntropyDensity g n ρ t x y ∂kernelMeasure g ρ t x

/-- A smooth spatial cutoff with the actual gradient and Laplacian bounds. -/
structure EntropyCutoff (g : SmoothRiemannianMetric I M) (p : M) (δ C : ℝ) where
  value : M → ℝ
  smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ value
  compact_support : HasCompactSupport value
  nonneg : ∀ y, 0 ≤ value y
  le_one : ∀ y, value y ≤ 1
  equals_one : ∀ y ∈ riemannianBallOf g p δ⁻¹, value y = 1
  support_subset : Function.support value ⊆ riemannianBallOf g p (2 * δ⁻¹)
  derivative_bound : ∀ y, |laplacian (LeviCivita g) g value y| +
    g.inner y (gradFun g value y) (gradFun g value y) ≤ C * δ ^ 2

/-- The nonnegative gradient term in the Ricci correction. -/
def localizedGradientEnergy (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) (φ : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  ∫ y, g.inner y (gradFun g (heatLogDensity n ρ t x) y)
    (gradFun g (heatLogDensity n ρ t x) y) * φ y ∂kernelMeasure g ρ t x

/-- The localized pointed entropy, with both printed correction integrals.
The boundary-error constant is explicit and must later be chosen uniformly. -/
def localPointedEntropy (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) (φ : M → ℝ) (δ C t : ℝ) (x : M) : ℝ :=
  (∫ y, pointedEntropyDensity g n ρ t x y * φ y ∂kernelMeasure g ρ t x) -
    (∫ s in (0 : ℝ)..t, 4 * s * ((n : ℝ) - 1) * δ ^ 2 *
      localizedGradientEnergy g n ρ φ s x) -
    C * δ ^ 2 * ∫ s in (0 : ℝ)..t, Real.exp (-1 / (100 * δ ^ 2 * s))

/-- The precise integrability obligations for a finite localized entropy value. -/
def LocalEntropyIntegrable (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) (φ : M → ℝ) (δ t : ℝ) (x : M) : Prop :=
  Integrable (fun y => pointedEntropyDensity g n ρ t x y * φ y) (kernelMeasure g ρ t x) ∧
  (∀ s ∈ Ioc 0 t, Integrable (fun y => g.inner y (gradFun g (heatLogDensity n ρ s x) y)
      (gradFun g (heatLogDensity n ρ s x) y) * φ y) (kernelMeasure g ρ s x)) ∧
  IntervalIntegrable (fun s => 4 * s * ((n : ℝ) - 1) * δ ^ 2 *
    localizedGradientEnergy g n ρ φ s x) volume 0 t ∧
  IntervalIntegrable (fun s => Real.exp (-1 / (100 * δ ^ 2 * s))) volume 0 t

omit [T2Space M] [SigmaCompactSpace M] in
/-- Expanded form of the entropy density, retaining the sign of the gradient
term after combining the weighted-Laplacian contribution. -/
theorem pointedEntropyDensity_eq (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) (t : ℝ) (x y : M) :
    pointedEntropyDensity g n ρ t x y =
      2 * t * laplacian (LeviCivita g) g (heatLogDensity n ρ t x) y -
      t * g.inner y (gradFun g (heatLogDensity n ρ t x) y)
        (gradFun g (heatLogDensity n ρ t x) y) + heatLogDensity n ρ t x y - n := by
  unfold pointedEntropyDensity weightedLaplacian
  ring

end CheegerJiangNaber
