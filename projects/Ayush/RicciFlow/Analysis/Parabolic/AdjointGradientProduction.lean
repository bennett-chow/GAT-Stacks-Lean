/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.IntrinsicGradientProduction

/-!
# Smooth-slice compatibility for actual gradient production

These original signatures are preserved as compatibility wrappers around the
intrinsic-tensor theorems. The latter require smoothness only on the open slab
and no endpoint Hessian witness. Both versions derive actual integrability.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual unweighted Hessian production equals the gradient-energy loss. -/
theorem adjoint_density_gradient_production
    {a b : ℝ} (hab : a < b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k w : ℝ → M → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (Ioo a b ×ˢ univ))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (Ioo a b ×ˢ univ))
    (hws : ∀ r, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w r))
    (hk₀ : ∀ r ∈ Ioo a b, ∀ y, 0 ≤ k r y)
    (hheat : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => k t y)
      (-laplacian (LeviCivita (g r)) (g r) (k r) y -
        (1 / 2) * traceTimeDerivMetric I g r y * k r y) r)
    (ν : ℝ → FiniteMeasure M) (μb : FiniteMeasure M)
    (hν : ∀ r ∈ Ioo a b, (ν r : Measure M) =
      (riemannianMeasureFamily g r).withDensity (fun y => ENNReal.ofReal (k r y)))
    (hleft : Tendsto ν (𝓝[>] a) (𝓝 (ν a)))
    (hright : Tendsto ν (𝓝[<] b) (𝓝 μb))
    (hforward : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => w t y)
      (laplacian (LeviCivita (g r)) (g r) (w r) y) r)
    (hGc : ContinuousOn (fun p : ℝ × M =>
      (g p.1).inner p.2 (gradientFun (g p.1) (w p.1) p.2)
        (gradientFun (g p.1) (w p.1) p.2)) (Icc a b ×ˢ univ))
    (Q : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hgdot : ∀ r ∈ Ioo a b, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun t => (g t).inner x X Y) (-2 * Q r x (vec2 X Y)) r)
    (hQ : ∀ r ∈ Ioo a b, ∀ (x : M) (V : TangentSpace I x),
      Q r x (vec2 V V) ≤ metricRicciAt (g r) x (vec2 V V)) :
    let D : ℝ → ℝ := fun r => ∫ y, 2 * normSq0S (g r) y 2
        (hessianSec (metricCov (g r)) (metricCov_smooth (g r)) (w r) (hws r) y) +
      2 * (metricRicciAt (g r) y
        (vec2 (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)) -
        Q r y (vec2 (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y))) ∂(ν r : Measure M)
    (∀ r ∈ Ioo a b, 0 ≤ D r) ∧ IntervalIntegrable D volume a b ∧
    (∫ r in a..b, D r) =
      (∫ y, (g a).inner y (gradientFun (g a) (w a) y) (gradientFun (g a) (w a) y)
        ∂(ν a : Measure M)) -
      (∫ y, (g b).inner y (gradientFun (g b) (w b) y) (gradientFun (g b) (w b) y)
        ∂(μb : Measure M)) := by
  simpa only [hessianSec_eq_hessTensorAt] using
    adjoint_density_gradient_production_intrinsic hab g hg k w hk hw hk₀ hheat
      ν μb hν hleft hright hforward hGc Q hgdot hQ

/-- Actual reverse geometric deficit, without initial gradient continuity or Hessian bounds. -/
theorem adjoint_density_reverse_gradient_deficit
    {a b : ℝ} (hab : a < b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k w : ℝ → M → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (Ioo a b ×ˢ univ))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (Ioo a b ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ))
    (hws : ∀ r, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w r))
    (hk₀ : ∀ r ∈ Ioo a b, ∀ y, 0 ≤ k r y)
    (hheat : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => k t y)
      (-laplacian (LeviCivita (g r)) (g r) (k r) y -
        (1 / 2) * traceTimeDerivMetric I g r y * k r y) r)
    (ν : ℝ → FiniteMeasure M) (μb : FiniteMeasure M)
    (hν : ∀ r ∈ Ioo a b, (ν r : Measure M) =
      (riemannianMeasureFamily g r).withDensity (fun y => ENNReal.ofReal (k r y)))
    (hleft : Tendsto ν (𝓝[>] a) (𝓝 (ν a)))
    (hright : Tendsto ν (𝓝[<] b) (𝓝 μb))
    (hforward : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => w t y)
      (laplacian (LeviCivita (g r)) (g r) (w r) y) r)
    (hGc : ContinuousOn (fun p : ℝ × M =>
      (g p.1).inner p.2 (gradientFun (g p.1) (w p.1) p.2)
        (gradientFun (g p.1) (w p.1) p.2)) (Ioc a b ×ˢ univ))
    (Q : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hgdot : ∀ r ∈ Ioo a b, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun t => (g t).inner x X Y) (-2 * Q r x (vec2 X Y)) r)
    (hQ : ∀ r ∈ Ioo a b, ∀ (x : M) (V : TangentSpace I x),
      Q r x (vec2 V V) ≤ metricRicciAt (g r) x (vec2 V V)) :
    let D : ℝ → ℝ := fun r => ∫ y, 2 * normSq0S (g r) y 2
        (hessianSec (metricCov (g r)) (metricCov_smooth (g r)) (w r) (hws r) y) +
      2 * (metricRicciAt (g r) y
        (vec2 (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)) -
        Q r y (vec2 (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y))) ∂(ν r : Measure M)
    IntervalIntegrable (fun r => (r-a) * D r) volume a b ∧
    2 * (∫ r in a..b, (r-a) * D r) =
      (∫ y, (w a y)^2 ∂(ν a : Measure M)) -
        (∫ y, (w b y)^2 ∂(μb : Measure M)) -
      2 * (b-a) * (∫ y,
        (g b).inner y (gradientFun (g b) (w b) y) (gradientFun (g b) (w b) y)
        ∂(μb : Measure M)) := by
  simpa only [hessianSec_eq_hessTensorAt] using
    adjoint_density_reverse_gradient_deficit_intrinsic hab g hg k w hk hw hwc hk₀ hheat
      ν μb hν hleft hright hforward hGc Q hgdot hQ

end DifferentialGeometry.Analysis.Parabolic
