/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bundle.PartialMfderiv.Time
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.TensorFormula

/-!
# The scalar heat Bochner identity for a varying metric

The metric derivative is tied to the actual bilinear forms. The heat equation
uses the metric's Levi-Civita Laplacian. Time differentiation commutes with the
spatial differential by local joint C² regularity. Spatial smoothness at the
time in question supplies the pinned foundation's intrinsic Bochner formula.

No compactness, completeness, heat kernel, or global-in-time extension is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Evolving scalar Bochner identity when the metric derivative is `-2 Q`. -/
theorem heat_norm_gradient_evolution
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M) {f : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t)) (x : M)
    (Q : Tensor0SSpace 2 I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * Q (vec2 X Y)) t)
    (hheat : ∀ y : M, HasDerivAt (fun r => f r y)
      (laplacian (metricCov (g t)) (g t) (f t) y) t) :
    deriv (fun r => (g r).inner x (gradientFun (g r) (f r) x)
      (gradientFun (g r) (f r) x)) t -
      laplacian (metricCov (g t)) (g t)
        (fun y => (g t).inner y (gradientFun (g t) (f t) y)
          (gradientFun (g t) (f t) y)) x =
      -2 * normSq0S (g t) x 2
        (hessianSec (metricCov (g t)) (metricCov_smooth (g t)) (f t) hf x) +
      2 * (Q (vec2 (gradientFun (g t) (f t) x) (gradientFun (g t) (f t) x)) -
        metricRicciAt (g t) x
          (vec2 (gradientFun (g t) (f t) x) (gradientFun (g t) (f t) x))) := by
  have htime : (fun y => deriv (fun r => f r y) t) =
      (fun y => laplacian (metricCov (g t)) (g t) (f t) y) :=
    funext fun y => (hheat y).deriv
  have hdf (v : TangentSpace I x) :
      HasDerivAt (fun r => mvfderiv (I := I) (f r) x v)
        (mvfderiv (I := I)
          (fun y => laplacian (metricCov (g t)) (g t) (f t) y) x v) t := by
    simpa only [htime] using hasDerivAt_mvfderiv_time_of_contMDiffOn
      hU ht hF (BoundarylessManifold.isInteriorPoint (I := I)) v
  have hevol := (normGradSq_time g f
    (fun y => laplacian (metricCov (g t)) (g t) (f t) y) Q hg hdf).deriv
  change deriv (fun r => (g r).inner x (gradientFun (g r) (f r) x)
      (gradientFun (g r) (f r) x)) t =
    2 * Q (vec2 (gradientFun (g t) (f t) x) (gradientFun (g t) (f t) x)) +
      2 * (g t).inner x
        (gradientFun (g t) (fun y => laplacian (metricCov (g t)) (g t) (f t) y) x)
        (gradientFun (g t) (f t) x) at hevol
  rw [hevol, laplacian_gradient_norm_sq_eq (g t) hf x]
  rw [(g t).symm x
    (gradientFun (g t) (fun y => laplacian (metricCov (g t)) (g t) (f t) y) x)
    (gradientFun (g t) (f t) x)]
  ring

/-- On a Ricci flow the curvature terms cancel exactly. -/
theorem heat_norm_gradient_evolution_ricci
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M) {f : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t)) (x : M)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x X Y)
        (-2 * metricRicciAt (g t) x (vec2 X Y)) t)
    (hheat : ∀ y : M, HasDerivAt (fun r => f r y)
      (laplacian (metricCov (g t)) (g t) (f t) y) t) :
    deriv (fun r => (g r).inner x (gradientFun (g r) (f r) x)
      (gradientFun (g r) (f r) x)) t -
      laplacian (metricCov (g t)) (g t)
        (fun y => (g t).inner y (gradientFun (g t) (f t) y)
          (gradientFun (g t) (f t) y)) x =
      -2 * normSq0S (g t) x 2
        (hessianSec (metricCov (g t)) (metricCov_smooth (g t)) (f t) hf x) := by
  simpa only [sub_self, mul_zero, add_zero] using
    heat_norm_gradient_evolution hU ht g hF hf x (metricRicciAt (g t) x) hg hheat

/-- A super Ricci variation gives the Bochner inequality with its full Hessian deficit.
The hypothesis `Q(v,v) ≤ Ric(v,v)` is exactly `gdot + 2 Ric ≥ 0` when `gdot = -2 Q`.
-/
theorem heat_norm_gradient_evolution_le
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M) {f : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t)) (x : M)
    (Q : Tensor0SSpace 2 I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * Q (vec2 X Y)) t)
    (hQ : ∀ v : TangentSpace I x, Q (vec2 v v) ≤ metricRicciAt (g t) x (vec2 v v))
    (hheat : ∀ y : M, HasDerivAt (fun r => f r y)
      (laplacian (metricCov (g t)) (g t) (f t) y) t) :
    deriv (fun r => (g r).inner x (gradientFun (g r) (f r) x)
      (gradientFun (g r) (f r) x)) t -
      laplacian (metricCov (g t)) (g t)
        (fun y => (g t).inner y (gradientFun (g t) (f t) y)
          (gradientFun (g t) (f t) y)) x ≤
      -2 * normSq0S (g t) x 2
        (hessianSec (metricCov (g t)) (metricCov_smooth (g t)) (f t) hf x) := by
  rw [heat_norm_gradient_evolution hU ht g hF hf x Q hg hheat]
  have h := hQ (gradientFun (g t) (f t) x)
  linarith

end DifferentialGeometry.Geometry.Operator
