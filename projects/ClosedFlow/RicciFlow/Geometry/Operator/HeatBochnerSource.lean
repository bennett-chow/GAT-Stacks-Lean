/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HeatBochner
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-!
# Bochner evolution with an actual scalar source

The source is spatially differentiable at the point in question; the time derivative
is the Levi-Civita Laplacian plus that source. No kernel existence or global time
extension is assumed. This identity supports semilinear transformations of heat solutions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
/-- The full scalar Bochner identity for a Laplacian-plus-source time derivative. -/
theorem heat_norm_gradient_evolution_with_source
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M) {f : ℝ → M → ℝ} {S : M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) 2
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    (hf : ContMDiff I 𝓘(ℝ) ∞ (f t)) (x : M)
    (hS : MDifferentiableAt I 𝓘(ℝ) S x)
    (Q : Tensor0SSpace 2 I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * Q (vec2 X Y)) t)
    (hheat : ∀ y : M, HasDerivAt (fun r => f r y)
      (laplacian (metricCov (g t)) (g t) (f t) y + S y) t) :
    deriv (fun r => (g r).inner x (gradientFun (g r) (f r) x)
      (gradientFun (g r) (f r) x)) t -
      laplacian (metricCov (g t)) (g t)
        (fun y => (g t).inner y (gradientFun (g t) (f t) y)
          (gradientFun (g t) (f t) y)) x =
      2 * (g t).inner x (gradientFun (g t) S x) (gradientFun (g t) (f t) x) -
      2 * normSq0S (g t) x 2
        (hessianSec (metricCov (g t)) (metricCov_smooth (g t)) (f t) hf x) +
      2 * (Q (vec2 (gradientFun (g t) (f t) x) (gradientFun (g t) (f t) x)) -
        metricRicciAt (g t) x
          (vec2 (gradientFun (g t) (f t) x) (gradientFun (g t) (f t) x))) := by
  have htime : (fun y => deriv (fun r => f r y) t) =
      (fun y => laplacian (metricCov (g t)) (g t) (f t) y + S y) :=
    funext fun y => (hheat y).deriv
  have hdf (v : TangentSpace I x) :
      HasDerivAt (fun r => mvfderiv (I := I) (f r) x v)
        (mvfderiv (I := I)
          (fun y => laplacian (metricCov (g t)) (g t) (f t) y + S y) x v) t := by
    simpa only [htime] using hasDerivAt_mvfderiv_time_of_contMDiffOn
      hU ht hF (BoundarylessManifold.isInteriorPoint (I := I)) v
  have hevol := (normGradSq_time g f
    (fun y => laplacian (metricCov (g t)) (g t) (f t) y + S y) Q hg hdf).deriv
  change deriv (fun r => (g r).inner x (gradientFun (g r) (f r) x)
      (gradientFun (g r) (f r) x)) t =
    2 * Q (vec2 (gradientFun (g t) (f t) x) (gradientFun (g t) (f t) x)) +
    2 * (g t).inner x
      (gradientFun (g t) (fun y => laplacian (metricCov (g t)) (g t) (f t) y + S y) x)
      (gradientFun (g t) (f t) x) at hevol
  have hlap : MDifferentiableAt I 𝓘(ℝ)
      (fun y => laplacian (metricCov (g t)) (g t) (f t) y) x :=
    (contMDiff_laplacian_leviCivita (g t) hf).mdifferentiableAt (by simp)
  rw [gradientFun_add (g t) hlap hS] at hevol
  simp only [map_add, add_apply] at hevol
  rw [hevol, laplacian_gradient_norm_sq_eq (g t) hf x]
  rw [(g t).symm x
    (gradientFun (g t) (fun y => laplacian (metricCov (g t)) (g t) (f t) y) x)
    (gradientFun (g t) (f t) x)]
  ring
end DifferentialGeometry.Geometry.Operator

