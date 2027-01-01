/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Variation.RadialIndex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Weighted parallel fields and the sine-cosine index identity

The actual geometric index integrand used in ER-DIST-energy-barrier.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The exact index density of a scalar weight times a parallel unit field. -/
theorem indexFormIntegrand_weighted_parallel
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t : ℝ, TangentSpace I (γ t)) (w : ℝ → ℝ) (t : ℝ)
    (hw : DifferentiableAt ℝ w t)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t)
    (hpar : covDerivAlong (I := I) g γ V t = 0)
    (hunit : g.inner (γ t) (V t) (V t) = 1) :
    indexFormIntegrand (I := I) g γ (fun s => w s • V s) (fun s => w s • V s) t =
      deriv w t ^ 2 - w t ^ 2 * g.inner (γ t)
        (riemannOp (LeviCivita g) (γ t) (V t)
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) (V t) := by
  have hc := covDerivAlong_smulFun g γ w V t hw hV
  rw [hpar, smul_zero, add_zero] at hc
  unfold indexFormIntegrand
  rw [hc]
  simp only [map_smul, smul_apply, smul_eq_mul, hunit]
  ring

/-- Sine and cosine weights cancel the variable curvature coefficient exactly. -/
theorem indexFormIntegrand_sin_cos_parallel
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t : ℝ, TangentSpace I (γ t)) (omega t : ℝ)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t)
    (hpar : covDerivAlong (I := I) g γ V t = 0)
    (hunit : g.inner (γ t) (V t) (V t) = 1) :
    indexFormIntegrand (I := I) g γ
        (fun s => Real.sin (omega * s) • V s) (fun s => Real.sin (omega * s) • V s) t +
      indexFormIntegrand (I := I) g γ
        (fun s => Real.cos (omega * s) • V s) (fun s => Real.cos (omega * s) • V s) t =
      omega ^ 2 - g.inner (γ t)
        (riemannOp (LeviCivita g) (γ t) (V t)
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) (V t) := by
  have hs := ((hasDerivAt_id t).const_mul omega).sin
  have hc := ((hasDerivAt_id t).const_mul omega).cos
  dsimp only [id, mul_one] at hs hc
  erw [indexFormIntegrand_weighted_parallel g γ V _ t hs.differentiableAt hV hpar hunit,
    indexFormIntegrand_weighted_parallel g γ V _ t hc.differentiableAt hV hpar hunit]
  rw [hs.deriv, hc.deriv]
  have hp := Real.sin_sq_add_cos_sq (omega * t)
  linear_combination
    (omega ^ 2 - g.inner (γ t)
      (riemannOp (LeviCivita g) (γ t) (V t)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) (V t)) * hp

end DifferentialGeometry.Geometry.Riemannian.Variation
