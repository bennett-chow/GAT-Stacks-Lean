/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ConformalEuclidean
import DifferentialGeometry.Geometry.Metric.Euclidean.Construction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Pointwise conformality on any subset determines a globally smooth
logarithmic conformal factor from the ambient smooth metric itself. -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set InnerProductSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

/-- The canonical logarithmic conformal factor, defined even where the metric
is not conformal to the standard Euclidean metric. -/
def surfaceConformalLogFactor (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (z : ℂ) : ℝ :=
  Real.log (g.inner z (1 : ℂ) (1 : ℂ)) / 2

/-- Smoothness requires only the ambient positive smooth metric. -/
theorem surfaceConformalLogFactor_contDiff
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) :
    ContDiff ℝ ∞ (surfaceConformalLogFactor g) := by
  have hcoeff : ContDiff ℝ ∞ (fun z => g.inner z (1 : ℂ) (1 : ℂ)) :=
    ((contDiff_metric_inner g).clm_apply contDiff_const).clm_apply contDiff_const
  have hpos (z : ℂ) : 0 < g.inner z (1 : ℂ) (1 : ℂ) :=
    g.pos z (1 : ℂ) (by change (1 : ℂ) ≠ 0; exact one_ne_zero)
  exact (hcoeff.log (fun z => (hpos z).ne')).div_const 2

/-- No regularity hypothesis on the pointwise conformal multiplier is needed:
the positive metric coefficient on the fixed unit vector supplies it. -/
theorem surfaceConformalLogFactor_metric_eqOn
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) {U : Set ℂ}
    (hconformal : ∀ z ∈ U, ∃ a : ℝ, ∀ v w : TangentSpace 𝓘(ℝ, ℂ) z,
      g.inner z v w = a * inner ℝ (v : ℂ) (w : ℂ)) :
    ∀ z ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, ℂ) z,
      g.inner z v w =
        (conformalEuclideanMetric (surfaceConformalLogFactor g)
          (surfaceConformalLogFactor_contDiff g)).inner z v w := by
  intro z hz v w
  obtain ⟨a, ha⟩ := hconformal z hz
  have hcoeff : g.inner z (1 : ℂ) (1 : ℂ) = a := by
    have hunit : inner ℝ (1 : ℂ) (1 : ℂ) = 1 := by
      rw [real_inner_self_eq_norm_sq]
      simp
    have hh := ha (1 : ℂ) (1 : ℂ)
    change g.inner z (1 : ℂ) (1 : ℂ) = a * inner ℝ (1 : ℂ) (1 : ℂ) at hh
    simpa only [hunit, mul_one] using hh
  change g.inner z v w = Real.exp (2 * surfaceConformalLogFactor g z) *
    inner ℝ (v : ℂ) (w : ℂ)
  rw [surfaceConformalLogFactor,
    show 2 * (Real.log (g.inner z (1 : ℂ) (1 : ℂ)) / 2) =
      Real.log (g.inner z (1 : ℂ) (1 : ℂ)) by ring,
    Real.exp_log (g.pos z (1 : ℂ) (by change (1 : ℂ) ≠ 0; exact one_ne_zero)), hcoeff]
  exact ha v w

/-- Pointwise conformality on any subset has a globally smooth factor. -/
theorem exists_smooth_conformal_factor_of_pointwise
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) {U : Set ℂ}
    (hconformal : ∀ z ∈ U, ∃ a : ℝ, ∀ v w : TangentSpace 𝓘(ℝ, ℂ) z,
      g.inner z v w = a * inner ℝ (v : ℂ) (w : ℂ)) :
    ∃ f : ℂ → ℝ, ∃ hf : ContDiff ℝ ∞ f,
      ∀ z ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, ℂ) z,
        g.inner z v w = (conformalEuclideanMetric f hf).inner z v w :=
  ⟨surfaceConformalLogFactor g, surfaceConformalLogFactor_contDiff g,
    surfaceConformalLogFactor_metric_eqOn g hconformal⟩

end RicciFlow.VolumeDichotomy
