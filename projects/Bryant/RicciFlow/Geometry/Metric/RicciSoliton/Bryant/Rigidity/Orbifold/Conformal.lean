/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Metric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Conformal.Scalar

/-! # Orbifold conformal change
The same smooth orbifold exponent rescales each chart metric and its overlap law. -/

set_option autoImplicit false
noncomputable section

open Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

def SmoothFunction.profile (f : SmoothFunction A) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    SmoothFunction A where
  value x := φ (f x)
  smooth_lift p := hφ.contMDiff.comp (f.smooth_lift p)

def RiemannianMetric.conformal (g : RiemannianMetric A) (exponent : SmoothFunction A) :
    RiemannianMetric A where
  lift p := conformalMetricOfContDiff (g.lift p) (exponent.lift p) (exponent.lift p).contMDiff
  invariant p γ z v w := by
    change Real.exp (2 * exponent ((A.chart p).project ((A.chart p).move γ.val z))) *
      (g.lift p).inner ((A.chart p).move γ.val z) (γ.val v) (γ.val w) =
      Real.exp (2 * exponent ((A.chart p).project z)) * (g.lift p).inner z v w
    rw [Chart.project_move, g.invariant]
  change_inner p q u v T z hz a b := by
    change Real.exp (2 * exponent ((A.chart p).project z)) * (g.lift p).inner z a b =
      Real.exp (2 * exponent ((A.chart q).project (T.lift z))) * (g.lift q).inner (T.lift z) _ _
    rw [T.over_base z hz, g.change_inner p q u v T z hz]

@[simp] theorem RiemannianMetric.conformal_inner (g : RiemannianMetric A)
    (exponent : SmoothFunction A) (p : X) (z : (A.chart p).Domain) (v w : TangentSpace model z) :
    ((g.conformal exponent).lift p).inner z v w =
      Real.exp (2 * exponent ((A.chart p).project z)) * (g.lift p).inner z v w := rfl

/-- Conformal scalar curvature in the orbifold, including at nontrivial stabilizers. -/
theorem SolitonEquations.scalar_conformal_profile {g : RiemannianMetric A} {f : SmoothFunction A}
    (hs : SolitonEquations g f) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (p : X) :
    (g.conformal (f.profile φ hφ)).scalar p = Real.exp (-(2 * φ (f p))) *
      (g.scalar p * (1 - 6 * deriv φ (f p)) -
        6 * (deriv (deriv φ) (f p) + deriv φ (f p) ^ 2) * (1 - g.scalar p)) := by
  have h := (hs p).toSteadySolitonEquations.scalar_conformal_profile hφ (A.chart p).origin
  simp only [SmoothFunction.lift_apply, A.center] at h
  exact h

/-- Sign of the scalar curvature of the translated conformal metric, at every orbifold point. -/
theorem SolitonEquations.scalar_conformal_shift_nonneg_iff
    {g : RiemannianMetric A} {f : SmoothFunction A} (hs : SolitonEquations g f)
    {φ B : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hB₀ : B 0 = 1) (hB' : HasDerivAt B (-(1 / 2 : ℝ)) 0) (hB : ∀ s > 0, B s < 1)
    (hflat : ∀ z, 0 ≤ z → 6 * (1 - B z) * (deriv (deriv φ) z + deriv φ z ^ 2) =
      B z * (1 - 6 * deriv φ z)) {c : ℝ} (hc : 0 ≤ c) (p : X) :
    0 ≤ (g.conformal (f.profile (fun t => φ (t + c))
      (hφ.comp (contDiff_id.add contDiff_const)))).scalar p ↔ B (f p + c) ≤ g.scalar p := by
  have h := (hs p).scalar_conformal_shift_nonneg_iff hφ hB₀ hB' hB hflat hc (A.chart p).origin
  simp only [SmoothFunction.lift_apply, A.center] at h
  exact h

end BryantOrbifold
