/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Differential
import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum

/-! # Ricci isotropy at a critical comparison point

At a minimum of the scalar difference the positive-drift Laplacian is nonnegative.
At a critical point of the potential, normalization and the initial derivative of the
reference profile give an upper bound of one quarter for the squared Ricci norm.
Equality in the trace inequality then determines the whole Hessian. -/

set_option autoImplicit false
noncomputable section

open Bundle Manifold BryantBlueprint Filter
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace BryantComparison

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} {φ : ℝ → ℝ}

omit [SigmaCompactSpace M] in
/-- The minimum test for the weighted Laplacian with arbitrary smooth drift potential. -/
theorem weightedLaplacian_nonneg_of_localMin (g : SmoothRiemannianMetric I₄ M)
    (weight u : C^∞⟮I₄, M; ℝ⟯) (x : M) (hm : IsLocalMin (u : M → ℝ) x) :
    0 ≤ weightedLaplacian g weight u x := by
  have hu (y : M) := u.contMDiff.mdifferentiable (by simp) y
  have h₀ : gradFun g u x = 0 := by
    rw [← gradient_eq_gradFun]
    exact gradientFun_eq_zero_of_isLocalMin g hm (hu x)
  have hΔ := laplacian_nonneg_at_spatial_min_of_metricCompatible (LeviCivita g) g
    (by simpa [LeviCivita] using leviCivitaConnectionOfMetric_isMetricCompatible g)
    hm (hu x) (Eventually.of_forall hu) ((gradG g u).mdifferentiable x)
  rw [laplacian_levi_eq g u.contMDiff x] at hΔ
  simp only [weightedLaplacian_apply, h₀, map_zero, sub_zero]
  exact hΔ

omit [SigmaCompactSpace M] in
/-- Critical points have scalar curvature one by Hamilton's normalization. -/
theorem Local.scalar_eq_one_of_critical (hs : PositiveSolitonChart g f)
    (x : M) (hx : gradFun g f x = 0) : metricScalarAt g x = 1 := by
  have h := hs.hamilton x
  simpa only [hx, map_zero, add_zero] using h

theorem scalar_eq_one_of_critical (hs : NormalizedSmoothSoliton g f)
    (x : M) (hx : gradFun g f x = 0) : metricScalarAt g x = 1 :=
  Local.scalar_eq_one_of_critical hs.toChart x hx

omit [SigmaCompactSpace M] in
/-- For the positive potential the Ricci tensor is the covariant Hessian. -/
theorem Local.hessian_eq_ricci (hs : PositiveSolitonChart g f) (x : M) (v w : TangentSpace I₄ x) :
    hessFun g f x v w = ricciTensor g x v w := by
  have hsol := hs.soliton
  have h := hsol x v w
  have he : ((-f : C^∞⟮I₄, M; ℝ⟯) : M → ℝ) = (-1 : ℝ) • (f : M → ℝ) := by
    funext y
    simp
  rw [he, hessFun_smul] at h
  change _ + (-1 : ℝ) * hessFun g f x v w = _ at h
  linarith

theorem hessian_eq_ricci (hs : NormalizedSmoothSoliton g f) (x : M) (v w : TangentSpace I₄ x) :
    hessFun g f x v w = ricciTensor g x v w :=
  Local.hessian_eq_ricci hs.toChart x v w

omit [SigmaCompactSpace M] in
/-- A critical minimum of the comparison difference at the initial slope is Einstein
with the exact normalization, independently of a curvature sign hypothesis. -/
theorem Local.ricci_eq_quarter_metric_at_critical_min (hs : PositiveSolitonChart g f)
    (hφ : ContDiff ℝ ∞ φ) (x : M) (hx : gradFun g f x = 0)
    (hm : IsLocalMin (difference g f hφ : M → ℝ) x) (hp : deriv φ (f x) = -(1 / 2))
    (v w : TangentSpace I₄ x) : ricciTensor g x v w = (1 / 4 : ℝ) * g.inner x v w := by
  have hR := Local.scalar_eq_one_of_critical hs x hx
  have hΔ := weightedLaplacian_nonneg_of_localMin g (-f) (difference g f hφ) x hm
  rw [Local.laplacian_difference hs hφ x, hR, hp] at hΔ
  have hnorm : normSq0S g x 2 (metricRicciAt g x) ≤ metricScalarAt g x ^ 2 / 4 := by
    rw [hR]
    linarith
  have hdim : Module.finrank ℝ (Euc 4) = 4 := by simp [Euc]
  rw [ricci_eq_metric_of_normSq_le g x hdim hnorm, hR]

theorem ricci_eq_quarter_metric_at_critical_min (hs : NormalizedSmoothSoliton g f)
    (hφ : ContDiff ℝ ∞ φ) (x : M) (hx : gradFun g f x = 0)
    (hm : IsLocalMin (difference g f hφ : M → ℝ) x) (hp : deriv φ (f x) = -(1 / 2))
    (v w : TangentSpace I₄ x) : ricciTensor g x v w = (1 / 4 : ℝ) * g.inner x v w :=
  Local.ricci_eq_quarter_metric_at_critical_min hs.toChart hφ x hx hm hp v w

omit [SigmaCompactSpace M] in
/-- A zero of the normalized potential under zero-shift comparison has positive definite
Hessian, exactly one quarter of the metric. -/
theorem Local.hessian_eq_quarter_metric_at_tip (hs : PositiveSolitonChart g f)
    (hφ : ContDiff ℝ ∞ φ) (h₀ : φ 0 = 1) (hp : deriv φ 0 = -(1 / 2))
    (hcomp : ∀ y, φ (f y) ≤ metricScalarAt g y) (x : M) (hfx : f x = 0)
    (v w : TangentSpace I₄ x) : hessFun g f x v w = (1 / 4 : ℝ) * g.inner x v w := by
  have hm : IsLocalMin (f : M → ℝ) x := Eventually.of_forall fun y => by
    change f x ≤ f y
    rw [hfx]
    exact hs.potential_nonneg y
  have hx : gradFun g f x = 0 := by
    rw [← gradient_eq_gradFun]
    exact gradientFun_eq_zero_of_isLocalMin g hm (f.contMDiff.mdifferentiable (by simp) x)
  have hmin : IsLocalMin (difference g f hφ : M → ℝ) x := Eventually.of_forall fun y => by
    change difference g f hφ x ≤ difference g f hφ y
    simp only [difference_apply, Local.scalar_eq_one_of_critical hs x hx, hfx, h₀, sub_self]
    exact sub_nonneg.mpr (hcomp y)
  rw [Local.hessian_eq_ricci hs]
  exact Local.ricci_eq_quarter_metric_at_critical_min hs hφ x hx hmin (hfx ▸ hp) v w

theorem hessian_eq_quarter_metric_at_tip (hs : NormalizedSmoothSoliton g f)
    (hφ : ContDiff ℝ ∞ φ) (h₀ : φ 0 = 1) (hp : deriv φ 0 = -(1 / 2))
    (hcomp : ∀ y, φ (f y) ≤ metricScalarAt g y) (x : M) (hfx : f x = 0)
    (v w : TangentSpace I₄ x) : hessFun g f x v w = (1 / 4 : ℝ) * g.inner x v w :=
  Local.hessian_eq_quarter_metric_at_tip hs.toChart hφ h₀ hp hcomp x hfx v w

end BryantComparison
