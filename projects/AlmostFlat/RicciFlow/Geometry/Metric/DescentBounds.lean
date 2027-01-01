/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Quotient
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature

/-! # Metric order and sectional bounds under actual smooth descent

The existing descent construction preserves quadratic-form order and sectional
curvature bounds. Compatibility is the actual equality of pushed fiber metrics
above a common quotient point, not a supplied descended metric.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

/-- Quadratic-form order is preserved by actual metric descent. -/
theorem descendedMetric_inner_self_le (g h : SmoothRiemannianMetric I M)
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f) (hsurj : Function.Surjective f)
    (hg : metricFiberCompatible g f hf) (hh : metricFiberCompatible h f hf)
    (horder : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ h.inner x v v)
    (y : N) (v : TangentSpace I y) :
    (descendedMetric g f hf hsurj hg).inner y v v ≤
      (descendedMetric h f hf hsurj hh).inner y v v := by
  obtain ⟨x, rfl⟩ := hsurj y
  rw [descendedMetric_inner, descendedInner_eq_localPushInner _ _ _ _ hg,
    localPushInner_apply, descendedMetric_inner,
    descendedInner_eq_localPushInner _ _ _ _ hh, localPushInner_apply]
  exact horder x _

variable [I.Boundaryless]

section CrossModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P] [T2Space P]

/-- Sectional curvature is unchanged by a smooth local metric pullback. -/
theorem sectionalCurvature_localPullMetric
    (g : SmoothRiemannianMetric J P) (f : M → P)
    (hf : IsLocalDiffeomorph I J ∞ f) (x : M) (v w : TangentSpace I x) :
    sectionalCurvature (localPullMetric g f hf) x v w =
      sectionalCurvature g (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  rw [sectionalCurvature_eq_metricRm04StandardAt_div,
    sectionalCurvature_eq_metricRm04StandardAt_div, metricRm04StandardAt_localPullMetric]
  simp only [localPullMetric_inner]

/-- A sectional bound pulls back through the actual invertible tangent map. -/
theorem abs_sectionalCurvature_localPullMetric_le
    (g : SmoothRiemannianMetric J P) (f : M → P)
    (hf : IsLocalDiffeomorph I J ∞ f) {K : ℝ}
    (hbound : ∀ x v w, LinearIndependent ℝ ![v, w] → |sectionalCurvature g x v w| ≤ K)
    (x : M) (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    |sectionalCurvature (localPullMetric g f hf) x v w| ≤ K := by
  rw [sectionalCurvature_localPullMetric]
  apply hbound
  let D := hf.mfderivToContinuousLinearEquiv (by simp) x
  convert hvw.map' D.toLinearMap (LinearMap.ker_eq_bot.mpr D.injective) using 1
  ext i
  fin_cases i <;> rfl

end CrossModel

/-- A uniform sectional bound on genuine two-planes passes to the constructed
descended metric. No compactness or connectedness is required for this step. -/
theorem abs_sectionalCurvature_descendedMetric_le (g : SmoothRiemannianMetric I M)
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f) (hsurj : Function.Surjective f)
    (hg : metricFiberCompatible g f hf) {K : ℝ}
    (hbound : ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g x v w| ≤ K)
    (y : N) (v w : TangentSpace I y) (hvw : LinearIndependent ℝ ![v, w]) :
    |sectionalCurvature (descendedMetric g f hf hsurj hg) y v w| ≤ K := by
  obtain ⟨x, rfl⟩ := hsurj y
  let D := hf.mfderivToContinuousLinearEquiv (by simp) x
  have hlin : LinearIndependent ℝ ![D.symm v, D.symm w] := by
    convert hvw.map' D.symm.toLinearMap (LinearMap.ker_eq_bot.mpr D.symm.injective) using 1
    ext i
    fin_cases i <;> rfl
  have h := hbound x (D.symm v) (D.symm w) hlin
  rw [← localPullMetric_descendedMetric g f hf hsurj hg,
    sectionalCurvature_localPullMetric] at h
  have hv : mfderiv I I f x (D.symm v) = v := D.apply_symm_apply v
  have hw : mfderiv I I f x (D.symm w) = w := D.apply_symm_apply w
  rwa [hv, hw] at h

end DifferentialGeometry
