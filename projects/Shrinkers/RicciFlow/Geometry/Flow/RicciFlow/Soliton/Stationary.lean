/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Canonical

/-! # Ricci-flat solitons have stationary canonical metric families -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow.Soliton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Vanishing Ricci tensor makes the actual canonical metric stationary.
This holds for every soliton parameter and for the totalized metric family. -/
theorem canonicalMetricFamily_eq_of_ricciTensor_zero
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (sigma : ℝ)
    (hcomplete : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f sigma)
    (hric : ∀ x : M, ∀ v w : TangentSpace I x, ricciTensor g x v w = 0) (t : ℝ) :
    canonicalMetricFamily g f sigma hcomplete hsol t = g := by
  by_cases ht : t ∈ canonicalTimeDomain sigma
  · have hopen : IsOpen (canonicalTimeDomain sigma) :=
      isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
    have hconvex : Convex ℝ (canonicalTimeDomain sigma) := by
      intro x hx y hy a b ha hb hab
      change 0 < 1 - sigma * (a * x + b * y)
      change 0 < 1 - sigma * x at hx
      change 0 < 1 - sigma * y at hy
      have heq : a * (1 - sigma * x) + b * (1 - sigma * y) =
          1 - sigma * (a * x + b * y) := by
        calc
          _ = (a + b) - sigma * (a * x + b * y) := by ring
          _ = _ := by rw [hab]
      rw [← heq]
      rcases ha.eq_or_lt with ha0 | ha0
      · rw [← ha0, zero_add] at hab
        simp only [← ha0, zero_mul, zero_add, hab, one_mul]
        exact hy
      · exact add_pos_of_pos_of_nonneg (mul_pos ha0 hx) (mul_nonneg hb hy.le)
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have hderiv : ∀ q ∈ canonicalTimeDomain sigma,
        HasDerivAt (fun r => (canonicalMetricFamily g f sigma hcomplete hsol r).inner x v w)
          0 q := by
      intro q hq
      have hd := canonicalMetricFamily_ricciFlow g f sigma hcomplete hsol hq x v w
      rw [canonicalMetricFamily_eq g f sigma hcomplete hsol hq,
        canonicalMetric, ricciTensor_pullback, ricciTensor_scaleMetric, hric, mul_zero] at hd
      exact hd
    have heq := hopen.is_const_of_deriv_eq_zero hconvex.isPreconnected
      (fun q hq => (hderiv q hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (hderiv q hq).deriv) ht (zero_mem_canonicalTimeDomain sigma)
    simpa only [canonicalMetricFamily_zero] using heq
  · simp only [canonicalMetricFamily, dite_eq_right ht]

end RicciFlow.Geometry.Flow.Soliton
