/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineChartDistance
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # A fixed unit covector has a common gradient along a Ricci-nonnegative flow

The proof uses metric monotonicity and positivity of a genuine squared norm.
There is no time differentiability premise on the gradient field.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Ordered actual positive metrics with the same unit covector have the same
gradient vector. No derivative of the metric or covector is needed. -/
theorem gradientFun_eq_of_metric_le_of_unit
    (g₀ g₁ : SmoothRiemannianMetric I M) (b : M → ℝ) (x : M)
    (hle : ∀ v : TangentSpace I x, g₁.inner x v v ≤ g₀.inner x v v)
    (h₀ : g₀.inner x (gradientFun g₀ b x) (gradientFun g₀ b x) = 1)
    (h₁ : g₁.inner x (gradientFun g₁ b x) (gradientFun g₁ b x) = 1) :
    gradientFun g₀ b x = gradientFun g₁ b x := by
  let v := gradientFun g₀ b x
  let w := gradientFun g₁ b x
  have hpair : g₁.inner x w v = 1 := by
    change g₁.inner x (gradientFun g₁ b x) (gradientFun g₀ b x) = 1
    rw [inner_gradientFun, ← inner_gradientFun g₀ b x]
    exact h₀
  have hnorm : g₁.inner x (v-w) (v-w) ≤ 0 := by
    have hv := hle v
    change g₀.inner x v v = 1 at h₀
    change g₁.inner x w w = 1 at h₁
    have hvw : g₁.inner x v w = 1 := (g₁.symm x v w).trans hpair
    calc
      g₁.inner x (v-w) (v-w) =
          g₁.inner x v v - g₁.inner x v w - g₁.inner x w v + g₁.inner x w w := by
        simp only [map_sub,sub_apply]
        ring
      _ ≤ 0 := by rw [hvw,hpair,h₁]; linarith
  have hzero : v-w = 0 := by
    by_contra hn
    exact (not_lt_of_ge hnorm) (g₁.pos x (v-w) hn)
  exact sub_eq_zero.mp hzero

/-- On an actual Ricci-nonnegative native flow, a fixed coordinate with unit
gradient at every time has the same actual gradient vector at every time. -/
theorem gradientFun_time_eq_of_nonneg_ricci
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) (hT : Convex ℝ T)
    (hRic : ∀ r ∈ T, ∀ x : M, ∀ v : TangentSpace I x,
      0 ≤ ricciTensor (g r) x v v)
    (b : M → ℝ) (hunit : ∀ r ∈ T, ∀ x,
      (g r).inner x (gradientFun (g r) b x) (gradientFun (g r) b x) = 1)
    {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) (x : M) :
    gradientFun (g s) b x = gradientFun (g t) b x := by
  rcases le_total s t with hst | hts
  · exact gradientFun_eq_of_metric_le_of_unit (g s) (g t) b x
      (fun v => metric_quad_antitoneOn_of_nonneg_ricci hg hT hRic x v hs ht hst)
      (hunit s hs x) (hunit t ht x)
  · exact (gradientFun_eq_of_metric_le_of_unit (g t) (g s) b x
      (fun v => metric_quad_antitoneOn_of_nonneg_ricci hg hT hRic x v ht hs hts)
      (hunit t ht x) (hunit s hs x)).symm
end RicciFlow.VolumeDichotomy
