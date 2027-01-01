/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.NormalizedAverageDerivatives

/-! # Bounds from centered moments of a normalized average -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- A positive lower mass converts a centered first-moment bound into an
actual differential bound, without bounding the numerator's absolute size. -/
theorem normalized_average_differential_bound
    (g : SmoothRiemannianMetric I M) {A N : M → ℝ}
    (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hN : ContMDiff I 𝓘(ℝ) ∞ N)
    (hpos : ∀ x, 0 < N x) (x : M) {m C : ℝ} (hm : 0 < m) (hmN : m ≤ N x)
    (v : TangentSpace I x)
    (hfirst : |mvfderiv I A x v - (A x / N x) * mvfderiv I N x v| ≤
      C * Real.sqrt (g.inner x v v)) :
    |mvfderiv I (fun y => A y / N y) x v| ≤ (C / m) * Real.sqrt (g.inner x v v) := by
  have hid := normalized_average_differential hA hN hpos x v
  dsimp only at hid
  have hn : N x * |mvfderiv I (fun y => A y / N y) x v| ≤
      C * Real.sqrt (g.inner x v v) := by
    rw [← abs_of_pos (hpos x), ← abs_mul, hid]
    exact hfirst
  have hb : m * |mvfderiv I (fun y => A y / N y) x v| ≤
      C * Real.sqrt (g.inner x v v) :=
    (mul_le_mul_of_nonneg_right hmN (abs_nonneg _)).trans hn
  calc
    _ ≤ (C * Real.sqrt (g.inner x v v)) / m :=
      (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using hb)
    _ = (C / m) * Real.sqrt (g.inner x v v) := by ring

/-- Centered second moments and the first derivative of the mass control the
actual two-sided Hessian of the quotient. No Hessian bound for the quotient is
an input. -/
theorem normalized_average_hessian_bound
    (g : SmoothRiemannianMetric I M) {A N : M → ℝ}
    (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hN : ContMDiff I 𝓘(ℝ) ∞ N)
    (hpos : ∀ x, 0 < N x) (x : M) {m D C₁ C₂ : ℝ}
    (hm : 0 < m) (hmN : m ≤ N x) (hD : 0 ≤ D)
    (v : TangentSpace I x)
    (hfirst : |mvfderiv I A x v - (A x / N x) * mvfderiv I N x v| ≤
      C₁ * Real.sqrt (g.inner x v v))
    (hmass : |mvfderiv I N x v| ≤ D * Real.sqrt (g.inner x v v))
    (hsecond : |hessFun g A x v v - (A x / N x) * hessFun g N x v v| ≤
      C₂ * g.inner x v v) :
    |hessFun g (fun y => A y / N y) x v v| ≤
      ((C₂ + 2 * D * (C₁ / m)) / m) * g.inner x v v := by
  let F := fun y => A y / N y
  have hd : |mvfderiv I F x v| ≤ (C₁ / m) * Real.sqrt (g.inner x v v) :=
    normalized_average_differential_bound g hA hN hpos x hm hmN v hfirst
  have hi := normalized_average_hessian g hA hN hpos x v v
  change N x * hessFun g F x v v = _ at hi
  have hq := metric_inner_self_nonneg g x v
  have hcross : |mvfderiv I N x v * mvfderiv I F x v| ≤
      D * (C₁ / m) * g.inner x v v := by
    rw [abs_mul]
    calc
      _ ≤ (D * Real.sqrt (g.inner x v v)) *
          ((C₁ / m) * Real.sqrt (g.inner x v v)) :=
        mul_le_mul hmass hd (abs_nonneg _) (by positivity)
      _ = D * (C₁ / m) * g.inner x v v := by
        calc
          _ = D * (C₁ / m) * (Real.sqrt (g.inner x v v)) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hq]
  have hn : N x * |hessFun g F x v v| ≤
      (C₂ + 2 * D * (C₁ / m)) * g.inner x v v := by
    rw [← abs_of_pos (hpos x), ← abs_mul, hi]
    have h := abs_add_le
      (hessFun g A x v v - F x * hessFun g N x v v)
      (-(2 * (mvfderiv I N x v * mvfderiv I F x v)))
    have he : hessFun g A x v v - F x * hessFun g N x v v -
        mvfderiv I N x v * mvfderiv I F x v - mvfderiv I F x v * mvfderiv I N x v =
        hessFun g A x v v - F x * hessFun g N x v v -
          2 * (mvfderiv I N x v * mvfderiv I F x v) := by ring
    rw [he]
    simp only [← sub_eq_add_neg, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    rw [abs_mul] at hcross
    change |hessFun g A x v v - F x * hessFun g N x v v| ≤ _ at hsecond
    linarith
  have hb : m * |hessFun g F x v v| ≤
      (C₂ + 2 * D * (C₁ / m)) * g.inner x v v :=
    (mul_le_mul_of_nonneg_right hmN (abs_nonneg _)).trans hn
  calc
    _ ≤ ((C₂ + 2 * D * (C₁ / m)) * g.inner x v v) / m :=
      (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using hb)
    _ = ((C₂ + 2 * D * (C₁ / m)) / m) * g.inner x v v := by ring

end RicciFlow.Geometry.Operator
