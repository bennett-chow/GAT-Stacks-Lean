/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.WeightedDivergence
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-!
# Linear assembly of two source calibration fields

Weighted divergence is linear in the smooth field. The combined score and
directional errors are explicit linear and quadratic combinations of the
two coordinate scores and three derivative errors. A pointwise energy
bound supplies boundedness of each frequency field.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Weighted divergence is additive on smooth tangent sections. -/
theorem weightedDivergence_smooth_add
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (B H : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    weightedDivergence g m (B + H) x =
      weightedDivergence g m B x + weightedDivergence g m H x := by
  unfold weightedDivergence
  rw [divergence_add (LeviCivita g) inferInstance B.mdifferentiableAt H.mdifferentiableAt]
  change _ + (mvfderiv I m x (B x + H x)) / m x = _
  rw [map_add]
  ring

/-- Constant scalar multiplication commutes with weighted divergence. -/
theorem weightedDivergence_smooth_smul
    (g : SmoothRiemannianMetric I M) (m : M → ℝ) (a : ℝ)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    weightedDivergence g m (a • B) x = a * weightedDivergence g m B x := by
  unfold weightedDivergence
  rw [divergence_const_smul (LeviCivita g) inferInstance a B.mdifferentiableAt]
  change _ + mvfderiv I m x (a • B x) / m x = _
  rw [map_smul]
  simp only [smul_eq_mul]
  ring

/-- Two coordinate scores assemble into the score of the frequency field. -/
theorem weightedDivergence_two_field_score
    (g : SmoothRiemannianMetric I M) (m X Y : M → ℝ) (a b : ℝ)
    (B H : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    weightedDivergence g m (a • B + b • H) x + (a * X x + b * Y x) / 2 =
      a * (weightedDivergence g m B x + X x / 2) +
        b * (weightedDivergence g m H x + Y x / 2) := by
  have hadd := weightedDivergence_smooth_add g m (a • B) (b • H) x
  simp only [ContMDiffSection.coe_smul] at hadd
  rw [hadd, weightedDivergence_smooth_smul g m a B x,
    weightedDivergence_smooth_smul g m b H x]
  ring

omit [FiniteDimensional ℝ E] in
/-- The combined directional error consists of exactly three coordinate errors. -/
theorem directional_two_field_error
    (X Y : C^∞⟮I, M; ℝ⟯) (a b : ℝ)
    (B H : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    mvfderiv I (a • X + b • Y) x ((a • B + b • H) x) - (a ^ 2 + b ^ 2) =
      a ^ 2 * (mvfderiv I X x (B x) - 1) +
      (a * b) * (mvfderiv I Y x (B x) + mvfderiv I X x (H x)) +
      b ^ 2 * (mvfderiv I Y x (H x) - 1) := by
  have hx := (a • X).contMDiff.mdifferentiable (by simp) x
  have hy := (b • Y).contMDiff.mdifferentiable (by simp) x
  have hid : mvfderiv I (a • X + b • Y) x =
      a • mvfderiv I X x + b • mvfderiv I Y x := by
    change mvfderiv I (((a • X : C^∞⟮I, M; ℝ⟯) : M → ℝ) +
      ((b • Y : C^∞⟮I, M; ℝ⟯) : M → ℝ)) x = _
    rw [mvfderiv_add hx hy]
    congr 1
    · ext w
      exact mvfderiv_const_mul_apply a w (X.contMDiff.mdifferentiable (by simp) x)
    · ext w
      exact mvfderiv_const_mul_apply b w (Y.contMDiff.mdifferentiable (by simp) x)
  rw [hid]
  change (a • mvfderiv I X x + b • mvfderiv I Y x) (a • B x + b • H x) - _ = _
  simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
  ring
end DifferentialGeometry.Geometry.Operator
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Bounded coordinate fields give a quantitative bound for their linear combination. -/
theorem metric_energy_two_field_le
    (g : SmoothRiemannianMetric I M) (a b CB CH : ℝ)
    (B H : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hB : ∀ x, g.inner x (B x) (B x) ≤ CB ^ 2)
    (hH : ∀ x, g.inner x (H x) (H x) ≤ CH ^ 2) (x : M) :
    g.inner x ((a • B + b • H) x) ((a • B + b • H) x) ≤
      2 * (a ^ 2 * CB ^ 2 + b ^ 2 * CH ^ 2) := by
  change g.inner x (a • B x + b • H x) (a • B x + b • H x) ≤ _
  have hn := metric_inner_self_nonneg g x (a • B x - b • H x)
  have hid :
      g.inner x (a • B x + b • H x) (a • B x + b • H x) +
        g.inner x (a • B x - b • H x) (a • B x - b • H x) =
      2 * (a ^ 2 * g.inner x (B x) (B x) + b ^ 2 * g.inner x (H x) (H x)) := by
    simp only [map_add, add_apply, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
    ring
  have hb := mul_le_mul_of_nonneg_left (hB x) (sq_nonneg a)
  have hh := mul_le_mul_of_nonneg_left (hH x) (sq_nonneg b)
  linarith
end DifferentialGeometry.Geometry.Operator
