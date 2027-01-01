/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.LocalAffineJets
import RicciFlow.Geometry.Operator.SquaredDistanceDefect
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! Actual gradient and scalar-defect perturbation inequalities. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The output gradient is controlled by the input and actual difference gradients. -/
theorem normGradSq_le_input_add_difference (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x) :
    normGradSqFun g h x ≤ 2 * normGradSqFun g f x +
      2 * normGradSqFun g (fun y => h y - f y) x := by
  have he := gradFun_affine_two g 1 (-1) 0 hh hf
  simp only [one_mul, neg_one_mul, add_zero, one_smul, neg_one_smul, ← sub_eq_add_neg] at he
  have hp := metric_inner_self_nonneg g x (gradFun g h x - (2 : ℝ) • gradFun g f x)
  unfold normGradSqFun
  rw [he]
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul] at hp ⊢
  linarith only [hp]

/-- Perturbing the potential controls the squared distance defect using the
two gradient bounds, the actual gradient error and the actual scalar error. -/
theorem squaredDistanceDefect_sq_le_of_gradient_bounds (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x) {F H : ℝ}
    (hF : normGradSqFun g f x ≤ F) (hH : normGradSqFun g h x ≤ H) :
    squaredDistanceDefect g h x ^ 2 ≤ 2 * squaredDistanceDefect g f x ^ 2 +
      8 * (H + F) * normGradSqFun g (fun y => h y - f y) x + 64 * (h x - f x) ^ 2 := by
  have he := gradFun_affine_two g 1 (-1) 0 hh hf
  simp only [one_mul, neg_one_mul, add_zero, one_smul, neg_one_smul, ← sub_eq_add_neg] at he
  let v := gradFun g h x
  let w := gradFun g f x
  have hsum : g.inner x (v + w) (v + w) ≤
      2 * normGradSqFun g h x + 2 * normGradSqFun g f x := by
    have hp := metric_inner_self_nonneg g x (v - w)
    dsimp only [v, w, normGradSqFun]
    simp only [map_add, add_apply, map_sub, sub_apply] at hp ⊢
    dsimp only [v, w] at hp
    linarith only [hp]
  have hpair : g.inner x (gradFun g (fun y => h y - f y) x) (v + w) =
      normGradSqFun g h x - normGradSqFun g f x := by
    rw [he]
    dsimp only [v, w, normGradSqFun]
    simp only [map_sub, sub_apply, map_add]
    rw [g.symm x (gradFun g f x) (gradFun g h x)]
    ring
  have hcs := g.metric_inner_cauchy_schwarz_sq x
    (gradFun g (fun y => h y - f y) x) (v + w)
  rw [hpair] at hcs
  change (normGradSqFun g h x - normGradSqFun g f x) ^ 2 ≤
    normGradSqFun g (fun y => h y - f y) x * g.inner x (v + w) (v + w) at hcs
  have hG0 := normGradSqFun_nonneg g (fun y => h y - f y) x
  have henergy : (normGradSqFun g h x - normGradSqFun g f x) ^ 2 ≤
      2 * (H + F) * normGradSqFun g (fun y => h y - f y) x := by
    have hb := hcs.trans (mul_le_mul_of_nonneg_left hsum hG0)
    nlinarith only [hb, mul_nonneg hG0 (sub_nonneg.mpr hF),
      mul_nonneg hG0 (sub_nonneg.mpr hH)]
  have h₁ := sq_nonneg ((normGradSqFun g h x - normGradSqFun g f x) + 4 * (h x - f x))
  have h₂ := sq_nonneg (squaredDistanceDefect g f x -
    ((normGradSqFun g h x - normGradSqFun g f x) - 4 * (h x - f x)))
  unfold squaredDistanceDefect at h₂ ⊢
  nlinarith only [henergy, h₁, h₂]

end RicciFlow.Geometry.Operator
