/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.RadialGradient
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientLipschitz

/-! # An intrinsic 1-Lipschitz reference for a nearly unit scalar coordinate -/

noncomputable section

open Set Manifold
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Centering and dividing by the gradient bound gives a true 1-Lipschitz
reference on the inner ball, within rδ of the unscaled original function.
The reference keeps the exact value at the basepoint. -/
theorem exists_lipschitz_reference_of_ball_gradient_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {r S δ : ℝ} (hr : 0 < r) (hS : 3 * r < S) (hδ : 0 ≤ δ) (f : M → ℝ)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g o S))
    (hgrad : ∀ x ∈ riemannianBallOf g o S, Real.sqrt (normGradSqFun g f x) ≤ 1 + δ) :
    ∃ b : M → ℝ, b o = f o ∧
      (∀ x ∈ riemannianBallOf g o r, ∀ y ∈ riemannianBallOf g o r,
        |b x - b y| ≤ (riemannianEDistOf g x y).toReal) ∧
      ∀ x ∈ riemannianBallOf g o r, |f x - b x| ≤ r * δ := by
  let C := 1 + δ
  have hC : 0 < C := by dsimp [C]; positivity
  let K := Real.toNNReal C
  have hcoe : (K : ℝ) = C := Real.coe_toNNReal _ hC.le
  let b := fun x => f o + (f x - f o) / C
  refine ⟨b, by dsimp [b]; ring, ?_, ?_⟩
  · intro x hx y hy
    have h := enorm_sub_le_edist_mul_of_ball_gradient_bound g hg o hr.le hS hf
      (K := K) (by intro w hw; rw [hcoe]; exact hgrad w hw)
      (x := x) (y := y) (show riemannianEDistOf g o x ≤ _ from hx.le)
      (show riemannianEDistOf g o y ≤ _ from hy.le)
    rw [Real.enorm_eq_ofReal_abs] at h
    have hh := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (riemannianEDistOf_ne_top g x y) ENNReal.coe_ne_top) h
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.coe_toReal, hcoe,
      abs_sub_comm (f y)] at hh
    have he : b x - b y = (f x - f y) / C := by dsimp [b]; ring
    rw [he, abs_div, abs_of_pos hC, div_le_iff₀ hC]
    exact hh
  · intro x hx
    have hsub := riemannianBallOf_mono g o (show r ≤ S by linarith)
    have hbound := abs_sub_le_radius_mul_of_gradient_bound g hg o hr hC.le (hf.mono hsub)
      (fun y hy => hgrad y (hsub hy)) hx
    have he : f x - b x = (f x - f o) * δ / C := by
      dsimp [b]
      field_simp [hC.ne']
      dsimp [C]
      ring
    rw [he, abs_div, abs_mul, abs_of_nonneg hδ, abs_of_pos hC, div_le_iff₀ hC]
    exact (mul_le_mul_of_nonneg_right hbound hδ).trans_eq (by ring)

end DifferentialGeometry
