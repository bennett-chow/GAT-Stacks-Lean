/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarGradient
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Upper original Gram Jacobian from transformed splitting gradients

A lower triangular change of the two gradients multiplies their Gram
determinant by the square of the product of its diagonal entries. Bounds for
both transformed gradient norms and a positive determinant lower bound give
an upper bound for the ORIGINAL Jacobian used by reciprocal coarea.
-/
set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Manifold.Coarea
section Vectors
variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The two transformed gradients control the original area Jacobian. The
constants and determinant lower bound are ordinary finite real numbers. -/
theorem sqrt_two_gram_le_of_triangular_gradient_bounds
    (g : SmoothRiemannianMetric I M) (x : M) (U V : TangentSpace I x)
    (a b c : ℝ) {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hdet : d ≤ a * c)
    (hfirst : g.inner x (a • U) (a • U) ≤ C)
    (hsecond : g.inner x (b • U + c • V) (b • U + c • V) ≤ C) :
    Real.sqrt (g.inner x U U * g.inner x V V - g.inner x U V ^ 2) ≤ C / d := by
  let D := g.inner x U U * g.inner x V V - g.inner x U V ^ 2
  have hD : 0 ≤ D := by
    have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x U V
    dsimp only [D]
    linarith only [hcs]
  have hid :
      g.inner x (a • U) (a • U) *
          g.inner x (b • U + c • V) (b • U + c • V) -
        g.inner x (a • U) (b • U + c • V) ^ 2 = (a * c) ^ 2 * D := by
    simp only [map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, g.symm x V U, D]
    ring
  have hprod := mul_le_mul hfirst hsecond
    (metric_inner_self_nonneg g x (b • U + c • V)) hC
  have hscale : (a * c) ^ 2 * D ≤ C ^ 2 := by
    rw [← hid]
    nlinarith only [hprod, sq_nonneg (g.inner x (a • U) (b • U + c • V))]
  have hdac : d ^ 2 ≤ (a * c) ^ 2 :=
    (sq_le_sq₀ hd.le (hd.le.trans hdet)).mpr hdet
  have hbound : d ^ 2 * D ≤ C ^ 2 :=
    (mul_le_mul_of_nonneg_right hdac hD).trans hscale
  apply (Real.sqrt_le_iff).mpr
  refine ⟨div_nonneg hC hd.le, ?_⟩
  rw [div_pow]
  exact (le_div_iff₀ (sq_pos_of_pos hd)).mpr (by nlinarith only [hbound])

end Vectors
section Scalars
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The upper Jacobian estimate for the ACTUAL two scalar gradients.
Their linear-combination gradient laws are proved from differentiability. -/
theorem sqrt_spatialTwoScalarGram_le_of_triangular_coordinate_bounds
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x)
    (a b c : ℝ) {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hdet : d ≤ a * c)
    (hfirst : normGradSqFun g (fun y => a * f y) x ≤ C)
    (hsecond : normGradSqFun g (fun y => b * f y + c * h y) x ≤ C) :
    Real.sqrt (spatialTwoScalarGram g f h x).det ≤ C / d := by
  have hfa : gradientFun g (fun y => a * f y) x = a • gradientFun g f x :=
    gradientFun_const_smul g a hf
  have hbc : gradientFun g (fun y => b * f y + c * h y) x =
      b • gradientFun g f x + c • gradientFun g h x := by
    have hbf : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => b * f y) x :=
      mdifferentiableAt_const.mul hf
    have hch : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => c * h y) x :=
      mdifferentiableAt_const.mul hh
    rw [gradientFun_add g hbf hch]
    change gradientFun g (b • f) x + gradientFun g (c • h) x = _
    rw [gradientFun_const_smul g b hf, gradientFun_const_smul g c hh]
  have hf' : g.inner x (a • gradientFun g f x) (a • gradientFun g f x) ≤ C := by
    change g.inner x (gradientFun g (fun y => a * f y) x)
      (gradientFun g (fun y => a * f y) x) ≤ C at hfirst
    rwa [hfa] at hfirst
  have hh' : g.inner x (b • gradientFun g f x + c • gradientFun g h x)
      (b • gradientFun g f x + c • gradientFun g h x) ≤ C := by
    change g.inner x (gradientFun g (fun y => b * f y + c * h y) x)
      (gradientFun g (fun y => b * f y + c * h y) x) ≤ C at hsecond
    rwa [hbc] at hsecond
  have he := sqrt_two_gram_le_of_triangular_gradient_bounds g x
    (gradientFun g f x) (gradientFun g h x) a b c hC hd hdet hf' hh'
  simpa only [spatialTwoScalarGram, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    g.symm x (gradientFun g h x) (gradientFun g f x), pow_two] using he

end Scalars
end RicciFlow.Analysis.Manifold.Coarea
