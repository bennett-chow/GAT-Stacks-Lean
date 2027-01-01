/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.PoissonComposition

/-! Quantitative scalar composition of actual smooth functions. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth scalar composition preserves quantitative gradient and absolute
Laplacian control with the actual first and second derivative bounds. -/
theorem gradient_laplacian_comp_bounds
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {A B G D : ℝ}
    (hA : |deriv ψ (f x)| ≤ A) (hB : |deriv (deriv ψ) (f x)| ≤ B)
    (hg : normGradSqFun g f x ≤ G) (hl : |laplacian (LeviCivita g) g f x| ≤ D) :
    normGradSqFun g (fun y => ψ (f y)) x ≤ A ^ 2 * G ∧
      |laplacian (LeviCivita g) g (fun y => ψ (f y)) x| ≤ A * D + B * G := by
  have hE0 := normGradSqFun_nonneg g f x
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hψd := hψ.differentiable (by simp)
  have hψdd : Differentiable ℝ (deriv ψ) :=
    ((hψ.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).deriv' (n := 1)).differentiable (by simp)
  constructor
  · have hgrad := gradientFun_comp g (hψd (f x)) (hf.mdifferentiableAt (by simp))
    simp only [gradient_eq_gradFun] at hgrad
    rw [normGradSqFun_def, hgrad, SmoothRiemannianMetric.metric_inner_smul_self]
    change deriv ψ (f x) ^ 2 * normGradSqFun g f x ≤ _
    have hs : deriv ψ (f x) ^ 2 ≤ A ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hA0).mpr hA
    exact (mul_le_mul_of_nonneg_right hs hE0).trans
      (mul_le_mul_of_nonneg_left hg (sq_nonneg A))
  · rw [laplacian_comp_of_eventually_differentiable (LeviCivita g) g
      (Eventually.of_forall hψd) (hψdd (f x))
      (Eventually.of_forall (hf.mdifferentiable (by simp)))
      ((gradientFun_contMDiffAt g hf.contMDiffAt).mdifferentiableAt (by simp))]
    change |deriv ψ (f x) * laplacian (LeviCivita g) g f x +
      deriv (deriv ψ) (f x) * normGradSqFun g f x| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hE0]
    exact add_le_add (mul_le_mul hA hl (abs_nonneg _) hA0)
      (mul_le_mul hB hg hE0 hB0)
end DifferentialGeometry
