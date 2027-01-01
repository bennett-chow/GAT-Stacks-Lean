/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.GradientNorm

/-! # Absorbing the cutoff cross term in the Bochner identity -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- If `|grad χ|² ≤ δ χ`, Young's inequality absorbs the gradient-energy
cross term into `ε χ |Hess u|² + (4δ/ε)|grad u|²`. The positive absorption
parameter can later tend to zero after Hessian integrability has been proved. -/
theorem abs_cutoff_gradient_energy_cross_le
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (χ : M → ℝ) (x : M) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hχ : 0 ≤ χ x) (hdχ : normGradSqFun g χ x ≤ δ * χ x) :
    |2 * g.inner x (gradientFun g χ x) (gradientFun g (normGradSqFun g u) x)| ≤
      ε * χ x * normSq0S g x 2 (hessTensorAt g u x) + 4 * δ / ε * normGradSqFun g u x := by
  let A := normSq0S g x 2 (hessTensorAt g u x)
  let B := normGradSqFun g χ x
  let C := normGradSqFun g u x
  have hA : 0 ≤ A := normSq0S_nonneg _ _ _ _
  have hB : 0 ≤ B := normGradSqFun_nonneg _ _ _
  have hC : 0 ≤ C := normGradSqFun_nonneg _ _ _
  obtain ⟨e, he⟩ := exists_orthonormal_basis g x
  have hh := abs_apply_le_sqrt_normSq0S g x 2 e he (hessTensorAt g u x)
    (vec2 (gradientFun g χ x) (gradientFun g u x))
  rw [hessTensorAt_apply] at hh
  simp only [Fin.prod_univ_two, vec2] at hh
  change |hessFun g u x (gradientFun g χ x) (gradientFun g u x)| ≤
    Real.sqrt A * (Real.sqrt B * Real.sqrt C) at hh
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sq_sqrt hC] at hs
  have hδb : A * (B * C) ≤ A * (δ * χ x * C) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdχ hC) hA
  rw [g.symm x (gradientFun g χ x), inner_gradient_normGradSq_eq_two_hess_apply g hu]
  change |2 * (2 * hessFun g u x (gradientFun g χ x) (gradientFun g u x))| ≤
    ε * χ x * A + 4 * δ / ε * C
  have hright : 0 ≤ ε * χ x * A + 4 * δ / ε * C := by positivity
  have hz := sq_nonneg (ε * χ x * A - 4 * δ / ε * C)
  have he : (ε * χ x * A) * (4 * δ / ε * C) = 4 * δ * χ x * A * C := by
    field_simp
  have hsum := sq_abs (2 * (2 * hessFun g u x (gradientFun g χ x) (gradientFun g u x)))
  nlinarith only [hs, hδb, hz, he, hsum, abs_nonneg
    (2 * (2 * hessFun g u x (gradientFun g χ x) (gradientFun g u x))), hright]
end DifferentialGeometry.Geometry.Operator
