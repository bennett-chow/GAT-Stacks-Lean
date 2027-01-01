/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HessianProduct

/-! # Centered derivative identities for a normalized geometric average

The numerator and positive mass are actual smooth scalar functions. These
identities isolate the centered moments needed to estimate a smoothing kernel;
they assert no existence or estimates for that kernel.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Differentiating a normalized numerator leaves a centered first moment. -/
theorem normalized_average_differential {A N : M → ℝ}
    (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hN : ContMDiff I 𝓘(ℝ) ∞ N)
    (hpos : ∀ x, 0 < N x) (x : M) (v : TangentSpace I x) :
    let F := fun y => A y / N y
    N x * mvfderiv I F x v = mvfderiv I A x v - F x * mvfderiv I N x v := by
  let F := fun y => A y / N y
  have hF : ContMDiff I 𝓘(ℝ) ∞ F := hA.div₀ hN (fun y => (hpos y).ne')
  have he : (fun y => N y * F y) = A := by
    funext y
    exact mul_div_cancel₀ (A y) (hpos y).ne'
  have hd := DifferentialGeometry.Geometry.Operator.mvfderiv_mul v
    (hN.mdifferentiable (by simp) x) (hF.mdifferentiable (by simp) x)
  rw [he] at hd
  dsimp only
  change N x * mvfderiv I F x v = mvfderiv I A x v - F x * mvfderiv I N x v
  linarith

/-- The normalized Hessian is a centered second moment minus the two
normalization-gradient terms. -/
theorem normalized_average_hessian (g : SmoothRiemannianMetric I M) {A N : M → ℝ}
    (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hN : ContMDiff I 𝓘(ℝ) ∞ N)
    (hpos : ∀ x, 0 < N x) (x : M) (v w : TangentSpace I x) :
    let F := fun y => A y / N y
    N x * hessFun g F x v w = hessFun g A x v w - F x * hessFun g N x v w -
      mvfderiv I N x v * mvfderiv I F x w - mvfderiv I F x v * mvfderiv I N x w := by
  let F := fun y => A y / N y
  have hF : ContMDiff I 𝓘(ℝ) ∞ F := hA.div₀ hN (fun y => (hpos y).ne')
  have he : (fun y => N y * F y) = A := by
    funext y
    exact mul_div_cancel₀ (A y) (hpos y).ne'
  have hh := hessian_product g hN hF x v w
  rw [he] at hh
  dsimp only
  change N x * hessFun g F x v w = hessFun g A x v w - F x * hessFun g N x v w -
    mvfderiv I N x v * mvfderiv I F x w - mvfderiv I F x v * mvfderiv I N x w
  linarith

end RicciFlow.Geometry.Operator
