/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
/-! # Intrinsic reciprocal calculus

Smoothness and the two derivative identities require only nonvanishing of the
original scalar function. The reciprocal is never extended across a zero.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
namespace RicciFlow.Geometry.Operator
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The reciprocal of a nowhere zero smooth scalar is smooth. -/
theorem contMDiff_reciprocal {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hne : ∀ x, f x ≠ 0) : ContMDiff I 𝓘(ℝ) ∞ (fun x => (f x)⁻¹) := by
  intro x
  exact (contDiffAt_inv ℝ (hne x)).comp_contMDiffAt hf.contMDiffAt

omit [T2Space M] in
/-- Intrinsic derivative of a reciprocal, without an artificial extension across zero. -/
theorem mvfderiv_reciprocal (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {x : M} (hne : f x ≠ 0) (v : TangentSpace I x) :
    mvfderiv (I := I) (fun z => (f z)⁻¹) x v =
      -((f x)⁻¹)^2 * mvfderiv (I := I) f x v := by
  rw [← inner_gradientFun g, gradientFun_comp g (differentiableAt_inv hne)
    (hf.mdifferentiable (by simp) x), deriv_inv]
  simp only [map_smul, smul_apply, smul_eq_mul, inner_gradientFun, inv_pow]

omit [T2Space M] in
/-- Reciprocal Laplacian with the exact gradient correction. -/
theorem laplacian_reciprocal (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hne : ∀ z, f z ≠ 0) (x : M) :
    laplacian (LeviCivita g) g (fun z => (f z)⁻¹) x =
      -((f x)⁻¹)^2 * laplacian (LeviCivita g) g f x +
      2 * ((f x)⁻¹)^3 * g.inner x (gradientFun g f x) (gradientFun g f x) := by
  have hi := contMDiff_reciprocal hf hne
  have hp := laplacian_mul_at (LeviCivita g) g
    (Eventually.of_forall (hf.mdifferentiable (by simp)))
    (Eventually.of_forall (hi.mdifferentiable (by simp)))
    ((gradientFun_smooth g hf).mdifferentiable (by simp) x)
    ((gradientFun_smooth g hi).mdifferentiable (by simp) x)
  have he : (fun z => f z * (f z)⁻¹) = fun _ => (1 : ℝ) := by
    funext z
    exact mul_inv_cancel₀ (hne z)
  rw [he, laplacian_const, gradientFun_comp g (differentiableAt_inv (hne x))
    (hf.mdifferentiable (by simp) x), deriv_inv] at hp
  simp only [map_smul, smul_eq_mul] at hp
  field_simp [hne x] at hp ⊢
  nlinarith [hp]
end RicciFlow.Geometry.Operator
