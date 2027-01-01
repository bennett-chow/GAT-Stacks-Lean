/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Operator.HessianComposition
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The scalar second fundamental form of a regular sublevel boundary -/

noncomputable section
open Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The outward normal to the regular sublevel set of a smooth real function. -/
def levelNormal (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) : TangentSpace I x :=
  (Real.sqrt (normGradSqFun g f x))⁻¹ • gradFun g f x

/-- Positive on boundaries of Euclidean balls for their outward unit normal. -/
def levelSecondForm (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    (v w : TangentSpace I x) : ℝ := g.inner x ((LeviCivita g) (levelNormal g f) x v) w

omit [I.Boundaryless] [T2Space M] in
theorem levelNormal_unit (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    (hreg : 0 < normGradSqFun g f x) :
    g.inner x (levelNormal g f x) (levelNormal g f x) = 1 := by
  simp only [levelNormal,map_smul,smul_apply,smul_eq_mul]
  change (Real.sqrt (normGradSqFun g f x))⁻¹ *
    ((Real.sqrt (normGradSqFun g f x))⁻¹ * normGradSqFun g f x) = 1
  field_simp [(Real.sqrt_pos.mpr hreg).ne']
  nlinarith [Real.sq_sqrt hreg.le]

omit [I.Boundaryless] [T2Space M] in
theorem levelNormal_orthogonal (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    (w : TangentSpace I x) (htan : mfderiv I 𝓘(ℝ) f x w = 0) :
    g.inner x (levelNormal g f x) w = 0 := by
  simp only [levelNormal,map_smul,smul_apply,inner_gradFun,htan]
  change _ * (0 : ℝ) = 0
  exact mul_zero _

/-- The covariant derivative of the outward unit normal equals the Hessian divided by the
gradient norm in a tangent direction, with the original metric and its Levi-Civita connection. -/
theorem levelSecondForm_eq_hessian (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v w : TangentSpace I x)
    (hreg : 0 < normGradSqFun g f x) (htan : mfderiv I 𝓘(ℝ) f x w = 0) :
    levelSecondForm g f x v w = hessFun g f x v w / Real.sqrt (normGradSqFun g f x) := by
  let a (y : M) := (Real.sqrt (normGradSqFun g f y))⁻¹
  have hgrad := (gradFun_contMDiff_total g hf).mdifferentiable (by simp) x
  have hs : MDifferentiableAt I 𝓘(ℝ) (fun y => Real.sqrt (normGradSqFun g f y)) x :=
    ((Real.contDiffAt_sqrt (n := ∞) hreg.ne').differentiableAt (by simp)).mdifferentiableAt.comp x
      ((normGradSqFun_contMDiff g hf).mdifferentiableAt (by simp))
  have ha : MDifferentiableAt I 𝓘(ℝ) a x := hs.inv (Real.sqrt_pos.mpr hreg).ne'
  have h := congrArg (fun T => T v) ((LeviCivita g).isCovariantDerivativeOnUniv.leibniz hgrad ha)
  change (LeviCivita g).toFun (levelNormal g f) x v = _ at h
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply] at h
  rw [levelSecondForm,h]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,inner_gradFun,htan]
  rw [← hessFun_eq_cov_grad g hf]
  change a x * hessFun g f x v w + (mvfderiv I a x v : ℝ)*0 = _
  rw [mul_zero,add_zero]
  exact inv_mul_eq_div _ _

end DifferentialGeometry.FourManifold
