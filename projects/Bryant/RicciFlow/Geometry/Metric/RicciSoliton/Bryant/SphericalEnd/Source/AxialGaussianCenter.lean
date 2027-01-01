/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.SmoothPairing
import RicciFlow.Geometry.Operator.GradientEnergyDifferential
import RicciFlow.Geometry.Manifold.ZeroDerivative
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # A constant Gaussian center from the spatial soliton Hessian -/
noncomputable section
open Manifold Bundle DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- If the unit coordinate z is affine and Hess f is c dz ⊗ dz, the signed
center z − c⁻¹ ⟨∇f,∇z⟩ is constant on every connected piece. The chart
need not be a full product in the z coordinate. -/
theorem isLocallyConstant_axial_center (g : SmoothRiemannianMetric I M)
    (f z : C^∞⟮I, M; ℝ⟯) {c : ℝ} (hc : c ≠ 0)
    (hz : ∀ x, mvfderiv I z x (gradFun g z x) = 1)
    (ha : ∀ x v w, hessFun g z x v w = 0)
    (hf : ∀ x v w, hessFun g f x v w = c * mvfderiv I z x v * mvfderiv I z x w) :
    IsLocallyConstant (fun x => z x - c⁻¹ * g.inner x (gradFun g f x) (gradFun g z x)) := by
  let V := gradientFun g f
  let W := gradientFun g z
  let α := fun x => g.inner x (V x) (W x)
  have hα : ContMDiff I 𝓘(ℝ) ∞ α :=
    RicciFlow.Geometry.Operator.contMDiff_gradient_pairing g f.contMDiff z.contMDiff
  have hD (x : M) (v : TangentSpace I x) : mvfderiv I α x v = c * mvfderiv I z x v := by
    have hV : MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (V y)) x :=
      (gradientFun_smooth g f.contMDiff).mdifferentiableAt (by simp)
    have hW : MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (W y)) x :=
      (gradientFun_smooth g z.contMDiff).mdifferentiableAt (by simp)
    have h := (LeviCivita_isMetricCompatible g).mvfderiv_inner v hV hW
    change mvfderiv I α x v = g.inner x ((LeviCivita g) V x v) (W x) +
      g.inner x (V x) ((LeviCivita g) W x v) at h
    have hF := hessFun_eq_cov_grad g f.contMDiff x v (W x)
    have hZ := hessFun_eq_cov_grad g z.contMDiff x v (V x)
    change hessFun g f x v (W x) = g.inner x ((LeviCivita g) V x v) (W x) at hF
    change hessFun g z x v (V x) = g.inner x ((LeviCivita g) W x v) (V x) at hZ
    rw [h, g.symm x (V x), ← hF, ← hZ, hf, ha, add_zero]
    change c * mvfderiv I z x v * mvfderiv I z x (gradFun g z x) = _
    rw [hz, mul_one]
  change IsLocallyConstant (fun x => z x - c⁻¹ * α x)
  apply Manifold.isLocallyConstant_of_mvfderiv_eq_zero
    ((z.contMDiff.sub (contMDiff_const.mul hα)).mdifferentiable (by simp))
  intro x
  ext v
  change mvfderiv I (fun y => z y - c⁻¹ * α y) x v = 0
  rw [mvfderiv_fun_sub (g := (z : M → ℝ)) (g' := fun y => c⁻¹ * α y)
    (z.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_const.mul hα).mdifferentiableAt (by simp))]
  change mvfderiv I z x v - mvfderiv I (fun y => c⁻¹ * α y) x v = 0
  rw [mvfderiv_const_mul_apply _ _ (hα.mdifferentiableAt (by simp)),hD,← mul_assoc,
    inv_mul_cancel₀ hc,one_mul,sub_self]

end BryantBlueprint.SphericalEnd
