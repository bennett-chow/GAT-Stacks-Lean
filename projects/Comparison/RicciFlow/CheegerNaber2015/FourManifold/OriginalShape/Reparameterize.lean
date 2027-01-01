/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.ShapeTransfer
import DifferentialGeometry.Geometry.Operator.HessianComposition

/-! The outward second fundamental form is intrinsic to each regular sublevel boundary. -/
noncomputable section
open Set Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open Geometry.Operator
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M]

omit [T2Space M] in
/-- Squared gradient norms transform by the square of the scalar derivative. -/
theorem normGradSqFun_scalar_comp (g : SmoothRiemannianMetric (𝓡 4) M)
    {ψ : ℝ → ℝ} {u : M → ℝ} {x : M} (hψ : DifferentiableAt ℝ ψ (u x))
    (hu : MDifferentiableAt (𝓡 4) 𝓘(ℝ) u x) :
    normGradSqFun g (ψ ∘ u) x = (deriv ψ (u x)) ^ 2 * normGradSqFun g u x := by
  change g.inner x (gradFun g (fun y => ψ (u y)) x) (gradFun g (fun y => ψ (u y)) x) = _
  rw [gradFun_comp g hψ hu]
  simp only [map_smul,smul_apply,smul_eq_mul]
  change _ * (_ * normGradSqFun g u x) = _
  ring

/-- An increasing change of defining function leaves the original outward second
fundamental form unchanged on vectors tangent to the regular level set. -/
theorem levelSecondForm_scalar_comp (g : SmoothRiemannianMetric (𝓡 4) M) {u : M → ℝ}
    {ψ : ℝ → ℝ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ u) (hψ : ContDiff ℝ ∞ ψ) (x : M)
    (hp : 0 < deriv ψ (u x)) (hr : 0 < normGradSqFun g u x) (v w : TangentSpace (𝓡 4) x)
    (ht : mfderiv (𝓡 4) 𝓘(ℝ) u x w = 0) :
    levelSecondForm g (ψ ∘ u) x v w = levelSecondForm g u x v w := by
  have hd := hu.mdifferentiable (by simp) x
  have hψd := hψ.differentiable (by simp) (u x)
  let k := deriv ψ (u x)
  have hn : normGradSqFun g (ψ ∘ u) x = k^2 * normGradSqFun g u x :=
    normGradSqFun_scalar_comp g hψd hd
  have hr' : 0 < normGradSqFun g (ψ ∘ u) x := hn ▸ mul_pos (sq_pos_of_pos hp) hr
  have ht' : mfderiv (𝓡 4) 𝓘(ℝ) (ψ ∘ u) x w = 0 := by
    rw [mfderiv_comp_apply x hψd.mdifferentiableAt hd,ht,map_zero]
  rw [levelSecondForm_eq_hessian g (hψ.contMDiff.comp hu) x v w hr' ht',
    levelSecondForm_eq_hessian g hu x v w hr ht,hn,Real.sqrt_mul (sq_nonneg k),
    Real.sqrt_sq hp.le]
  change hessFun g (fun y => ψ (u y)) x v w / _ = _
  have htw : mvfderiv (𝓡 4) u x w = 0 := by rw [mvfderiv_real_eq_mfderiv,ht,map_zero]
  rw [hessFun_comp g hψ hu,htw,mul_zero,zero_add]
  change k * _ / (k * _) = _
  have hk : k ≠ 0 := hp.ne'
  field_simp [hk,(Real.sqrt_pos.mpr hr).ne']

end DifferentialGeometry.FourManifold
