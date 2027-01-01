/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.HessianComposition
/-! # The intrinsic logarithmic Hessian

The proof applies the globally smooth exponential to the actual logarithm.
No false global smoothness claim for the scalar logarithm is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
namespace RicciFlow.Geometry.Operator
/-- Intrinsic logarithmic Hessian with its exact quadratic correction. -/
theorem hessFun_log [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hpos : ∀ z, 0 < f z)
    (x : M) (v w : TangentSpace I x) :
    hessFun g (fun z => Real.log (f z)) x v w =
      hessFun g f x v w / f x -
        mvfderiv (I := I) f x v * mvfderiv (I := I) f x w / (f x)^2 := by
  have hl : ContMDiff I 𝓘(ℝ) ∞ (fun z => Real.log (f z)) := by
    intro z
    exact (Real.contDiffAt_log.mpr (hpos z).ne').comp_contMDiffAt hf.contMDiffAt
  have he : (fun z => Real.exp (Real.log (f z))) = f := by
    funext z
    exact Real.exp_log (hpos z)
  have h := hessFun_comp g Real.contDiff_exp hl x v w
  simp only [Real.deriv_exp, he, Real.exp_log (hpos x)] at h
  have hd (a : TangentSpace I x) :
      mvfderiv (I := I) (fun z => Real.log (f z)) x a = (f x)⁻¹ * mvfderiv (I := I) f x a := by
    rw [← inner_gradientFun g, gradientFun_comp g (Real.differentiableAt_log (hpos x).ne')
      (hf.mdifferentiable (by simp) x), Real.deriv_log']
    simp only [map_smul, smul_apply, smul_eq_mul, inner_gradientFun]
  rw [hd, hd] at h
  field_simp [(hpos x).ne'] at h ⊢
  nlinarith [h]
end RicciFlow.Geometry.Operator
