/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.HessianComposition

/-! # The Hessian chain rule on an open neighborhood -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A locally smooth inner function suffices for the intrinsic Hessian chain
rule. A smooth germ is constructed rather than imposed as a new hypothesis. -/
theorem hessian_comp_of_contMDiffOn (g : SmoothRiemannianMetric I M)
    {f : ℝ → ℝ} {u : M → ℝ} {U : Set M} {x : M}
    (hf : ContDiff ℝ ∞ f) (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) ∞ u U)
    (hx : x ∈ U) (v w : TangentSpace I x) :
    hessFun g (fun y => f (u y)) x v w =
      deriv (deriv f) (u x) * mvfderiv I u x v * mvfderiv I u x w +
        deriv f (u x) * hessFun g u x v w := by
  obtain ⟨F, hF, he⟩ := exists_smooth_germ hU hx hu
  have hecomp : (fun y => f (F y)) =ᶠ[𝓝 x] (fun y => f (u y)) :=
    he.fun_comp f
  have hd (Y : TangentSpace I x) : mvfderiv I F x Y = mvfderiv I u x Y := by
    rw [mvfderiv_real_eq_mfderiv, mvfderiv_real_eq_mfderiv, he.mfderiv_eq]
    rfl
  rw [← hessFun_congr g hecomp, hessFun_comp g hf hF, he.eq_of_nhds,
    hd, hd, hessFun_congr g he]

end RicciFlow.Geometry.Operator
