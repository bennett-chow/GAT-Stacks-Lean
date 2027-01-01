/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.HessianAlgebra
import RicciFlow.Geometry.Operator.SmoothAlgebra
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! Local affine calculus for the actual gradient, Hessian and Laplacian.
Smoothness on the working open set suffices; ambient smoothness is not assumed. -/

noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- The unbundled Hessian depends only on the scalar germ. -/
theorem hessTensorAt_congr_of_eventuallyEq (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {x : M} (he : f =ᶠ[𝓝 x] h) :
    hessTensorAt g f x = hessTensorAt g h x := by
  apply tensor0SSpace_ext
  intro v
  have hv : v = vec2 (I := I) (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hv, hessTensorAt_apply, hessTensorAt_apply, hessFun_congr g he]

omit [I.Boundaryless] [T2Space M] in
/-- The gradient of an affine combination of two scalar functions. -/
theorem gradFun_affine_two (g : SmoothRiemannianMetric I M) (a b c : ℝ)
    {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x) :
    gradFun g (fun y => a * f y + b * h y + c) x =
      a • gradFun g f x + b • gradFun g h x := by
  have h := gradient_linear_combination_three g a b 0 c f h (fun _ => 0)
    hf hh (mdifferentiableAt_const (c := (0 : ℝ)))
  simpa only [zero_mul, add_zero, zero_smul, gradient_eq_gradFun] using h

/-- The smooth affine Hessian identity, including the vanishing constant term. -/
theorem hessTensorAt_affine_two (g : SmoothRiemannianMetric I M) (a b c : ℝ)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (x : M) :
    hessTensorAt g (fun y => a * f y + b * h y + c) x =
      a • hessTensorAt g f x + b • hessTensorAt g h x := by
  let u := fun y => a * f y + b * h y + c
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u :=
    ((contMDiff_const.mul hf).add (contMDiff_const.mul hh)).add contMDiff_const
  have hg : (fun y => gradFun g u y) = a • (fun y => gradFun g f y) +
      b • (fun y => gradFun g h y) := by
    funext y
    exact gradFun_affine_two g a b c (hf.mdifferentiable (by simp) y)
      (hh.mdifferentiable (by simp) y)
  have hdf := gradientFun_mdiffAt g hf x
  have hdh := gradientFun_mdiffAt g hh x
  have hdaf := hdf.smul_const_section (a := a)
  have hdbh := hdh.smul_const_section (a := b)
  apply tensor0SSpace_ext
  intro v
  have hv : v = vec2 (I := I) (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hv, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply, Tensor0SSpace.smul_apply,
    hessTensorAt_apply, hessTensorAt_apply, hessTensorAt_apply,
    hessFun_eq_cov_grad g hu, hessFun_eq_cov_grad g hf, hessFun_eq_cov_grad g hh, hg]
  simp only [← gradient_eq_gradFun]
  rw [(LeviCivita g).isCovariantDerivativeOnUniv.add hdaf hdbh,
    (LeviCivita g).isCovariantDerivativeOnUniv.smul_const a hdf,
    (LeviCivita g).isCovariantDerivativeOnUniv.smul_const b hdh]
  simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]

/-- The affine Hessian identity on an arbitrary open working domain. -/
theorem hessTensorAt_affine_two_on (g : SmoothRiemannianMetric I M) (a b c : ℝ)
    {f h : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    {x : M} (hx : x ∈ U) :
    hessTensorAt g (fun y => a * f y + b * h y + c) x =
      a • hessTensorAt g f x + b • hessTensorAt g h x := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  obtain ⟨H, hH, hHh⟩ := exists_smooth_germ hU hx hh
  have he : (fun y => a * F y + b * H y + c) =ᶠ[𝓝 x]
      (fun y => a * f y + b * h y + c) := by
    filter_upwards [hFf, hHh] with y hyF hyH
    rw [hyF, hyH]
  rw [← hessTensorAt_congr_of_eventuallyEq g he, ← hessTensorAt_congr_of_eventuallyEq g hFf,
    ← hessTensorAt_congr_of_eventuallyEq g hHh]
  exact hessTensorAt_affine_two g a b c hF hH x

omit [I.Boundaryless] in
/-- The actual Laplacian respects affine combinations on a local smooth domain. -/
theorem laplacian_affine_two_on (g : SmoothRiemannianMetric I M) (a b c : ℝ)
    {f h : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    {x : M} (hx : x ∈ U) :
    laplacian (LeviCivita g) g (fun y => a * f y + b * h y + c) x =
      a * laplacian (LeviCivita g) g f x + b * laplacian (LeviCivita g) g h x := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  obtain ⟨H, hH, hHh⟩ := exists_smooth_germ hU hx hh
  have huf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => a * f y + b * h y + c) U :=
    (((contMDiffOn_const (c := a)).mul hf).add
    ((contMDiffOn_const (c := b)).mul hh)).add
    (contMDiffOn_const (c := c))
  have huF : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => a * F y + b * H y + c) :=
    (((contMDiff_const (c := a)).mul hF).add
    ((contMDiff_const (c := b)).mul hH)).add
    (contMDiff_const (c := c))
  have he : (fun y => a * F y + b * H y + c) =ᶠ[𝓝 x]
      (fun y => a * f y + b * h y + c) := by
    filter_upwards [hFf, hHh] with y hyF hyH
    rw [hyF, hyH]
  rw [← laplacian_congr_of_eventuallyEq (LeviCivita g) g huF.contMDiffAt
      (huf.contMDiffAt (hU.mem_nhds hx)) he,
    ← laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hf.contMDiffAt (hU.mem_nhds hx)) hFf,
    ← laplacian_congr_of_eventuallyEq (LeviCivita g) g hH.contMDiffAt
      (hh.contMDiffAt (hU.mem_nhds hx)) hHh]
  simpa only [zero_mul, add_zero] using
    laplacian_linear_combination_three g a b 0 c F H (fun _ => 0) hF hH contMDiff_const x

end RicciFlow.Geometry.Operator
