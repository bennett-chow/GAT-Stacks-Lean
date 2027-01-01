/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.QuantileCalculus
import RicciFlow.Geometry.Operator.GaussianProfile
/-! # Intrinsic calculus and the semilinear equation for the Gaussian quantile -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold
open Bundle Manifold ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- The actual intrinsic gradient chain rule for the standard quantile. -/
theorem gradient_standardGaussianQuantile (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hx : f x ∈ Ioo (0 : ℝ) 1) :
    gradientFun g (fun y => gaussianQuantile 0 1 (f y)) x =
      (standardGaussianProfile (f x))⁻¹ • gradientFun g f x := by
  rw [gradientFun_comp g (hasDerivAt_standardGaussianQuantile hx).differentiableAt hf,
    (hasDerivAt_standardGaussianQuantile hx).deriv]
/-- The actual Levi-Civita Laplacian of the standard quantile. -/
theorem laplacian_standardGaussianQuantile (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) {x : M} (hx : f x ∈ Ioo (0 : ℝ) 1) :
    laplacian (LeviCivita g) g (fun y => gaussianQuantile 0 1 (f y)) x =
      (standardGaussianProfile (f x))⁻¹ * laplacian (LeviCivita g) g f x +
      (gaussianQuantile 0 1 (f x) / standardGaussianProfile (f x)^2) *
        g.inner x (gradientFun g f x) (gradientFun g f x) := by
  have hphi : ∀ᶠ z in 𝓝 (f x), DifferentiableAt ℝ (gaussianQuantile 0 1) z := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact (hasDerivAt_standardGaussianQuantile hz).differentiableAt
  have h := laplacian_comp_of_eventually_differentiable (LeviCivita g) g hphi
    (hasDerivAt_deriv_standardGaussianQuantile hx).differentiableAt
    (Eventually.of_forall (hf.mdifferentiable (by norm_num)))
    ((gradientFun_contMDiffAt_one g hf.contMDiffAt).mdifferentiableAt one_ne_zero)
  rw [(hasDerivAt_standardGaussianQuantile hx).deriv,
    (hasDerivAt_deriv_standardGaussianQuantile hx).deriv] at h
  exact h
/-- The quantile of a heat solution satisfies the semilinear equation Box q = -q |grad q|². -/
theorem heat_standardGaussianQuantile (g : SmoothRiemannianMetric I M)
    {u : ℝ → M → ℝ} {t : ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 (u t))
    {x : M} (hx : u t x ∈ Ioo (0 : ℝ) 1)
    (ht : HasDerivAt (fun r => u r x) (laplacian (LeviCivita g) g (u t) x) t) :
    HasDerivAt (fun r => gaussianQuantile 0 1 (u r x))
      (laplacian (LeviCivita g) g (fun y => gaussianQuantile 0 1 (u t y)) x -
        gaussianQuantile 0 1 (u t x) *
          g.inner x (gradientFun g (fun y => gaussianQuantile 0 1 (u t y)) x)
            (gradientFun g (fun y => gaussianQuantile 0 1 (u t y)) x)) t := by
  have hd := (hasDerivAt_standardGaussianQuantile hx).comp t ht
  simp only [Function.comp_def] at hd
  convert hd using 1
  rw [laplacian_standardGaussianQuantile g hu hx,
    gradient_standardGaussianQuantile g (hu.mdifferentiableAt (by norm_num)) hx]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [(standardGaussianProfile_pos hx).ne']
  ring
end DifferentialGeometry.Geometry.Operator

