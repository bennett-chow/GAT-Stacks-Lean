/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.LaplacianExponential
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Heat residual of an exponentially weighted observable

This local C2 product identity uses the selected metric and the heat operator
`∂t - Δ`. Its gradient cross term has a negative sign. The normalized
exponential-product display preceding `eq_ealphf_square_nab2_nab_p` in
Bamler III, arXiv:2009.03243v2, prints a positive sign; the product rule
requires the negative sign proved here. The following source estimate uses
its absolute size. No kernel-potential equation or Hessian bound is asserted.
-/

set_option autoImplicit false
noncomputable section
open Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exact exponential product heat residual for any real weight parameter.
Only joint C2 regularity at the selected point is needed. -/
theorem heat_residual_mul_exp_at (g : SmoothRiemannianMetric I M)
    {W f : ℝ → M → ℝ} {t : ℝ} {x : M}
    (hW : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry W) (t, x))
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry f) (t, x)) (α : ℝ) :
    deriv (fun r => W r x * Real.exp (α * f r x)) t -
      laplacian (LeviCivita g) g (fun y => W t y * Real.exp (α * f t y)) x =
      Real.exp (α * f t x) *
        ((deriv (fun r => W r x) t - laplacian (LeviCivita g) g (W t) x) +
          α * W t x * (deriv (fun r => f r x) t - laplacian (LeviCivita g) g (f t) x) -
          α ^ 2 * W t x * normGradSqFun g (f t) x -
          2 * α * g.inner x (gradientFun g (W t) x) (gradientFun g (f t) x)) := by
  have hWs : ContMDiffAt I 𝓘(ℝ) 2 (W t) x :=
    hW.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hfs : ContMDiffAt I 𝓘(ℝ) 2 (f t) x :=
    hf.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hWt : DifferentiableAt ℝ (fun r => W r x) t :=
    (hW.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt
      (by norm_num)
  have hft : DifferentiableAt ℝ (fun r => f r x) t :=
    (hf.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt
      (by norm_num)
  have hfn := ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hfs).mono
    (fun y hy => hy.mdifferentiableAt (by norm_num))
  have hfg := (gradientFun_contMDiffAt_one g hfs).mdifferentiableAt one_ne_zero
  have hlap := laplacian_exp_mul (LeviCivita g) g (φ := fun y => α * f t y)
    (contMDiffAt_const.mul hfs) hWs
  have hscale := laplacian_smul_at (LeviCivita g) g α hfn hfg
  have hgrad := gradientFun_const_smul g α (hfs.mdifferentiableAt (by norm_num))
  simp only [Pi.smul_def, smul_eq_mul] at hscale hgrad
  rw [hscale, hgrad] at hlap
  simp only [map_smul, smul_apply, smul_eq_mul] at hlap
  rw [g.symm x (gradientFun g (f t) x) (gradientFun g (W t) x)] at hlap
  have htime := (hWt.hasDerivAt.mul ((hft.hasDerivAt.const_mul α).exp)).deriv
  simp only [Pi.mul_def] at htime
  rw [htime, show (fun y => W t y * Real.exp (α * f t y)) =
    (fun y => Real.exp (α * f t y) * W t y) by funext y; exact mul_comm _ _, hlap]
  change _ = Real.exp (α * f t x) *
    ((deriv (fun r => W r x) t - laplacian (LeviCivita g) g (W t) x) +
      α * W t x * (deriv (fun r => f r x) t - laplacian (LeviCivita g) g (f t) x) -
      α ^ 2 * W t x * g.inner x (gradientFun g (f t) x) (gradientFun g (f t) x) -
      2 * α * g.inner x (gradientFun g (W t) x) (gradientFun g (f t) x))
  ring

end RicciFlow.Analysis.Parabolic
