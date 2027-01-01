/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Variation.First
import DifferentialGeometry.Geometry.Operator.LaplacianExponential

/-! # Exact heat residuals for rescaled exponential densities

These are local scalar-calculus identities for an arbitrary metric and
covariant derivative. They require neither compactness nor a flow equation.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Laplacian of a Perelman exponential density at a point needs only
local C² regularity of its potential. The normalization scale is arbitrary. -/
theorem laplacian_perelmanDensity_eq
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) (n : ℕ) (τ : ℝ) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    laplacian cov g (perelmanDensity n τ f) x =
      perelmanDensity n τ f x *
        (g.inner x (gradientFun g f x) (gradientFun g f x) - laplacian cov g f x) := by
  have hlin {v : M → ℝ} (hv : ContMDiffAt I 𝓘(ℝ) 2 v x) (c : ℝ) :
      laplacian cov g (fun y => c * v y) x = c * laplacian cov g v x :=
    laplacian_smul_at cov g c
      (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hv).mono
        fun y hy => hy.mdifferentiableAt (by norm_num))
      ((gradientFun_contMDiffAt_one g hv).mdifferentiableAt one_ne_zero)
  have he : ContMDiffAt I 𝓘(ℝ) 2 (fun y => Real.exp (-f y)) x :=
    Real.contDiff_exp.contMDiff.contMDiffAt.comp x hf.neg
  change laplacian cov g (fun y => perelmanDensityPrefactor n τ * Real.exp (-f y)) x = _
  rw [hlin he, laplacian_exp cov g hf.neg]
  have hlf : laplacian cov g (fun y => -f y) x = -laplacian cov g f x := by
    simpa only [neg_one_mul] using hlin hf (-1)
  have hgf : gradientFun g (fun y => -f y) x = -gradientFun g f x := by
    have hh := gradientFun_const_smul g (-1) (hf.mdifferentiableAt (by norm_num))
    change gradientFun g (fun y => (-1 : ℝ) * f y) x = (-1 : ℝ) • gradientFun g f x at hh
    simpa only [neg_one_mul, neg_one_smul] using hh
  rw [hlf, hgf]
  simp only [map_neg, neg_apply, neg_neg, perelmanDensity]
  ring

/-- The exact heat residual of `(4πσ)^(-n/2) exp(-F/σ)` for any positive
varying scale. Only a time derivative at the selected point and local C²
spatial regularity are needed. The metric is the selected time-slice metric. -/
theorem rescaled_perelmanDensity_heat_eq
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) (n : ℕ)
    {σ : ℝ → ℝ} {F : ℝ → M → ℝ} {t σdot Fdot : ℝ} {x : M}
    (hσ : 0 < σ t) (hσtime : HasDerivAt σ σdot t)
    (hFtime : HasDerivAt (fun r => F r x) Fdot t)
    (hFspace : ContMDiffAt I 𝓘(ℝ) 2 (F t) x) :
    deriv (fun r => perelmanDensity n (σ r) (fun y => F r y / σ r) x) t -
      laplacian cov g (perelmanDensity n (σ t) (fun y => F t y / σ t)) x =
    (-(Fdot - laplacian cov g (F t) x + (n : ℝ) * σdot / 2) / σ t +
      (σdot * F t x - g.inner x (gradientFun g (F t) x) (gradientFun g (F t) x)) / (σ t) ^ 2) *
        perelmanDensity n (σ t) (fun y => F t y / σ t) x := by
  have hp := perelmanDensityPrefactor_hasDerivAt (n := n) rfl hσ hσtime
  have hφ := hFtime.div hσtime hσ.ne'
  have hd := hp.mul hφ.neg.exp
  have hdf : HasDerivAt
      (fun r => perelmanDensity n (σ r) (fun y => F r y / σ r) x)
      ((-((n : ℝ) / (2 * σ t)) * σdot -
        (Fdot * σ t - F t x * σdot) / (σ t) ^ 2) *
          perelmanDensity n (σ t) (fun y => F t y / σ t) x) t := by
    apply hd.congr_deriv
    simp only [perelmanDensity, Pi.neg_apply, Pi.div_apply]
    ring
  have hφspace : ContMDiffAt I 𝓘(ℝ) 2 (fun y => F t y / σ t) x :=
    hFspace.div_const (σ t)
  have hl : laplacian cov g (fun y => F t y / σ t) x =
      laplacian cov g (F t) x / σ t := by
    have hh := laplacian_smul_at cov g ((σ t)⁻¹)
      (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hFspace).mono
        fun y hy => hy.mdifferentiableAt (by norm_num))
      ((gradientFun_contMDiffAt_one g hFspace).mdifferentiableAt one_ne_zero)
    change laplacian cov g (fun y => (σ t)⁻¹ * F t y) x =
      (σ t)⁻¹ * laplacian cov g (F t) x at hh
    simpa only [div_eq_mul_inv, mul_comm] using hh
  have hg : gradientFun g (fun y => F t y / σ t) x =
      (σ t)⁻¹ • gradientFun g (F t) x := by
    have hh := gradientFun_const_smul g ((σ t)⁻¹) (hFspace.mdifferentiableAt (by norm_num))
    change gradientFun g (fun y => (σ t)⁻¹ * F t y) x =
      (σ t)⁻¹ • gradientFun g (F t) x at hh
    simpa only [div_eq_mul_inv, mul_comm] using hh
  rw [hdf.deriv, laplacian_perelmanDensity_eq cov g n (σ t) hφspace, hl, hg]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [hσ.ne']
  ring

end DifferentialGeometry.PDE.RicciFlow.Entropy
