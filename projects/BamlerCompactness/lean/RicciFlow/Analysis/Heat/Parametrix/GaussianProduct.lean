/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.LaplacianExponential
import DifferentialGeometry.Geometry.Operator.LaplacianLinearity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Evolving Gaussian phase product

Actual scalar time differentiation and the spatial exponential product rule give
an exact parabolic identity under actual eikonal input. This is a pointwise
calculus result; constructing the geometric phase, transport coefficients and
residual bounds is separate.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): private `laplacian_gaussian_mul` from private
`laplacian_gaussian_mul` in `Analysis/Heat/Parametrix/BranchFinite.lean`; private
`laplacian_const_mul_C2` from private `laplacian_const_mul_of_contMDiffAt` in
`Analysis/Heat/Parametrix/BranchFinite.lean`; `hasDerivAt_gaussianPhase_mul_pow_mul` from private
`hasDerivAt_gaussian_power` in `Analysis/Heat/Parametrix/BranchFinite.lean`. Changes: DG's branch
energy is replaced by a general phase `S` with `g(∇S, ∇S) = 4S` (exponent `-S / (4h)`) and the
Levi-Civita connection by any covariant derivative; the derivative of the time factor is generalised
(a time shift `s`, a time-dependent phase `S`, a power `j` and a factor `ψ`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator

namespace HeatParametrix

/-- The actual scalar Gaussian phase factor with normalization parameter d. -/
def gaussianPhase (d h z : ℝ) : ℝ :=
  (4 * Real.pi * h) ^ (-d / 2) * Real.exp (-z / (4 * h))

/-- Actual time derivative of a Gaussian phase times a natural power and amplitude.
The time derivative holds any external spatial parameters fixed. -/
theorem hasDerivAt_gaussianPhase_mul_pow_mul (d s : ℝ) (j : ℕ) {S ψ : ℝ → ℝ}
    {t Sdot ψdot : ℝ} (ht : s < t) (hS : HasDerivAt S Sdot t)
    (hψ : HasDerivAt ψ ψdot t) :
    HasDerivAt (fun r => gaussianPhase d (r - s) (S r) * (r - s) ^ j * ψ r)
      (gaussianPhase d (t - s) (S t) * (t - s) ^ j *
        (ψdot + ((j : ℝ) / (t - s) - d / (2 * (t - s)) - Sdot / (4 * (t - s)) +
          S t / (4 * (t - s) ^ 2)) * ψ t)) t := by
  have hh : HasDerivAt (fun r : ℝ => r - s) 1 t := (hasDerivAt_id t).sub_const s
  have hh0 : t - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
  have hbase : 4 * Real.pi * (t - s) ≠ 0 := by positivity
  have hn := (hh.const_mul (4 * Real.pi)).rpow_const
    (p := -d / 2) (Or.inl hbase)
  have he := (hS.neg.div (hh.const_mul 4) (mul_ne_zero (by norm_num) hh0)).exp
  have hp : (j : ℝ) * (t - s) ^ (j - 1) = (j : ℝ) * (t - s) ^ j / (t - s) := by
    cases j with
    | zero => simp
    | succ j => simp only [Nat.add_sub_cancel, pow_succ]; field_simp
  apply (((hn.mul he).mul (hh.pow j)).mul hψ).congr_deriv
  simp only [Pi.mul_apply, Pi.div_apply, Pi.neg_apply, Pi.pow_apply, mul_one]
  rw [Real.rpow_sub_one hbase, hp]
  unfold gaussianPhase
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem laplacian_const_mul_C2
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (c : ℝ) :
    laplacian cov g (fun y => c * f y) x = c * laplacian cov g f x := by
  exact laplacian_smul_at cov g c
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf).mono
      fun y hy => hy.mdifferentiableAt (by norm_num))
    ((gradientFun_contMDiffAt_one g hf).mdifferentiableAt one_ne_zero)

private theorem laplacian_gaussian_mul
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) {S ψ : M → ℝ} {x : M}
    (hS : ContMDiffAt I 𝓘(ℝ, ℝ) 2 S x) (hψ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 ψ x)
    (heik : g.inner x (gradientFun g S x) (gradientFun g S x) = 4 * S x)
    (c : ℝ) {h : ℝ} (hh : h ≠ 0) :
    laplacian cov g (fun y => c * (Real.exp (-S y / (4 * h)) * ψ y)) x =
      c * Real.exp (-S x / (4 * h)) *
        (laplacian cov g ψ x - g.inner x (gradientFun g S x) (gradientFun g ψ x) / (2 * h) +
          (S x / (4 * h ^ 2) - laplacian cov g S x / (4 * h)) * ψ x) := by
  let b : ℝ := -(4 * h)⁻¹
  have hb : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => b * S y) x := contMDiffAt_const.mul hS
  have hform (y : M) : -S y / (4 * h) = b * S y := by dsimp only [b]; ring
  simp_rw [hform]
  have hprod : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => Real.exp (b * S y) * ψ y) x :=
    (Real.contDiff_exp.contMDiff.contMDiffAt.comp x hb).mul hψ
  rw [laplacian_const_mul_C2 cov g hprod c, laplacian_exp_mul cov g hb hψ,
    laplacian_const_mul_C2 cov g hS b]
  have hg : gradientFun g (fun y => b * S y) x = b • gradientFun g S x :=
    gradientFun_const_smul g b (hS.mdifferentiableAt (by norm_num))
  rw [hg]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [heik]
  dsimp only [b]
  field_simp
  ring

/-- Actual evolving-phase parabolic product identity at one point and time.

The spatial Laplacian uses the supplied covariant derivative and selected metric.
For the Levi-Civita specialization it is the usual metric Laplacian. Both time
derivatives hold the point fixed. The actual eikonal hypothesis cancels the
second inverse-time-power terms. The factor `h ^ j / h` also handles `j = 0`. -/
theorem gaussianPhase_parabolic_product
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) (d s Q : ℝ) (j : ℕ) {S ψ : ℝ → M → ℝ}
    {t Sdot ψdot : ℝ} {x : M} (ht : s < t)
    (hSspace : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (S t) x)
    (hψspace : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (ψ t) x)
    (hStime : HasDerivAt (fun r => S r x) Sdot t)
    (hψtime : HasDerivAt (fun r => ψ r x) ψdot t)
    (heik : g.inner x (gradientFun g (S t) x) (gradientFun g (S t) x) = 4 * S t x) :
    deriv (fun r => gaussianPhase d (r - s) (S r x) * (r - s) ^ j * ψ r x) t -
      laplacian cov g (fun y => gaussianPhase d (t - s) (S t y) * (t - s) ^ j * ψ t y) x +
      Q * (gaussianPhase d (t - s) (S t x) * (t - s) ^ j * ψ t x) =
    gaussianPhase d (t - s) (S t x) * (t - s) ^ j / (t - s) *
      (g.inner x (gradientFun g (S t) x) (gradientFun g (ψ t) x) / 2 +
        ((laplacian cov g (S t) x - Sdot - 2 * d) / 4 + (j : ℝ)) * ψ t x) +
    gaussianPhase d (t - s) (S t x) * (t - s) ^ j *
      (ψdot - laplacian cov g (ψ t) x + Q * ψ t x) := by
  rw [(hasDerivAt_gaussianPhase_mul_pow_mul d s j ht hStime hψtime).deriv]
  have hfun : (fun y => gaussianPhase d (t - s) (S t y) * (t - s) ^ j * ψ t y) =
      fun y => ((4 * Real.pi * (t - s)) ^ (-d / 2) * (t - s) ^ j) *
        (Real.exp (-S t y / (4 * (t - s))) * ψ t y) := by
    funext y
    unfold gaussianPhase
    ring
  rw [hfun, laplacian_gaussian_mul cov g hSspace hψspace heik _
    (sub_ne_zero.mpr (ne_of_gt ht))]
  unfold gaussianPhase
  have hh0 := sub_ne_zero.mpr (ne_of_gt ht)
  field_simp
  ring

end HeatParametrix
