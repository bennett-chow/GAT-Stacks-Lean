/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback
import Mathlib.Tactic.Linarith
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Entropy gradient controlled by squared entropy and Fisher density -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Entropy

/-- Weighted Young inequality with the actual density, requiring no lower
positive bound uniform in space. -/
theorem two_abs_mul_sqrt_le_weighted_square {f u Q : ℝ} (hu : 0 < u) (hQ : 0 ≤ Q) :
    2 * |f| * Real.sqrt Q ≤ f ^ 2 * u + Q / u := by
  have hs := sq_nonneg (|f| * u - Real.sqrt Q)
  rw [sub_sq, mul_pow, sq_abs, Real.sq_sqrt hQ] at hs
  have he : u * (Q / u) = Q := mul_div_cancel₀ Q hu.ne'
  apply (mul_le_mul_iff_right₀ hu).mp
  nlinarith only [hs, he]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual gradient of the entropy density is the density gradient times
f minus one; no integration or compactness is involved. -/
theorem gradient_perelman_entropy_density
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hp : ∀ x, 0 < u x) {τ : ℝ} (hτ : 0 < τ) (x : M) :
    gradientFun g (fun y => perelmanPotential (Module.finrank ℝ E) τ u y * u y) x =
      (perelmanPotential (Module.finrank ℝ E) τ u x - 1) • gradientFun g u x := by
  have hf := contMDiff_perelmanPotential hu hp hτ (Module.finrank ℝ E)
  rw [gradientFun_mul g (hf.mdifferentiable (by simp) x) (hu.mdifferentiable (by simp) x),
    potential_grad g (Module.finrank ℝ E) hu hp hτ x, smul_smul]
  have he : u x * (-(u x)⁻¹) = -1 := by field_simp [(hp x).ne']
  rw [he, ← add_smul]
  congr 1

/-- The entropy gradient norm is controlled by the gradient norm, squared
entropy density and Fisher density, all at the same actual metric slice. -/
theorem norm_gradient_perelman_entropy_le
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hp : ∀ x, 0 < u x) {τ : ℝ} (hτ : 0 < τ) (x : M) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    let Q := g.inner x (gradientFun g u x) (gradientFun g u x)
    let e := fun y => f y * u y
    Real.sqrt (g.inner x (gradientFun g e x) (gradientFun g e x)) ≤
      Real.sqrt Q + (f x ^ 2 * u x + Q / u x) / 2 := by
  dsimp only
  rw [gradient_perelman_entropy_density g hu hp hτ x,
    SmoothRiemannianMetric.metric_inner_smul_self,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have ha : |perelmanPotential (Module.finrank ℝ E) τ u x - 1| ≤
      |perelmanPotential (Module.finrank ℝ E) τ u x| + 1 := by
    simpa only [abs_one] using abs_sub (perelmanPotential (Module.finrank ℝ E) τ u x) 1
  have hh := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg
    (g.inner x (gradientFun g u x) (gradientFun g u x)))
  have hy := two_abs_mul_sqrt_le_weighted_square
    (f := perelmanPotential (Module.finrank ℝ E) τ u x) (hp x)
    (metric_inner_self_nonneg g x (gradientFun g u x))
  nlinarith only [hh, hy]

end RicciFlow.Analysis.Entropy
