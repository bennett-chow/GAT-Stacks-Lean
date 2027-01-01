/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Intrinsic gradient contraction for a positive regularized absolute value -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold ProbabilityTheory
open scoped Topology ENNReal NNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Positive square-root regularization preserves C1 regularity. -/
lemma contMDiff_sqrt_sq_add_sq {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    {δ : ℝ} (hδ : 0 < δ) :
    ContMDiff I 𝓘(ℝ) 1 (fun x => Real.sqrt ((h x) ^ 2 + δ ^ 2)) := by
  intro x
  have hp : 0 < (h x) ^ 2 + δ ^ 2 := by positivity
  exact (Real.contDiffAt_sqrt hp.ne').comp_contMDiffAt
    (f := fun y : M => (h y) ^ 2 + δ ^ 2) (x := x)
    (((hh.pow 2).add contMDiff_const).contMDiffAt)
/-- The exact intrinsic gradient of the regularized absolute value. -/
lemma gradientFun_sqrt_sq_add_sq (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} {x : M} (hh : MDifferentiableAt I 𝓘(ℝ) h x)
    {δ : ℝ} (hδ : 0 < δ) :
    gradientFun g (fun y => Real.sqrt ((h y) ^ 2 + δ ^ 2)) x =
      (h x / Real.sqrt ((h x) ^ 2 + δ ^ 2)) • gradientFun g h x := by
  have hp : 0 < (h x) ^ 2 + δ ^ 2 := by positivity
  have hd : HasDerivAt (fun z : ℝ => Real.sqrt (z ^ 2 + δ ^ 2))
      (h x / Real.sqrt ((h x) ^ 2 + δ ^ 2)) (h x) := by
    have h1 : HasDerivAt (fun z : ℝ => z ^ 2 + δ ^ 2) (2 * h x) (h x) := by
      simpa using (hasDerivAt_pow 2 (h x)).add_const (δ ^ 2)
    convert h1.sqrt hp.ne' using 1
    ring
  rw [gradientFun_comp g hd.differentiableAt hh, hd.deriv]
/-- Positive absolute-value regularization does not increase the intrinsic gradient norm. -/
lemma gradient_norm_sqrt_sq_add_sq_le (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} {x : M} (hh : MDifferentiableAt I 𝓘(ℝ) h x)
    {δ : ℝ} (hδ : 0 < δ) :
    Real.sqrt (g.inner x (gradientFun g (fun y => Real.sqrt ((h y) ^ 2 + δ ^ 2)) x)
      (gradientFun g (fun y => Real.sqrt ((h y) ^ 2 + δ ^ 2)) x)) ≤
        Real.sqrt (g.inner x (gradientFun g h x) (gradientFun g h x)) := by
  rw [gradientFun_sqrt_sq_add_sq g hh hδ, Geometry.Riemannian.sqrt_inner_smul]
  have hp : 0 < Real.sqrt ((h x) ^ 2 + δ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hc : |h x / Real.sqrt ((h x) ^ 2 + δ ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_one hp, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
  simpa using mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
end
end DifferentialGeometry
