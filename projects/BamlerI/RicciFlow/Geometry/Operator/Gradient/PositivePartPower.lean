/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.Norm
import RicciFlow.Analysis.Calculus.PositivePartPower
import Mathlib.Tactic.Positivity

/-! # Intrinsic gradients of C1 positive-part powers -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
open Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The real positive-part power preserves C1 regularity above exponent one. -/
lemma contMDiff_posPart_rpow {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    {p : ℝ} (hp : 1 < p) :
    ContMDiff I 𝓘(ℝ) 1 (fun x => (max (h x) 0) ^ p) :=
  (Real.contDiff_posPart_rpow hp).comp_contMDiff hh
/-- The exact intrinsic gradient of a positive-part power, including the zero level. -/
lemma gradientFun_posPart_rpow (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} {x : M} (hh : MDifferentiableAt I 𝓘(ℝ) h x)
    {p : ℝ} (hp : 1 < p) :
    gradientFun g (fun y => (max (h y) 0) ^ p) x =
      (p * (max (h x) 0) ^ (p - 1)) • gradientFun g h x := by
  have hd := Real.hasDerivAt_posPart_rpow hp (h x)
  rw [gradientFun_comp g hd.differentiableAt hh, hd.deriv]
/-- The intrinsic gradient norm is supported on the strict positive set.
The exponent greater than one makes the gradient zero at the level set. -/
lemma gradient_norm_posPart_rpow (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} {x : M} (hh : MDifferentiableAt I 𝓘(ℝ) h x)
    {p : ℝ} (hp : 1 < p) :
    Real.sqrt (g.inner x (gradientFun g (fun y => (max (h y) 0) ^ p) x)
      (gradientFun g (fun y => (max (h y) 0) ^ p) x)) =
        p * (max (h x) 0) ^ (p - 1) *
          {y | 0 < h y}.indicator
            (fun y => Real.sqrt (g.inner y (gradientFun g h y) (gradientFun g h y))) x := by
  classical
  rw [gradientFun_posPart_rpow g hh hp, Geometry.Riemannian.sqrt_inner_smul,
    abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_right _ _) _))]
  by_cases hx : 0 < h x
  · rw [Set.indicator_of_mem (show x ∈ {y | 0 < h y} from hx)]
  · rw [Set.indicator_of_notMem (show x ∉ {y | 0 < h y} from hx), max_eq_right (le_of_not_gt hx),
      Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    simp
end
end DifferentialGeometry
