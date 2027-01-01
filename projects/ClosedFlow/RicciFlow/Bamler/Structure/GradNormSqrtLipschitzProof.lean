/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeRadialPotentialSplit
import RicciFlow.Analysis.Heat.SmoothKernelLipschitzLocal

/-! # Box 2.18, child (C5-2) of (R5): the eikonal function `2√(f - c)` is `1`-Lipschitz

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, behind l.770 (`|∇r| = 1`
for `r = 2√(f' - c)`).

`GradNormSqrtLipschitzStatement` (child (C5-2) of `Box218ConeRadialPotentialSplit.lean`, frozen)
is proved here (`gradNormSqrtLipschitz`) through the generic
`ofReal_two_sqrt_sub_le_add_riemannianEDistOf`: on a Riemannian manifold (no connectedness or
completeness), `|∇f|² = f - c` gives `2√(f(z) - c) ≤ 2√(f(w) - c) + d_g(z, w)`.

*Proof.* `F = f - c = |∇f|² ≥ 0`. For `ε > 0` the function `r_ε = 2√(F + ε)` is smooth with
`d r_ε(v) = g(∇f, v) / √(F + ε)`, so by Cauchy–Schwarz `|d r_ε(v)| ≤ √F |v| / √(F + ε) ≤ |v|`;
the gradient bound `1` makes `r_ε` `1`-Lipschitz for `d_g`
(`edist_le_riemannianEDistOf_of_gradientBound_one`: a near-shortest `C¹` path and the
fundamental theorem of calculus). Then
`2√F(z) ≤ r_ε(z) ≤ r_ε(w) + d_g(z, w) ≤ 2√F(w) + 2√ε + d_g(z, w)`, and `ε → 0`. The point
`F = 0`, where `2√F` is not differentiable, is never differentiated at.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

/-- **`2√(f - c)` is `1`-Lipschitz when `|∇f|² = f - c`**, for the Riemannian length distance
(no connectedness or completeness; distances between components are `∞`). -/
theorem ofReal_two_sqrt_sub_le_add_riemannianEDistOf {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) {f : N → ℝ} (hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f)
    (c : ℝ) (hE : ∀ z, g.inner z (gradientFun g f z) (gradientFun g f z) = f z - c)
    (z w : N) :
    ENNReal.ofReal (2 * Real.sqrt (f z - c)) ≤
      ENNReal.ofReal (2 * Real.sqrt (f w - c)) + riemannianEDistOf (I := 𝓡 d) g z w := by
  have hF0 : ∀ x, 0 ≤ f x - c := fun x => by
    rw [← hE x]
    rcases eq_or_ne (gradientFun g f x) 0 with hv | hv
    · rw [hv]
      simp
    · exact (g.pos x _ hv).le
  set D := riemannianEDistOf (I := 𝓡 d) g z w
  rcases eq_or_ne D ⊤ with htop | htop
  · rw [htop, add_top]
    exact le_top
  -- the smoothed functions `2√(f - c + ε)` are `1`-Lipschitz
  have key : ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, D < ENNReal.ofReal r →
      2 * Real.sqrt (f z - c) ≤ 2 * Real.sqrt (f w - c) + 2 * Real.sqrt ε + r := by
    intro ε hε r hr
    have hpos : ∀ x, 0 < f x - c + ε := fun x => by linarith [hF0 x]
    have hφ : ∀ x, HasDerivAt (fun t => 2 * Real.sqrt (t - c + ε))
        (2 * (1 / (2 * Real.sqrt (f x - c + ε)))) (f x) := fun x => by
      have hcomp := (Real.hasDerivAt_sqrt (hpos x).ne').comp (f x)
        (((hasDerivAt_id (f x)).sub_const c).add_const ε)
      simpa [Function.comp_def] using hcomp.const_mul 2
    have hφC : ∀ x, ContDiffAt ℝ ∞ (fun t => 2 * Real.sqrt (t - c + ε)) (f x) := fun x =>
      contDiffAt_const.mul ((Real.contDiffAt_sqrt (hpos x).ne').comp (f x)
        ((contDiffAt_id.sub contDiffAt_const).add contDiffAt_const))
    have hr1 : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) 1 (fun x => 2 * Real.sqrt (f x - c + ε)) := fun x =>
      ((hφC x).contMDiffAt.comp x (hf x)).of_le (by simp)
    have hgrad : RicciFlow.Analysis.Heat.SmoothKernel.GradientBound g
        (fun x => 2 * Real.sqrt (f x - c + ε)) ((1 : NNReal) : ℝ) := by
      intro x v
      have hs : 0 < Real.sqrt (f x - c + ε) := Real.sqrt_pos.mpr (hpos x)
      rw [← inner_gradientFun g,
        gradientFun_comp g (hφ x).differentiableAt (hf.mdifferentiable (by simp) x),
        (hφ x).deriv, (g.inner x).map_smul]
      change |2 * (1 / (2 * Real.sqrt (f x - c + ε))) * g.inner x (gradientFun g f x) v| ≤ _
      have hcoef : 2 * (1 / (2 * Real.sqrt (f x - c + ε))) = 1 / Real.sqrt (f x - c + ε) := by
        field_simp
      rw [hcoef, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt (f x - c + ε))]
      have hCS := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic (I := 𝓡 d) g
        x (gradientFun g f x) v
      rw [hE x] at hCS
      have hle : Real.sqrt (f x - c) ≤ Real.sqrt (f x - c + ε) :=
        Real.sqrt_le_sqrt (by linarith)
      have hS := Real.sqrt_nonneg (g.inner x v v)
      calc 1 / Real.sqrt (f x - c + ε) * |g.inner x (gradientFun g f x) v|
          ≤ 1 / Real.sqrt (f x - c + ε) * (Real.sqrt (f x - c) * Real.sqrt (g.inner x v v)) :=
            mul_le_mul_of_nonneg_left hCS (by positivity)
        _ = Real.sqrt (f x - c) * Real.sqrt (g.inner x v v) / Real.sqrt (f x - c + ε) := by
            field_simp
        _ ≤ ((1 : NNReal) : ℝ) * Real.sqrt (g.inner x v v) := by
            rw [div_le_iff₀ hs, NNReal.coe_one, one_mul]
            nlinarith
    have h :=
      (RicciFlow.Analysis.Heat.SmoothKernel.edist_le_riemannianEDistOf_of_gradientBound_one
        g hr1 hgrad z w).trans_lt hr
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff'] at h
    have hd := h.1
    rw [Real.dist_eq] at hd
    have h1 : Real.sqrt (f z - c) ≤ Real.sqrt (f z - c + ε) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (f w - c + ε) ≤ Real.sqrt (f w - c) + Real.sqrt ε := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (hF0 w), Real.sq_sqrt hε.le, Real.sqrt_nonneg (f w - c),
        Real.sqrt_nonneg ε]
    have h3 := le_abs_self (2 * Real.sqrt (f z - c + ε) - 2 * Real.sqrt (f w - c + ε))
    linarith
  have hreal : 2 * Real.sqrt (f z - c) ≤ 2 * Real.sqrt (f w - c) + D.toReal := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hr : D < ENNReal.ofReal (D.toReal + η / 2) := by
      calc D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal htop).symm
        _ < ENNReal.ofReal (D.toReal + η / 2) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    have h := key ((η / 4) ^ 2) (by positivity) _ hr
    rw [Real.sqrt_sq (by positivity)] at h
    linarith
  calc ENNReal.ofReal (2 * Real.sqrt (f z - c))
      ≤ ENNReal.ofReal (2 * Real.sqrt (f w - c) + D.toReal) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (2 * Real.sqrt (f w - c)) + D := by
        rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]

/-- **(C5-2)** The eikonal function `r = 2√(f - c)` of `|∇f|² = f - c` is `1`-Lipschitz for the
Riemannian distance `d_g`. -/
theorem gradNormSqrtLipschitz : GradNormSqrtLipschitzStatement := by
  intro n M _ _ _ _ g f c hE a b
  exact ofReal_two_sqrt_sub_le_add_riemannianEDistOf g f.contMDiff c hE a b

end RicciFlow.Bamler.Structure
