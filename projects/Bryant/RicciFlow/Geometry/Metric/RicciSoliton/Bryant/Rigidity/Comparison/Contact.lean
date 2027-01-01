/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Exact
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.StrongMinimum

/-! # Contact for the translated scalar profile

The comparison drift includes the positive potential drift. Its squared norm is
computed from Hamilton's normalization. At a regular point this norm and the
zeroth-order coefficient are locally bounded, which permits the local minimum principle. -/

set_option autoImplicit false
noncomputable section

open Manifold BryantBlueprint Filter Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace BryantComparison

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} {φ : ℝ → ℝ}

/-- The coefficient multiplying the positive gradient in the ordinary Laplacian inequality. -/
def driftFactor (R s : ℝ) (φ : ℝ → ℝ) : ℝ :=
  1 + 2 * (R + 2 * deriv φ s) / (3 * (1 - R))

/-- The smooth zeroth-order coefficient in the comparison equation. -/
def profilePotential (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv (deriv φ) s - 4 / 3 * φ s - 2 / 3 * deriv φ s

/-- Total first-order drift of the comparison operator. -/
def comparisonDrift (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (φ : ℝ → ℝ) (x : M) : TangentSpace I₄ x :=
  driftFactor (metricScalarAt g x) (f x) φ • gradFun g f x

omit [SigmaCompactSpace M] in
/-- Ordinary Laplacian form of the comparison inequality. -/
theorem Local.comparison_ordinary (hs : PositiveSolitonChart g f) (hφ : ContDiff ℝ ∞ φ)
    (x : M) (hx : gradFun g f x ≠ 0) (hODE : ProfileEquationAt φ (f x)) :
    let w := difference g f hφ
    laplacian (LeviCivita g) g w x +
      g.inner x (comparisonDrift g f φ x) (gradientFun g w x) ≤
      profilePotential φ (f x) * w x := by
  let w := difference g f hφ
  have h := Local.comparison_le_zero hs hφ x hx hODE
  dsimp only at h ⊢
  rw [weightedLaplacian_apply] at h
  have hneg : gradFun g (⇑(-f)) x = - gradFun g f x :=
    Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) x)
  rw [hneg, map_neg] at h
  have hD : dEval w x (gradFun g f x) = g.inner x (gradFun g f x) (gradFun g w x) :=
    (inner_gradFun_right g w x _).symm
  change _ - _ + _ * dEval w x (gradFun g f x) - _ ≤ 0 at h
  rw [hD] at h
  rw [laplacian_levi_eq g w.contMDiff x]
  simp only [comparisonDrift, driftFactor, profilePotential, map_smul, smul_apply, smul_eq_mul,
    gradient_eq_gradFun]
  change ΔG g w x - -g.inner x (gradFun g f x) (gradFun g w x) + _ * _ - _ ≤ 0 at h
  change ΔG g w x + (1 + _) * g.inner x (gradFun g f x) (gradFun g w x) ≤ _ * w x
  linarith only [h]

theorem comparison_ordinary (hs : NormalizedSmoothSoliton g f) (hφ : ContDiff ℝ ∞ φ)
    (x : M) (hx : gradFun g f x ≠ 0) (hODE : ProfileEquationAt φ (f x)) :
    let w := difference g f hφ
    laplacian (LeviCivita g) g w x +
      g.inner x (comparisonDrift g f φ x) (gradientFun g w x) ≤
      profilePotential φ (f x) * w x :=
  Local.comparison_ordinary hs.toChart hφ x hx hODE

omit [SigmaCompactSpace M] in
/-- The drift squared norm is an explicit function of the potential and scalar curvature. -/
theorem Local.comparisonDrift_normSq (hs : PositiveSolitonChart g f) (φ : ℝ → ℝ) (x : M) :
    g.inner x (comparisonDrift g f φ x) (comparisonDrift g f φ x) =
      (driftFactor (metricScalarAt g x) (f x) φ) ^ 2 * (1 - metricScalarAt g x) := by
  have h := hs.hamilton x
  have hq : g.inner x (gradFun g f x) (gradFun g f x) = 1 - metricScalarAt g x := by linarith
  simp only [comparisonDrift, map_smul, smul_apply, smul_eq_mul, hq]
  ring

theorem comparisonDrift_normSq (hs : NormalizedSmoothSoliton g f) (φ : ℝ → ℝ) (x : M) :
    g.inner x (comparisonDrift g f φ x) (comparisonDrift g f φ x) =
      (driftFactor (metricScalarAt g x) (f x) φ) ^ 2 * (1 - metricScalarAt g x) :=
  Local.comparisonDrift_normSq hs.toChart φ x

theorem continuous_profilePotential (hφ : ContDiff ℝ ∞ φ) : Continuous (profilePotential φ) := by
  have hp : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hpp : ContDiff ℝ ∞ (deriv (deriv φ)) := hp.deriv'
  exact (hpp.continuous.sub (continuous_const.mul hφ.continuous)).sub
    (continuous_const.mul hp.continuous)

omit [SigmaCompactSpace M] in
/-- At a regular zero, nonnegative comparison implies equality throughout a neighborhood. -/
theorem Local.regular_contact (hs : PositiveSolitonChart g f) (hφ : ContDiff ℝ ∞ φ)
    (p : M) (hreg : gradFun g f p ≠ 0) (hzero : metricScalarAt g p = φ (f p))
    (hcomp : ∀ y, φ (f y) ≤ metricScalarAt g y)
    (hODE : ∀ᶠ y in 𝓝 p, ProfileEquationAt φ (f y)) :
    ∀ᶠ y in 𝓝 p, metricScalarAt g y = φ (f y) := by
  let R := metricScalarAt g
  let b (y : M) := driftFactor (R y) (f y) φ
  let c (y : M) := profilePotential φ (f y)
  let w := difference g f hφ
  have hR : Continuous R := (metricScalar_smooth g).continuous
  have hf := f.contMDiff.continuous
  have hp : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hc : Continuous c := (continuous_profilePotential hφ).comp hf
  have hnorm (y : M) : 1 - R y = g.inner y (gradFun g f y) (gradFun g f y) := by
    have h := hs.hamilton y
    change 1 - metricScalarAt g y = _
    linarith only [h]
  have hq : 0 < 1 - R p := (hnorm p).symm ▸ g.pos p _ hreg
  have hqcont : Continuous (fun y => 1 - R y) := continuous_const.sub hR
  have hb : ContinuousAt b p := continuousAt_const.add
    ((continuousAt_const.mul (hR.continuousAt.add
      (continuousAt_const.mul (hp.continuous.comp hf).continuousAt))).div
      (continuousAt_const.mul hqcont.continuousAt) (mul_ne_zero (by norm_num) hq.ne'))
  have hV := (hb.pow 2).mul hqcont.continuousAt
  have hB : ∀ᶠ y in 𝓝 p, g.inner y (comparisonDrift g f φ y) (comparisonDrift g f φ y) ≤
      b p ^ 2 * (1 - R p) + 1 := by
    filter_upwards [hV.tendsto.eventually_le_const (lt_add_one _)] with y hy
    rw [Local.comparisonDrift_normSq hs]
    exact hy
  have hw (y : M) : 0 ≤ w y := sub_nonneg.mpr (hcomp y)
  have hL : ∀ᶠ y in 𝓝 p, laplacian (LeviCivita g) g w y +
      g.inner y (comparisonDrift g f φ y) (gradientFun g w y) ≤ (c p + 1) * w y := by
    filter_upwards [hqcont.continuousAt.tendsto.eventually_const_lt hq,
      hc.continuousAt.tendsto.eventually_le_const (lt_add_one _), hODE] with y hy hcy heq
    have hne : gradFun g f y ≠ 0 := by
      intro hz
      change 0 < 1 - R y at hy
      rw [hnorm, hz, map_zero] at hy
      exact lt_irrefl _ hy
    exact (Local.comparison_ordinary hs hφ y hne heq).trans (mul_le_mul_of_nonneg_right hcy (hw y))
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Euc 4) M
  have h := strong_minimum_near g (comparisonDrift g f φ) (c p + 1) _ w p
    (sub_eq_zero.mpr hzero) hw hB hL
  exact h.mono fun _ hy => sub_eq_zero.mp hy

theorem regular_contact (hs : NormalizedSmoothSoliton g f) (hφ : ContDiff ℝ ∞ φ)
    (p : M) (hreg : gradFun g f p ≠ 0) (hzero : metricScalarAt g p = φ (f p))
    (hcomp : ∀ y, φ (f y) ≤ metricScalarAt g y)
    (hODE : ∀ᶠ y in 𝓝 p, ProfileEquationAt φ (f y)) :
    ∀ᶠ y in 𝓝 p, metricScalarAt g y = φ (f y) :=
  Local.regular_contact hs.toChart hφ p hreg hzero hcomp hODE

end BryantComparison
