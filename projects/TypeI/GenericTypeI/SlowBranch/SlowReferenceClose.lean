/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.SlowBranch.SlowReference
public import DGExt.Geometry.Curvature.WarpedProduct.DoublyWarped
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNorm
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Connection.MetricTrace.IteratedCovariantCalculus
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.WarpedProduct.Hessian
public import DifferentialGeometry.Geometry.Operator.Pullback
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Geometry.Curvature.WarpedProduct.Vertical
public import DifferentialGeometry.Geometry.Curvature.WarpedProduct.Mixed
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ScalarPositivity
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Full geometric and analytic proof of Section 9 `lem:slow-reference`

This file formalizes the complete geometric and analytic proof of Lemma `lem:slow-reference`
(`paper/generic-type-i.tex`, lines 5175--5272) using `DoublyWarped.lean`:

1. Instantiation of `doublyWarpedCylinderMetric` on the manuscript's comparison coefficients
   `slowReferenceV a lam` and `slowReferenceU a lam`, and exact identity with
   `slowReferenceMetricOn` / `slowReferenceMetric` everywhere on `Cyl` for `t ∈ [0, 1)`.
2. Exact spatial and time derivatives of `slowReferenceU` and `slowReferenceV`, the exact
   Ricci-flow error cancellation identities (`doublyWarpedRicciFlowErrorRadial_eq_of_cancellation`
   and `doublyWarpedRicciFlowErrorSpherical_eq_of_cancellation`), and exact scalar, Ricci, and
   Riemann curvature formulas on `Cyl`.
3. Uniform pointwise and higher-order `C^k` bounds for `V`, `U`, `V⁻¹`, `V^{-1/2}`, the
   sectional curvatures `K_S, K_r`, the Hessian `|∇² x|`, the curvature jets
   `U^{1+m/2} |∇^m Rm_*| ≤ C_m`, and the Ricci-flow error jets
   `U^{1+m/2} |∇^m (∂_t g_* + 2 Ric(g_*))| ≤ C_m a² (1 + |log λ|)`.
4. Unconditional proof `lem_slow_reference : LemSlowReferenceStatement` of the canonical
   invariant statement in `GenericTypeI/Statements/Section09.lean`, together with the
   spherical-trace sign regression `curvatureOperatorPairingInv_slowReference_sphericalTrace`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set Topology
open scoped ENNReal Topology BigOperators Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Tensor0SBundle

namespace GenericTypeI

/-! ## 1. Doubly-warped instantiation and agreement with `slowReferenceMetric` -/

/-- The manuscript's slow comparison metric `g_* = V dx² + U g_S`
(`paper/generic-type-i.tex`, lines 5180--5183), constructed via `doublyWarpedCylinderMetric`
from `DoublyWarped.lean` for `0 < a ≤ 1/10` and `0 < lam ≤ 1`. -/
def slowReferenceDoublyWarpedMetric (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    SmoothRiemannianMetric CylModel Cyl :=
  doublyWarpedCylinderMetric (slowReferenceV a lam) (slowReferenceU a lam)
    (contDiff_slowReferenceV ha ha' hlam) (contDiff_slowReferenceU a lam)
    (cV := 1) zero_lt_one
    (fun _x => one_le_slowReferenceV ha ha' hlam hlam1)
    (fun _x => slowReferenceU_pos ha ha' hlam)

theorem slowReferenceDoublyWarpedMetric_inner (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (p : Cyl) (v w : TangentSpace CylModel p) :
    (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1).inner p v w =
      slowReferenceCoeff a lam p v w := by
  rw [slowReferenceDoublyWarpedMetric, doublyWarpedCylinderMetric_inner, slowReferenceCoeff_apply]
  have hs : ∀ u1 u2 : TangentSpace (𝓡 2) p.1,
      cylinderSphereMetric.inner p.1 u1 u2 = sphereGS p.1 u1 u2 := by
    intro u1 u2
    rw [sphereGS_apply]
    exact scaleMetric_inner 2 (by norm_num)
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p.1 u1 u2
  exact congrArg
    (fun s => slowReferenceV a lam p.2 * (v.2 * w.2) + slowReferenceU a lam p.2 * s)
    (hs v.1 w.1)

theorem slowReferenceDoublyWarpedMetric_eq_slowReferenceMetricOn (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1 =
      slowReferenceMetricOn a lam ha ha' hlam hlam1 := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  erw [slowReferenceDoublyWarpedMetric_inner]
  rfl

theorem slowReferenceDoublyWarpedMetric_eq_slowReferenceMetric {a t : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (ht : t ∈ Set.Ico 0 1) :
    slowReferenceDoublyWarpedMetric a (1 - t) ha ha'
        (sub_pos.mpr ht.2) (by linarith [ht.1]) =
      slowReferenceMetric a ha ha' t := by
  rw [slowReferenceDoublyWarpedMetric_eq_slowReferenceMetricOn]
  simp only [slowReferenceMetric, ht, ↓reduceDIte]

theorem gstar_eq_slowReferenceDoublyWarpedMetric {a t : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (gstar : ℝ → SmoothRiemannianMetric CylModel Cyl)
    (hg : ∀ s : ℝ, s ∈ Set.Ico 0 1 → ∀ (p : Cyl) (v w : TangentSpace CylModel p),
      (gstar s).inner p v w = slowReferenceCoeff a (1 - s) p v w)
    (ht : t ∈ Set.Ico 0 1) :
    gstar t = slowReferenceDoublyWarpedMetric a (1 - t) ha ha'
      (sub_pos.mpr ht.2) (by linarith [ht.1]) := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  rw [hg t ht p v w, slowReferenceDoublyWarpedMetric_inner]

/-! ## 2. Exact spatial and time derivatives and Ricci-flow cancellation -/

theorem slowReferenceU_ge {a lam : ℝ} (_ha : 0 < a) (_ha' : a ≤ 1 / 10) (x : ℝ) :
    (1 - 2 * a) * lam ≤ slowReferenceU a lam x := by
  unfold slowReferenceU
  nlinarith [sq_nonneg x]

theorem slowReferenceU_ge_a_sq {a lam : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hlam : 0 ≤ lam) (x : ℝ) :
    a * x ^ 2 ≤ slowReferenceU a lam x := by
  unfold slowReferenceU
  have hc : 0 ≤ 1 - 2 * a := by linarith
  nlinarith

theorem slowReferenceU_le_one {a lam : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hlam1 : lam ≤ 1) (x : ℝ) :
    slowReferenceU a lam x ≤ slowReferenceU a 1 x := by
  unfold slowReferenceU
  have hc : 0 ≤ 1 - 2 * a := by linarith
  nlinarith

theorem hasDerivAt_slowReferenceU (a lam x : ℝ) :
    HasDerivAt (slowReferenceU a lam) (2 * a * x) x := by
  have hfun : slowReferenceU a lam = fun y : ℝ => (1 - 2 * a) * lam + a * y ^ 2 := by
    funext y
    rfl
  rw [hfun]
  exact (((hasDerivAt_pow 2 x).const_mul a).const_add ((1 - 2 * a) * lam)).congr_deriv (by ring)

theorem deriv_slowReferenceU (a lam x : ℝ) :
    deriv (slowReferenceU a lam) x = 2 * a * x :=
  (hasDerivAt_slowReferenceU a lam x).deriv

theorem deriv_deriv_slowReferenceU (a lam x : ℝ) :
    deriv (deriv (slowReferenceU a lam)) x = 2 * a := by
  rw [show deriv (slowReferenceU a lam) = fun y : ℝ => 2 * a * y from
    funext (deriv_slowReferenceU a lam)]
  exact deriv_const_mul_id (2 * a)

theorem hasDerivAt_slowReferenceU_time (a x t : ℝ) :
    HasDerivAt (fun s : ℝ => slowReferenceU a (1 - s) x) (-(1 - 2 * a)) t := by
  have hfun : (fun s : ℝ => slowReferenceU a (1 - s) x) =
      fun s : ℝ => (1 - 2 * a) * (1 - s) + a * x ^ 2 := by
    funext s
    rfl
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  simpa [mul_neg, mul_one] using (h1.const_mul (1 - 2 * a)).add_const (a * x ^ 2)

theorem hasDerivAt_slowReferenceV_four_terms {a lam : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (x : ℝ) :
    HasDerivAt (slowReferenceV a lam)
      ((4 * a / (1 - 2 * a)) *
        (2 * a * x / slowReferenceU a 1 x +
          2 * a * (1 - 2 * a) * x / (slowReferenceU a 1 x) ^ 2 -
          2 * a * x / slowReferenceU a lam x -
          2 * a * (1 - 2 * a) * lam * x / (slowReferenceU a lam x) ^ 2)) x := by
  set c : ℝ := 1 - 2 * a
  have hc : 0 < c := by dsimp [c]; linarith
  have hb (y : ℝ) : 0 ≤ a * y ^ 2 / c := by positivity
  have hU1_pos : 0 < slowReferenceU a 1 x := slowReferenceU_pos ha ha' zero_lt_one
  have hUlam_pos : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
  have h1pos : 0 < 1 + a * x ^ 2 / c := by linarith [hb x]
  have hlpos : 0 < lam + a * x ^ 2 / c := by linarith [hb x]
  have hU1_eq : slowReferenceU a 1 x = c * (1 + a * x ^ 2 / c) := by
    unfold slowReferenceU
    field_simp [hc.ne']
    ring
  have hUlam_eq : slowReferenceU a lam x = c * (lam + a * x ^ 2 / c) := by
    unfold slowReferenceU
    field_simp [hc.ne']
    ring
  have hfun : slowReferenceV a lam = fun y : ℝ =>
      1 + (4 * a / c) *
        (Real.log (1 + a * y ^ 2 / c) - Real.log (lam + a * y ^ 2 / c) -
          (1 + a * y ^ 2 / c)⁻¹ + lam * (lam + a * y ^ 2 / c)⁻¹) := by
    funext y
    have hy1 : 0 < 1 + a * y ^ 2 / c := by linarith [hb y]
    have hyl : 0 < lam + a * y ^ 2 / c := by linarith [hb y]
    unfold slowReferenceV
    dsimp only [c]
    rw [Real.log_div hy1.ne' hyl.ne']
    have hfrac1 : (a * y ^ 2 / c) / (1 + a * y ^ 2 / c) =
        1 - (1 + a * y ^ 2 / c)⁻¹ := by
      field_simp [hy1.ne']
      ring
    have hfrac2 : (a * y ^ 2 / c) / (lam + a * y ^ 2 / c) =
        1 - lam * (lam + a * y ^ 2 / c)⁻¹ := by
      field_simp [hyl.ne']
      ring
    rw [hfrac1, hfrac2]
    ring
  have hd_b : HasDerivAt (fun y : ℝ => a * y ^ 2 / c) (2 * a * x / c) x := by
    have h0 : HasDerivAt (fun y : ℝ => (a / c) * y ^ 2) ((a / c) * (2 * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul (a / c)
    exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by ring)).congr_deriv
      (by norm_num; ring)
  have hd_1b : HasDerivAt (fun y : ℝ => 1 + a * y ^ 2 / c) (2 * a * x / c) x := by
    simpa using hd_b.const_add 1
  have hd_lb : HasDerivAt (fun y : ℝ => lam + a * y ^ 2 / c) (2 * a * x / c) x := by
    simpa using hd_b.const_add lam
  have hd_log1 : HasDerivAt (fun y : ℝ => Real.log (1 + a * y ^ 2 / c))
      ((2 * a * x / c) / (1 + a * x ^ 2 / c)) x :=
    hd_1b.log h1pos.ne'
  have hd_logl : HasDerivAt (fun y : ℝ => Real.log (lam + a * y ^ 2 / c))
      ((2 * a * x / c) / (lam + a * x ^ 2 / c)) x :=
    hd_lb.log hlpos.ne'
  have hd_inv1 : HasDerivAt (fun y : ℝ => (1 + a * y ^ 2 / c)⁻¹)
      (-(2 * a * x / c) / (1 + a * x ^ 2 / c) ^ 2) x :=
    hd_1b.inv h1pos.ne'
  have hd_invl : HasDerivAt (fun y : ℝ => lam * (lam + a * y ^ 2 / c)⁻¹)
      (lam * (-(2 * a * x / c) / (lam + a * x ^ 2 / c) ^ 2)) x :=
    (hd_lb.inv hlpos.ne').const_mul lam
  have hd_inner := ((hd_log1.sub hd_logl).sub hd_inv1).add hd_invl
  have hd_all := (hd_inner.const_mul (4 * a / c)).const_add 1
  rw [hfun]
  convert hd_all using 2
  rw [hU1_eq, hUlam_eq]
  field_simp [hc.ne', h1pos.ne', hlpos.ne']
  ring

theorem deriv_slowReferenceV_four_terms {a lam : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (x : ℝ) :
    deriv (slowReferenceV a lam) x =
      (4 * a / (1 - 2 * a)) *
        (2 * a * x / slowReferenceU a 1 x +
          2 * a * (1 - 2 * a) * x / (slowReferenceU a 1 x) ^ 2 -
          2 * a * x / slowReferenceU a lam x -
          2 * a * (1 - 2 * a) * lam * x / (slowReferenceU a lam x) ^ 2) :=
  (hasDerivAt_slowReferenceV_four_terms ha ha' hlam x).deriv

theorem deriv_slowReferenceV_eq_rational {a lam : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (x : ℝ) :
    deriv (slowReferenceV a lam) x =
      -(8 * a ^ 2 / (1 - 2 * a) ^ 2) * x * (1 - lam) *
        (2 * lam + (lam + 1) * (a * x ^ 2 / (1 - 2 * a))) /
        ((1 + a * x ^ 2 / (1 - 2 * a)) ^ 2 * (lam + a * x ^ 2 / (1 - 2 * a)) ^ 2) := by
  set c : ℝ := 1 - 2 * a
  set b : ℝ := a * x ^ 2 / c
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hb_nonneg : 0 ≤ b := by positivity
  have h1' : 1 + b ≠ 0 := by linarith
  have hl' : lam + b ≠ 0 := by linarith
  have hU1 : slowReferenceU a 1 x = c * (1 + b) := by
    unfold slowReferenceU; dsimp [c, b]
    field_simp [show (1 - 2 * a : ℝ) ≠ 0 by linarith]
  have hUl : slowReferenceU a lam x = c * (lam + b) := by
    unfold slowReferenceU; dsimp [c, b]
    field_simp [show (1 - 2 * a : ℝ) ≠ 0 by linarith]
  rw [deriv_slowReferenceV_four_terms ha ha' hlam x, hU1, hUl]
  change (4 * a / c) * (2 * a * x / (c * (1 + b)) +
      2 * a * c * x / (c * (1 + b)) ^ 2 -
      2 * a * x / (c * (lam + b)) -
      2 * a * c * lam * x / (c * (lam + b)) ^ 2) =
    -(8 * a ^ 2 / c ^ 2) * x * (1 - lam) * (2 * lam + (lam + 1) * b) /
      ((1 + b) ^ 2 * (lam + b) ^ 2)
  rw [mul_pow, mul_pow]
  have h_ident : 1 / (1 + b) + 1 / (1 + b) ^ 2 - 1 / (lam + b) - lam / (lam + b) ^ 2 =
      -(1 - lam) * (2 * lam + (lam + 1) * b) / ((1 + b) ^ 2 * (lam + b) ^ 2) := by
    field_simp [h1', hl']
    ring
  calc (4 * a / c) * (2 * a * x / (c * (1 + b)) +
          2 * a * c * x / (c ^ 2 * (1 + b) ^ 2) -
          2 * a * x / (c * (lam + b)) -
          2 * a * c * lam * x / (c ^ 2 * (lam + b) ^ 2))
      = (8 * a ^ 2 / c ^ 2) * x *
          (1 / (1 + b) + 1 / (1 + b) ^ 2 - 1 / (lam + b) - lam / (lam + b) ^ 2) := by
        field_simp [hc_pos.ne', h1', hl']
        ring
    _ = (8 * a ^ 2 / c ^ 2) * x *
          (-(1 - lam) * (2 * lam + (lam + 1) * b) / ((1 + b) ^ 2 * (lam + b) ^ 2)) := by
        rw [h_ident]
    _ = -(8 * a ^ 2 / c ^ 2) * x * (1 - lam) * (2 * lam + (lam + 1) * b) /
          ((1 + b) ^ 2 * (lam + b) ^ 2) := by ring

theorem slowReference_neg_x_deriv_V_le {a lam : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (x : ℝ) :
    -x * deriv (slowReferenceV a lam) x ≤
      (16 * a / (1 - 2 * a)) * (a * x ^ 2 / slowReferenceU a lam x) := by
  rw [deriv_slowReferenceV_eq_rational ha ha' hlam x]
  set c : ℝ := 1 - 2 * a
  have hc : 0 < c := by dsimp [c]; linarith
  set b : ℝ := a * x ^ 2 / c
  have hb : 0 ≤ b := by positivity
  have h1 : 1 ≤ 1 + b := by linarith
  have hl : 0 < lam + b := by linarith
  have hU : slowReferenceU a lam x = c * (lam + b) := by
    unfold slowReferenceU; dsimp [b]; field_simp [hc.ne']; ring
  have hUpos : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
  have hpoly : 2 * lam + (lam + 1) * b ≤ 2 * (lam + b) := by nlinarith
  have hfrac1 : (1 - lam) / (1 + b) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg b]
  have hfrac2 : (2 * lam + (lam + 1) * b) / (lam + b) ≤ 2 := by
    rw [div_le_iff₀ hl]
    exact hpoly
  have hprod : (1 - lam) / (1 + b) ^ 2 * ((2 * lam + (lam + 1) * b) / (lam + b)) ≤ 2 := by
    have hnonneg1 : 0 ≤ (1 - lam) / (1 + b) ^ 2 := div_nonneg (by linarith) (by positivity)
    have hnonneg2 : 0 ≤ (2 * lam + (lam + 1) * b) / (lam + b) :=
      div_nonneg (by positivity) hl.le
    calc (1 - lam) / (1 + b) ^ 2 * ((2 * lam + (lam + 1) * b) / (lam + b))
        ≤ 1 * 2 := mul_le_mul hfrac1 hfrac2 hnonneg2 zero_le_one
      _ = 2 := one_mul 2
  have hlhs : -x * (-(8 * a ^ 2 / c ^ 2) * x * (1 - lam) * (2 * lam + (lam + 1) * b) /
      ((1 + b) ^ 2 * (lam + b) ^ 2)) =
      (8 * a / c) * (a * x ^ 2 / slowReferenceU a lam x) *
        ((1 - lam) / (1 + b) ^ 2 * ((2 * lam + (lam + 1) * b) / (lam + b))) := by
    rw [hU]
    field_simp [hc.ne', (show 1 + b ≠ 0 by linarith), hl.ne']
  rw [hlhs]
  have hpref : 0 ≤ (8 * a / c) * (a * x ^ 2 / slowReferenceU a lam x) := by
    positivity
  calc (8 * a / c) * (a * x ^ 2 / slowReferenceU a lam x) *
        ((1 - lam) / (1 + b) ^ 2 * ((2 * lam + (lam + 1) * b) / (lam + b)))
      ≤ (8 * a / c) * (a * x ^ 2 / slowReferenceU a lam x) * 2 :=
        mul_le_mul_of_nonneg_left hprod hpref
    _ = (16 * a / c) * (a * x ^ 2 / slowReferenceU a lam x) := by ring

theorem slowReference_neg_x_deriv_V_nonneg {a lam : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (x : ℝ) :
    0 ≤ -x * deriv (slowReferenceV a lam) x := by
  rw [deriv_slowReferenceV_eq_rational ha ha' hlam x]
  set c : ℝ := 1 - 2 * a
  have hc : 0 < c := by dsimp [c]; linarith
  have hb : 0 ≤ a * x ^ 2 / c := by positivity
  have hnum : 0 ≤ (8 * a ^ 2 / c ^ 2) * x ^ 2 * (1 - lam) *
      (2 * lam + (lam + 1) * (a * x ^ 2 / c)) := by
    have h1 : 0 ≤ 1 - lam := by linarith
    positivity
  have hden : 0 < (1 + a * x ^ 2 / c) ^ 2 * (lam + a * x ^ 2 / c) ^ 2 := by positivity
  have heq : -x * (-(8 * a ^ 2 / c ^ 2) * x * (1 - lam) *
        (2 * lam + (lam + 1) * (a * x ^ 2 / c)) /
        ((1 + a * x ^ 2 / c) ^ 2 * (lam + a * x ^ 2 / c) ^ 2)) =
      ((8 * a ^ 2 / c ^ 2) * x ^ 2 * (1 - lam) *
        (2 * lam + (lam + 1) * (a * x ^ 2 / c))) /
        ((1 + a * x ^ 2 / c) ^ 2 * (lam + a * x ^ 2 / c) ^ 2) := by
    ring
  rw [heq]
  exact div_nonneg hnum hden.le

theorem hasDerivAt_slowReferenceV_time {a t : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (ht : t < 1) (x : ℝ) :
    HasDerivAt (fun s : ℝ => slowReferenceV a (1 - s) x)
      (4 * a * (1 - 2 * a) * (1 - t) / (slowReferenceU a (1 - t) x) ^ 2) t := by
  set c : ℝ := 1 - 2 * a
  have hc : 0 < c := by dsimp [c]; linarith
  set b : ℝ := a * x ^ 2 / c
  have hb : 0 ≤ b := by positivity
  have hlam : 0 < 1 - t := sub_pos.mpr ht
  have hlpos : 0 < (1 - t) + b := by linarith
  have h1pos : 0 < 1 + b := by linarith
  have hU_eq : slowReferenceU a (1 - t) x = c * ((1 - t) + b) := by
    unfold slowReferenceU; dsimp [b]; field_simp [hc.ne']; ring
  let G : ℝ → ℝ := fun s =>
    1 + (4 * a / c) * (Real.log (1 + b) + b / (1 + b) -
      Real.log ((1 - s) + b) - b * ((1 - s) + b)⁻¹)
  have hev : (fun s : ℝ => slowReferenceV a (1 - s) x) =ᶠ[𝓝 t] G := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    have hs' : s < 1 := hs
    have hsl : 0 < (1 - s) + b := by linarith
    unfold slowReferenceV
    dsimp only [G, c, b]
    rw [Real.log_div h1pos.ne' hsl.ne']
    ring
  have hd_arg : HasDerivAt (fun s : ℝ => (1 - s) + b) (-1 : ℝ) t := by
    simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).add_const b
  have hd_log : HasDerivAt (fun s : ℝ => Real.log ((1 - s) + b)) (-1 / ((1 - t) + b)) t :=
    hd_arg.log hlpos.ne'
  have hd_inv : HasDerivAt (fun s : ℝ => b * ((1 - s) + b)⁻¹)
      (b * (-(-1) / ((1 - t) + b) ^ 2)) t :=
    (hd_arg.inv hlpos.ne').const_mul b
  have hd_inner := ((hasDerivAt_const t (Real.log (1 + b) + b / (1 + b))).sub hd_log).sub hd_inv
  have hd_all := (hd_inner.const_mul (4 * a / c)).const_add 1
  refine (hd_all.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hU_eq]
  field_simp [hc.ne', hlpos.ne']
  ring

theorem slowReference_V_time_eq_cancellation {a t : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (ht : t < 1) (x : ℝ) :
    4 * a * (1 - 2 * a) * (1 - t) / (slowReferenceU a (1 - t) x) ^ 2 =
      2 * deriv (deriv (slowReferenceU a (1 - t))) x / slowReferenceU a (1 - t) x -
        (deriv (slowReferenceU a (1 - t)) x) ^ 2 / (slowReferenceU a (1 - t) x) ^ 2 := by
  rw [deriv_deriv_slowReferenceU, deriv_slowReferenceU]
  have hUpos : 0 < slowReferenceU a (1 - t) x :=
    slowReferenceU_pos ha ha' (sub_pos.mpr ht)
  have hU_eq : slowReferenceU a (1 - t) x = (1 - 2 * a) * (1 - t) + a * x ^ 2 := rfl
  field_simp [hUpos.ne']
  rw [hU_eq]
  ring

theorem slowReference_ricciFlowErrorRadial_eq {a t : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (ht : t ∈ Set.Ico 0 1) (x : ℝ) :
    doublyWarpedRicciFlowErrorRadial (slowReferenceV a (1 - t)) (slowReferenceU a (1 - t))
        (fun y => 4 * a * (1 - 2 * a) * (1 - t) / (slowReferenceU a (1 - t) y) ^ 2) x =
      deriv (slowReferenceV a (1 - t)) x * deriv (slowReferenceU a (1 - t)) x /
        (slowReferenceV a (1 - t) x * slowReferenceU a (1 - t) x) := by
  have hlam : 0 < 1 - t := sub_pos.mpr ht.2
  have hlam1 : 1 - t ≤ 1 := by linarith [ht.1]
  have hVne : slowReferenceV a (1 - t) x ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1))
  have hUne : slowReferenceU a (1 - t) x ≠ 0 :=
    ne_of_gt (slowReferenceU_pos ha ha' hlam)
  exact doublyWarpedRicciFlowErrorRadial_eq_of_cancellation
    (slowReferenceV a (1 - t)) (slowReferenceU a (1 - t)) _ x hVne hUne
    (slowReference_V_time_eq_cancellation ha ha' ht.2 x)

theorem slowReference_ricciFlowErrorSpherical_eq {a t : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (ht : t ∈ Set.Ico 0 1) (x : ℝ) :
    doublyWarpedRicciFlowErrorSpherical (slowReferenceV a (1 - t)) (slowReferenceU a (1 - t))
        (fun _ => -(1 - 2 * a)) x =
      2 * a * (1 - (slowReferenceV a (1 - t) x)⁻¹) +
        deriv (slowReferenceU a (1 - t)) x * deriv (slowReferenceV a (1 - t)) x /
          (2 * (slowReferenceV a (1 - t) x) ^ 2) := by
  have hlam : 0 < 1 - t := sub_pos.mpr ht.2
  have hlam1 : 1 - t ≤ 1 := by linarith [ht.1]
  have hVne : slowReferenceV a (1 - t) x ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1))
  have h := doublyWarpedRicciFlowErrorSpherical_eq_of_cancellation
    (slowReferenceV a (1 - t)) (slowReferenceU a (1 - t)) (fun _ => -(1 - 2 * a)) a x hVne
    (deriv_deriv_slowReferenceU a (1 - t) x) rfl
  simpa only [one_div] using h

theorem metricScalarAt_slowReference {a lam : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (y : SpatialNeckSphere) (x : ℝ) :
    metricScalarAt (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) (y, x) =
      1 / slowReferenceU a lam x -
        4 * a / (slowReferenceV a lam x * slowReferenceU a lam x) +
        (2 * a * x) * deriv (slowReferenceV a lam) x /
          ((slowReferenceV a lam x) ^ 2 * slowReferenceU a lam x) +
        (2 * a * x) ^ 2 / (2 * slowReferenceV a lam x * (slowReferenceU a lam x) ^ 2) := by
  rw [slowReferenceDoublyWarpedMetric, metricScalarAt_doublyWarpedCylinderMetric,
    deriv_deriv_slowReferenceU, deriv_slowReferenceU]
  ring

theorem metricRicciAt_slowReference_radial {a lam : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (y : SpatialNeckSphere) (x : ℝ) :
    metricRicciAt (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) (y, x)
      (vec2 (((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) : TangentSpace CylModel (y, x))
        (((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) : TangentSpace CylModel (y, x))) =
      -(2 * a) / slowReferenceU a lam x +
        (2 * a * x) * deriv (slowReferenceV a lam) x /
          (2 * slowReferenceV a lam x * slowReferenceU a lam x) +
        (2 * a * x) ^ 2 / (2 * (slowReferenceU a lam x) ^ 2) := by
  rw [slowReferenceDoublyWarpedMetric, metricRicciAt_doublyWarpedCylinderMetric_radial,
    deriv_deriv_slowReferenceU, deriv_slowReferenceU]

theorem metricRicciAt_slowReference_vertical {a lam : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (y : SpatialNeckSphere) (x : ℝ)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) y))
    (hb : ∀ i j, cylinderSphereMetric.inner y (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (i : Fin 2) :
    metricRicciAt (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) (y, x)
      (vec2 (((b i : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) : TangentSpace CylModel (y, x))
        (((b i : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) : TangentSpace CylModel (y, x))) =
      (1 - (2 * a) / slowReferenceV a lam x +
        (2 * a * x) * deriv (slowReferenceV a lam) x / (2 * (slowReferenceV a lam x) ^ 2)) / 2 := by
  rw [slowReferenceDoublyWarpedMetric,
    metricRicciAt_doublyWarpedCylinderMetric_vertical (b := b) (hb := hb) (a := i),
    deriv_deriv_slowReferenceU, deriv_slowReferenceU]

/-! ## 3. Higher-order spatial derivative bounds and weighted coefficient calculus -/

private lemma contDiff_poly_div_quad {a μ c : ℝ} (_ha : 0 < a) (hμ : 0 < μ) (hc : 0 < c)
    (p q : ℕ) :
    ContDiff ℝ ∞ (fun y : ℝ => y ^ p / (c * μ + a * y ^ 2) ^ q) := by
  have hden : ∀ y : ℝ, (c * μ + a * y ^ 2) ^ q ≠ 0 := by
    intro y
    have hpos : 0 < c * μ + a * y ^ 2 := by positivity
    exact pow_ne_zero q hpos.ne'
  exact (contDiff_id.pow p).div
    ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).pow q) hden

private lemma deriv_poly_div_quad {a μ c : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hc : 0 < c)
    (p q : ℕ) :
    deriv (fun y : ℝ => y ^ p / (c * μ + a * y ^ 2) ^ q) =
      match p with
      | 0 => fun y => -(2 * (q : ℝ) * a) * (y ^ 1 / (c * μ + a * y ^ 2) ^ (q + 1))
      | p' + 1 => fun y =>
          ((p' + 1 : ℝ)) * (y ^ p' / (c * μ + a * y ^ 2) ^ q) -
            (2 * (q : ℝ) * a) * (y ^ (p' + 2) / (c * μ + a * y ^ 2) ^ (q + 1)) := by
  funext y
  have hW : 0 < c * μ + a * y ^ 2 := by positivity
  have hWq : (c * μ + a * y ^ 2) ^ q ≠ 0 := pow_ne_zero q hW.ne'
  have hdW : HasDerivAt (fun z : ℝ => c * μ + a * z ^ 2) (2 * a * y) y := by
    have h0 := ((hasDerivAt_pow 2 y).const_mul a).const_add (c * μ)
    exact h0.congr_deriv (by norm_num; ring)
  have hdWq : HasDerivAt (fun z : ℝ => (c * μ + a * z ^ 2) ^ q)
      ((q : ℝ) * (c * μ + a * y ^ 2) ^ (q - 1) * (2 * a * y)) y :=
    hdW.pow q
  have hdyp : HasDerivAt (fun z : ℝ => z ^ p) ((p : ℝ) * y ^ (p - 1)) y :=
    hasDerivAt_pow p y
  have hdiv := (hdyp.div hdWq hWq).deriv
  change deriv ((fun z : ℝ => z ^ p) / (fun z : ℝ => (c * μ + a * z ^ 2) ^ q)) y = _
  rw [hdiv]
  cases p with
  | zero =>
    cases q with
    | zero => simp
    | succ q' =>
      simp only [Nat.add_sub_cancel]
      field_simp [hW.ne']
      ring
  | succ p' =>
    cases q with
    | zero =>
      simp
    | succ q' =>
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp [hW.ne']
      ring

theorem iteratedDeriv_poly_div_slowU_le (k p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a μ c x : ℝ), 0 < a → 0 < μ → 0 < c →
      |iteratedDeriv k (fun y : ℝ => y ^ p / (c * μ + a * y ^ 2) ^ q) x| ≤
        C * a ^ (((k : ℝ) - p) / 2) *
          (c * μ + a * x ^ 2) ^ (((p : ℝ) - 2 * q - k) / 2) := by
  induction k generalizing p q with
  | zero =>
    refine ⟨1, zero_le_one, fun a μ c x ha hμ hc => ?_⟩
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, zero_sub, one_mul]
    have hW : 0 < c * μ + a * x ^ 2 := by positivity
    have hax : a * x ^ 2 ≤ c * μ + a * x ^ 2 := by nlinarith [mul_pos hc hμ]
    have hx_sq : |x| ^ 2 ≤ (c * μ + a * x ^ 2) / a := by
      rw [sq_abs, le_div_iff₀ ha]
      linarith
    have hx_le : |x| ≤ a ^ (-(1 / 2 : ℝ)) * (c * μ + a * x ^ 2) ^ (1 / 2 : ℝ) := by
      have hsqrt : |x| ≤ ((c * μ + a * x ^ 2) / a) ^ (1 / 2 : ℝ) := by
        calc |x| = (|x| ^ 2) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x)]
              norm_num
          _ ≤ ((c * μ + a * x ^ 2) / a) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (sq_nonneg |x|) hx_sq (by norm_num)
      rw [Real.div_rpow hW.le ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le] at hsqrt
      linarith [hsqrt]
    have hxp : |x| ^ p ≤ a ^ (-(p : ℝ) / 2) * (c * μ + a * x ^ 2) ^ ((p : ℝ) / 2) := by
      have h0 : 0 ≤ a ^ (-(1 / 2 : ℝ)) * (c * μ + a * x ^ 2) ^ (1 / 2 : ℝ) := by positivity
      calc |x| ^ p ≤ (a ^ (-(1 / 2 : ℝ)) * (c * μ + a * x ^ 2) ^ (1 / 2 : ℝ)) ^ p :=
            pow_le_pow_left₀ (abs_nonneg x) hx_le p
        _ = (a ^ (-(1 / 2 : ℝ))) ^ p * ((c * μ + a * x ^ 2) ^ (1 / 2 : ℝ)) ^ p := mul_pow _ _ _
        _ = a ^ (-(p : ℝ) / 2) * (c * μ + a * x ^ 2) ^ ((p : ℝ) / 2) := by
            rw [← Real.rpow_natCast (a ^ (-(1 / 2 : ℝ))) p,
              ← Real.rpow_mul ha.le,
              ← Real.rpow_natCast ((c * μ + a * x ^ 2) ^ (1 / 2 : ℝ)) p,
              ← Real.rpow_mul hW.le]
            congr 2 <;> ring
    rw [abs_div, abs_pow, abs_pow, abs_of_pos hW]
    calc |x| ^ p / (c * μ + a * x ^ 2) ^ q
        ≤ (a ^ (-(p : ℝ) / 2) * (c * μ + a * x ^ 2) ^ ((p : ℝ) / 2)) /
            (c * μ + a * x ^ 2) ^ q :=
          div_le_div_of_nonneg_right hxp (pow_nonneg hW.le q)
      _ = a ^ (-(p : ℝ) / 2) * (c * μ + a * x ^ 2) ^ (((p : ℝ) - 2 * q) / 2) := by
          rw [← Real.rpow_natCast (c * μ + a * x ^ 2) q, div_eq_mul_inv, mul_assoc,
            ← Real.rpow_neg hW.le, ← Real.rpow_add hW]
          congr 2
          ring
  | succ k ih =>
    rcases p with _ | p'
    · obtain ⟨C1, hC1, h1⟩ := ih 1 (q + 1)
      refine ⟨2 * (q : ℝ) * C1, by positivity, fun a μ c x ha hμ hc => ?_⟩
      have hW : 0 < c * μ + a * x ^ 2 := by positivity
      rw [iteratedDeriv_succ', deriv_poly_div_quad ha hμ hc 0 q]
      simp only [Nat.cast_zero, sub_zero]
      rw [iteratedDeriv_const_mul_field, abs_mul, abs_neg]
      have hnonneg : 0 ≤ 2 * (q : ℝ) * a := by positivity
      rw [abs_of_nonneg hnonneg]
      have hb := h1 a μ c x ha hμ hc
      simp only [Nat.cast_one] at hb
      have ha_eq : a * a ^ (((k : ℝ) - 1) / 2) = a ^ (((((k + 1 : ℕ) : ℝ)) - 0) / 2) := by
        calc a * a ^ (((k : ℝ) - 1) / 2)
            = a ^ (1 : ℝ) * a ^ (((k : ℝ) - 1) / 2) := by rw [Real.rpow_one]
          _ = a ^ (1 + ((k : ℝ) - 1) / 2) := by rw [Real.rpow_add ha]
          _ = a ^ (((((k + 1 : ℕ) : ℝ)) - 0) / 2) := by congr 1; push_cast; ring
      have hW_eq : (c * μ + a * x ^ 2) ^ (((1 : ℝ) - 2 * ((q + 1 : ℕ) : ℝ) - k) / 2) =
          (c * μ + a * x ^ 2) ^ (((0 : ℝ) - 2 * q - ((k + 1 : ℕ) : ℝ)) / 2) := by
        congr 1
        push_cast
        ring
      calc 2 * (q : ℝ) * a * |iteratedDeriv k
            (fun y : ℝ => y ^ 1 / (c * μ + a * y ^ 2) ^ (q + 1)) x|
          ≤ 2 * (q : ℝ) * a * (C1 * a ^ (((k : ℝ) - 1) / 2) *
              (c * μ + a * x ^ 2) ^ (((1 : ℝ) - 2 * ((q + 1 : ℕ) : ℝ) - k) / 2)) :=
            mul_le_mul_of_nonneg_left hb hnonneg
        _ = 2 * (q : ℝ) * C1 * (a * a ^ (((k : ℝ) - 1) / 2)) *
              (c * μ + a * x ^ 2) ^ (((1 : ℝ) - 2 * ((q + 1 : ℕ) : ℝ) - k) / 2) := by ring
        _ = 2 * (q : ℝ) * C1 * a ^ (((((k + 1 : ℕ) : ℝ)) - 0) / 2) *
              (c * μ + a * x ^ 2) ^ (((0 : ℝ) - 2 * q - ((k + 1 : ℕ) : ℝ)) / 2) := by
            rw [ha_eq, hW_eq]
        _ = 2 * (q : ℝ) * C1 * a ^ (((k + 1 : ℕ) : ℝ) / 2) *
              (c * μ + a * x ^ 2) ^ (((0 : ℝ) - 2 * q - ((k + 1 : ℕ) : ℝ)) / 2) := by
            rw [sub_zero]
    · obtain ⟨C1, hC1, h1⟩ := ih p' q
      obtain ⟨C2, hC2, h2⟩ := ih (p' + 2) (q + 1)
      refine ⟨(p' + 1 : ℝ) * C1 + 2 * (q : ℝ) * C2, by positivity,
        fun a μ c x ha hμ hc => ?_⟩
      have hW : 0 < c * μ + a * x ^ 2 := by positivity
      rw [iteratedDeriv_succ', deriv_poly_div_quad ha hμ hc (p' + 1) q]
      dsimp only
      have hf1 : ContDiffAt ℝ k
          (fun y : ℝ => ((p' + 1 : ℝ)) * (y ^ p' / (c * μ + a * y ^ 2) ^ q)) x :=
        (contDiff_const.mul (contDiff_poly_div_quad ha hμ hc p' q)).contDiffAt.of_le (by simp)
      have hf2 : ContDiffAt ℝ k
          (fun y : ℝ => (2 * (q : ℝ) * a) *
            (y ^ (p' + 2) / (c * μ + a * y ^ 2) ^ (q + 1))) x :=
        (contDiff_const.mul
          (contDiff_poly_div_quad ha hμ hc (p' + 2) (q + 1))).contDiffAt.of_le (by simp)
      rw [show (fun y : ℝ => ((p' + 1 : ℝ)) * (y ^ p' / (c * μ + a * y ^ 2) ^ q) -
            (2 * (q : ℝ) * a) * (y ^ (p' + 2) / (c * μ + a * y ^ 2) ^ (q + 1))) =
          (fun y : ℝ => ((p' + 1 : ℝ)) * (y ^ p' / (c * μ + a * y ^ 2) ^ q)) -
          (fun y : ℝ => (2 * (q : ℝ) * a) *
            (y ^ (p' + 2) / (c * μ + a * y ^ 2) ^ (q + 1))) from rfl]
      rw [iteratedDeriv_sub hf1 hf2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      have htri := abs_sub
        (((p' + 1 : ℝ)) * iteratedDeriv k (fun y : ℝ => y ^ p' / (c * μ + a * y ^ 2) ^ q) x)
        ((2 * (q : ℝ) * a) *
          iteratedDeriv k (fun y : ℝ => y ^ (p' + 2) / (c * μ + a * y ^ 2) ^ (q + 1)) x)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ p' + 1),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ) * a)] at htri
      have hb1 := mul_le_mul_of_nonneg_left (h1 a μ c x ha hμ hc)
        (by positivity : (0 : ℝ) ≤ p' + 1)
      have hb2 := mul_le_mul_of_nonneg_left (h2 a μ c x ha hμ hc)
        (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ) * a)
      have he1 : a ^ (((k : ℝ) - p') / 2) =
          a ^ (((((k + 1 : ℕ) : ℝ)) - ((p' + 1 : ℕ) : ℝ)) / 2) := by
        congr 1; push_cast; ring
      have heW1 : (c * μ + a * x ^ 2) ^ (((p' : ℝ) - 2 * q - k) / 2) =
          (c * μ + a * x ^ 2) ^ (((((p' + 1 : ℕ) : ℝ)) - 2 * q - ((k + 1 : ℕ) : ℝ)) / 2) := by
        congr 1; push_cast; ring
      have he2 : a * a ^ (((k : ℝ) - ((p' + 2 : ℕ) : ℝ)) / 2) =
          a ^ (((((k + 1 : ℕ) : ℝ)) - ((p' + 1 : ℕ) : ℝ)) / 2) := by
        calc a * a ^ (((k : ℝ) - ((p' + 2 : ℕ) : ℝ)) / 2)
            = a ^ (1 : ℝ) * a ^ (((k : ℝ) - ((p' + 2 : ℕ) : ℝ)) / 2) := by rw [Real.rpow_one]
          _ = a ^ (1 + ((k : ℝ) - ((p' + 2 : ℕ) : ℝ)) / 2) := by rw [Real.rpow_add ha]
          _ = a ^ (((((k + 1 : ℕ) : ℝ)) - ((p' + 1 : ℕ) : ℝ)) / 2) := by
              congr 1; push_cast; ring
      have heW2 : (c * μ + a * x ^ 2) ^ (((((p' + 2 : ℕ) : ℝ)) - 2 * ((q + 1 : ℕ) : ℝ) - k) / 2) =
          (c * μ + a * x ^ 2) ^ (((((p' + 1 : ℕ) : ℝ)) - 2 * q - ((k + 1 : ℕ) : ℝ)) / 2) := by
        congr 1; push_cast; ring
      rw [he1, heW1] at hb1
      rw [show 2 * (q : ℝ) * a * (C2 * a ^ (((k : ℝ) - ((p' + 2 : ℕ) : ℝ)) / 2) *
            (c * μ + a * x ^ 2) ^
              (((((p' + 2 : ℕ) : ℝ)) - 2 * ((q + 1 : ℕ) : ℝ) - k) / 2)) =
          2 * (q : ℝ) * C2 * (a * a ^ (((k : ℝ) - ((p' + 2 : ℕ) : ℝ)) / 2)) *
            (c * μ + a * x ^ 2) ^
              (((((p' + 2 : ℕ) : ℝ)) - 2 * ((q + 1 : ℕ) : ℝ) - k) / 2) by ring,
        he2, heW2] at hb2
      calc |((p' + 1 : ℝ)) * iteratedDeriv k (fun y : ℝ => y ^ p' / (c * μ + a * y ^ 2) ^ q) x -
              (2 * (q : ℝ) * a) *
                iteratedDeriv k (fun y : ℝ => y ^ (p' + 2) / (c * μ + a * y ^ 2) ^ (q + 1)) x|
          ≤ ((p' + 1 : ℝ) * |iteratedDeriv k (fun y : ℝ => y ^ p' / (c * μ + a * y ^ 2) ^ q) x|) +
              (2 * (q : ℝ) * a *
                |iteratedDeriv k (fun y : ℝ => y ^ (p' + 2) / (c * μ + a * y ^ 2) ^ (q + 1)) x|) :=
            htri
        _ ≤ ((p' + 1 : ℝ) * C1 * a ^ (((((k + 1 : ℕ) : ℝ)) - ((p' + 1 : ℕ) : ℝ)) / 2) *
              (c * μ + a * x ^ 2) ^ (((((p' + 1 : ℕ) : ℝ)) - 2 * q - ((k + 1 : ℕ) : ℝ)) / 2)) +
            (2 * (q : ℝ) * C2 * a ^ (((((k + 1 : ℕ) : ℝ)) - ((p' + 1 : ℕ) : ℝ)) / 2) *
              (c * μ + a * x ^ 2) ^ (((((p' + 1 : ℕ) : ℝ)) - 2 * q - ((k + 1 : ℕ) : ℝ)) / 2)) := by
            linarith [hb1, hb2]
        _ = ((p' + 1 : ℝ) * C1 + 2 * (q : ℝ) * C2) *
              a ^ (((((k + 1 : ℕ) : ℝ)) - ((p' + 1 : ℕ) : ℝ)) / 2) *
              (c * μ + a * x ^ 2) ^ (((((p' + 1 : ℕ) : ℝ)) - 2 * q - ((k + 1 : ℕ) : ℝ)) / 2) := by
            ring

theorem slowReferenceV_iteratedDeriv_succ_le (k : ℕ) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (a lam x : ℝ), 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 →
      |iteratedDeriv (k + 1) (slowReferenceV a lam) x| ≤
        Ck * a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) *
          (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
  obtain ⟨C1, hC1, h1⟩ := iteratedDeriv_poly_div_slowU_le k 1 1
  obtain ⟨C2, hC2, h2⟩ := iteratedDeriv_poly_div_slowU_le k 1 2
  refine ⟨10 * C1 + 10 * C2 + 10 * C1 + 10 * C2, by positivity,
    fun a lam x ha ha' hlam hlam1 => ?_⟩
  set c : ℝ := 1 - 2 * a
  have hc : 0 < c := by dsimp [c]; linarith
  have hc_ge : (4 : ℝ) / 5 ≤ c := by dsimp [c]; linarith
  have h4c : 4 / c ≤ 5 := by rw [div_le_iff₀ hc]; linarith
  have h1c : 1 / c ≤ 5 / 4 := by rw [div_le_iff₀ hc]; linarith
  have hU1 : 0 < slowReferenceU a 1 x := slowReferenceU_pos ha ha' zero_lt_one
  have hUl : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
  have hUl_le_U1 : slowReferenceU a lam x ≤ slowReferenceU a 1 x :=
    slowReferenceU_le_one ha ha' hlam1 x
  have hderiv : deriv (slowReferenceV a lam) = fun y : ℝ =>
      (8 * a ^ 2 / c) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) +
      (8 * a ^ 2) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 2) -
      (8 * a ^ 2 / c) * (y ^ 1 / (c * lam + a * y ^ 2) ^ 1) -
      (8 * a ^ 2 * lam) * (y ^ 1 / (c * lam + a * y ^ 2) ^ 2) := by
    funext y
    rw [deriv_slowReferenceV_four_terms ha ha' hlam y]
    have hs1 : slowReferenceU a 1 y = c * 1 + a * y ^ 2 := by unfold slowReferenceU; dsimp [c]
    have hsl : slowReferenceU a lam y = c * lam + a * y ^ 2 := by
      unfold slowReferenceU; dsimp [c]
    rw [hs1, hsl]
    change (4 * a / c) * _ = _
    field_simp [hc.ne']
    ring
  rw [iteratedDeriv_succ', hderiv]
  have hf1 : ContDiffAt ℝ k
      (fun y : ℝ => (8 * a ^ 2 / c) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 1)) x :=
    (contDiff_const.mul (contDiff_poly_div_quad ha zero_lt_one hc 1 1)).contDiffAt.of_le (by simp)
  have hf2 : ContDiffAt ℝ k
      (fun y : ℝ => (8 * a ^ 2) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 2)) x :=
    (contDiff_const.mul (contDiff_poly_div_quad ha zero_lt_one hc 1 2)).contDiffAt.of_le (by simp)
  have hf3 : ContDiffAt ℝ k
      (fun y : ℝ => (8 * a ^ 2 / c) * (y ^ 1 / (c * lam + a * y ^ 2) ^ 1)) x :=
    (contDiff_const.mul (contDiff_poly_div_quad ha hlam hc 1 1)).contDiffAt.of_le (by simp)
  have hf4 : ContDiffAt ℝ k
      (fun y : ℝ => (8 * a ^ 2 * lam) * (y ^ 1 / (c * lam + a * y ^ 2) ^ 2)) x :=
    (contDiff_const.mul (contDiff_poly_div_quad ha hlam hc 1 2)).contDiffAt.of_le (by simp)
  have hf12 : ContDiffAt ℝ k
      (fun y : ℝ => (8 * a ^ 2 / c) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) +
        (8 * a ^ 2) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 2)) x := hf1.add hf2
  have hf123 : ContDiffAt ℝ k
      (fun y : ℝ => (8 * a ^ 2 / c) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) +
        (8 * a ^ 2) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 2) -
        (8 * a ^ 2 / c) * (y ^ 1 / (c * lam + a * y ^ 2) ^ 1)) x := hf12.sub hf3
  have hiter4 :
      iteratedDeriv k
        (fun y : ℝ => (8 * a ^ 2 / c) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) +
          (8 * a ^ 2) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 2) -
          (8 * a ^ 2 / c) * (y ^ 1 / (c * lam + a * y ^ 2) ^ 1) -
          (8 * a ^ 2 * lam) * (y ^ 1 / (c * lam + a * y ^ 2) ^ 2)) x =
        ((8 * a ^ 2 / c) * iteratedDeriv k (fun y => y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) x +
          (8 * a ^ 2) * iteratedDeriv k (fun y => y ^ 1 / (c * 1 + a * y ^ 2) ^ 2) x -
          (8 * a ^ 2 / c) * iteratedDeriv k (fun y => y ^ 1 / (c * lam + a * y ^ 2) ^ 1) x) -
          (8 * a ^ 2 * lam) *
            iteratedDeriv k (fun y => y ^ 1 / (c * lam + a * y ^ 2) ^ 2) x := by
    have hsub4 : iteratedDeriv k
          (fun y : ℝ => ((8 * a ^ 2 / c) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) +
            (8 * a ^ 2) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 2) -
            (8 * a ^ 2 / c) * (y ^ 1 / (c * lam + a * y ^ 2) ^ 1)) -
            (8 * a ^ 2 * lam) * (y ^ 1 / (c * lam + a * y ^ 2) ^ 2)) x =
        iteratedDeriv k (fun y : ℝ => (8 * a ^ 2 / c) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) +
            (8 * a ^ 2) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 2) -
            (8 * a ^ 2 / c) * (y ^ 1 / (c * lam + a * y ^ 2) ^ 1)) x -
          iteratedDeriv k
            (fun y : ℝ => (8 * a ^ 2 * lam) * (y ^ 1 / (c * lam + a * y ^ 2) ^ 2)) x :=
      iteratedDeriv_sub hf123 hf4
    have hsub3 : iteratedDeriv k
          (fun y : ℝ => ((8 * a ^ 2 / c) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) +
            (8 * a ^ 2) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 2)) -
            (8 * a ^ 2 / c) * (y ^ 1 / (c * lam + a * y ^ 2) ^ 1)) x =
        iteratedDeriv k (fun y : ℝ => (8 * a ^ 2 / c) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) +
            (8 * a ^ 2) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 2)) x -
          iteratedDeriv k (fun y : ℝ => (8 * a ^ 2 / c) * (y ^ 1 / (c * lam + a * y ^ 2) ^ 1)) x :=
      iteratedDeriv_sub hf12 hf3
    have hadd12 : iteratedDeriv k
          (fun y : ℝ => (8 * a ^ 2 / c) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) +
            (8 * a ^ 2) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 2)) x =
        iteratedDeriv k (fun y : ℝ => (8 * a ^ 2 / c) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 1)) x +
          iteratedDeriv k (fun y : ℝ => (8 * a ^ 2) * (y ^ 1 / (c * 1 + a * y ^ 2) ^ 2)) x :=
      iteratedDeriv_add hf1 hf2
    rw [hsub4, hsub3, hadd12]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  rw [hiter4]
  have hpow_a : a ^ 2 * a ^ (((k : ℝ) - 1) / 2) = a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha]
    congr 1; push_cast; ring
  have hpow_neg : ∀ {u v : ℝ}, 0 < u → u ≤ v →
      v ^ (-(((k + 1 : ℕ) : ℝ) / 2)) ≤ u ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
    intro u v hu huv
    exact Real.rpow_le_rpow_of_nonpos hu huv (neg_nonpos.mpr (by positivity))
  have heW1 : ((1 : ℝ) - 2 * 1 - k) / 2 = -(((k + 1 : ℕ) : ℝ) / 2) := by push_cast; ring
  have heW2 : ((1 : ℝ) - 2 * 2 - k) / 2 = -(((k + 1 : ℕ) : ℝ) / 2) - 1 := by push_cast; ring
  have hU1_eq : c * 1 + a * x ^ 2 = slowReferenceU a 1 x := by unfold slowReferenceU; ring
  have hUl_eq : c * lam + a * x ^ 2 = slowReferenceU a lam x := by unfold slowReferenceU; ring
  have ht1 : |(8 * a ^ 2 / c) * iteratedDeriv k (fun y => y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) x| ≤
      10 * C1 * a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) *
        (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hb := h1 a 1 c x ha zero_lt_one hc
    simp only [Nat.cast_one] at hb
    rw [heW1, hU1_eq] at hb
    have hcoeff : 8 * a ^ 2 / c ≤ 10 * a ^ 2 := by
      calc 8 * a ^ 2 / c = 2 * a ^ 2 * (4 / c) := by ring
        _ ≤ 2 * a ^ 2 * 5 := mul_le_mul_of_nonneg_left h4c (by positivity)
        _ = 10 * a ^ 2 := by ring
    have hUle := hpow_neg hUl hUl_le_U1
    calc (8 * a ^ 2 / c) * |iteratedDeriv k (fun y => y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) x|
        ≤ (10 * a ^ 2) * (C1 * a ^ (((k : ℝ) - 1) / 2) *
            (slowReferenceU a 1 x) ^ (-(((k + 1 : ℕ) : ℝ) / 2))) :=
          mul_le_mul hcoeff hb (abs_nonneg _) (by positivity)
      _ ≤ (10 * a ^ 2) * (C1 * a ^ (((k : ℝ) - 1) / 2) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2))) := by
          gcongr
      _ = 10 * C1 * (a ^ 2 * a ^ (((k : ℝ) - 1) / 2)) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by ring
      _ = 10 * C1 * a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by rw [hpow_a]
  have ht2 : |(8 * a ^ 2) * iteratedDeriv k (fun y => y ^ 1 / (c * 1 + a * y ^ 2) ^ 2) x| ≤
      10 * C2 * a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) *
        (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hb := h2 a 1 c x ha zero_lt_one hc
    simp only [Nat.cast_one, Nat.cast_ofNat] at hb
    rw [heW2, hU1_eq] at hb
    have hU1_ge_c : c ≤ slowReferenceU a 1 x := by
      have := slowReferenceU_ge ha ha' x (lam := 1)
      simpa [c] using this
    have hU1_inv : (slowReferenceU a 1 x) ^ (-(((k + 1 : ℕ) : ℝ) / 2) - 1) ≤
        (5 / 4) * (slowReferenceU a 1 x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
      rw [sub_eq_add_neg, Real.rpow_add hU1, Real.rpow_neg_one]
      have hinv_le : (slowReferenceU a 1 x)⁻¹ ≤ 5 / 4 := by
        rw [inv_eq_one_div]
        exact (div_le_div_of_nonneg_left zero_le_one hc hU1_ge_c).trans h1c
      have hnonneg : 0 ≤ (slowReferenceU a 1 x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by positivity
      nlinarith
    have hUle := hpow_neg hUl hUl_le_U1
    calc (8 * a ^ 2) * |iteratedDeriv k (fun y => y ^ 1 / (c * 1 + a * y ^ 2) ^ 2) x|
        ≤ (8 * a ^ 2) * (C2 * a ^ (((k : ℝ) - 1) / 2) *
            (slowReferenceU a 1 x) ^ (-(((k + 1 : ℕ) : ℝ) / 2) - 1)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ (8 * a ^ 2) * (C2 * a ^ (((k : ℝ) - 1) / 2) *
            ((5 / 4) * (slowReferenceU a 1 x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)))) := by
          gcongr
      _ ≤ (8 * a ^ 2) * (C2 * a ^ (((k : ℝ) - 1) / 2) *
            ((5 / 4) * (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)))) := by
          gcongr
      _ = 10 * C2 * (a ^ 2 * a ^ (((k : ℝ) - 1) / 2)) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by ring
      _ = 10 * C2 * a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by rw [hpow_a]
  have ht3 : |(8 * a ^ 2 / c) * iteratedDeriv k (fun y => y ^ 1 / (c * lam + a * y ^ 2) ^ 1) x| ≤
      10 * C1 * a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) *
        (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hb := h1 a lam c x ha hlam hc
    simp only [Nat.cast_one] at hb
    rw [heW1, hUl_eq] at hb
    have hcoeff : 8 * a ^ 2 / c ≤ 10 * a ^ 2 := by
      calc 8 * a ^ 2 / c = 2 * a ^ 2 * (4 / c) := by ring
        _ ≤ 2 * a ^ 2 * 5 := mul_le_mul_of_nonneg_left h4c (by positivity)
        _ = 10 * a ^ 2 := by ring
    calc (8 * a ^ 2 / c) * |iteratedDeriv k (fun y => y ^ 1 / (c * lam + a * y ^ 2) ^ 1) x|
        ≤ (10 * a ^ 2) * (C1 * a ^ (((k : ℝ) - 1) / 2) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2))) :=
          mul_le_mul hcoeff hb (abs_nonneg _) (by positivity)
      _ = 10 * C1 * (a ^ 2 * a ^ (((k : ℝ) - 1) / 2)) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by ring
      _ = 10 * C1 * a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by rw [hpow_a]
  have ht4 : |(8 * a ^ 2 * lam) * iteratedDeriv k (fun y => y ^ 1 / (c * lam + a * y ^ 2) ^ 2) x| ≤
      10 * C2 * a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) *
        (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hb := h2 a lam c x ha hlam hc
    simp only [Nat.cast_one, Nat.cast_ofNat] at hb
    rw [heW2, hUl_eq] at hb
    have hUl_ge : c * lam ≤ slowReferenceU a lam x := slowReferenceU_ge ha ha' x
    have hlam_le : lam * (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2) - 1) ≤
        (5 / 4) * (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
      rw [sub_eq_add_neg, Real.rpow_add hUl, Real.rpow_neg_one]
      have hlam_div : lam * (slowReferenceU a lam x)⁻¹ ≤ 5 / 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hUl]
        calc lam = (5 / 4) * ((4 / 5) * lam) := by ring
          _ ≤ (5 / 4) * (c * lam) := by nlinarith
          _ ≤ (5 / 4) * slowReferenceU a lam x := by linarith
      have hnonneg : 0 ≤ (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by positivity
      calc lam * ((slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) *
              (slowReferenceU a lam x)⁻¹)
          = (lam * (slowReferenceU a lam x)⁻¹) *
              (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by ring
        _ ≤ (5 / 4) * (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hlam_div hnonneg
    calc (8 * a ^ 2 * lam) * |iteratedDeriv k (fun y => y ^ 1 / (c * lam + a * y ^ 2) ^ 2) x|
        ≤ (8 * a ^ 2 * lam) * (C2 * a ^ (((k : ℝ) - 1) / 2) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2) - 1)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (8 * a ^ 2) * C2 * a ^ (((k : ℝ) - 1) / 2) *
            (lam * (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2) - 1)) := by ring
      _ ≤ (8 * a ^ 2) * C2 * a ^ (((k : ℝ) - 1) / 2) *
            ((5 / 4) * (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2))) := by
          gcongr
      _ = 10 * C2 * (a ^ 2 * a ^ (((k : ℝ) - 1) / 2)) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by ring
      _ = 10 * C2 * a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by rw [hpow_a]
  calc |(8 * a ^ 2 / c) * iteratedDeriv k (fun y => y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) x +
          (8 * a ^ 2) * iteratedDeriv k (fun y => y ^ 1 / (c * 1 + a * y ^ 2) ^ 2) x -
          (8 * a ^ 2 / c) * iteratedDeriv k (fun y => y ^ 1 / (c * lam + a * y ^ 2) ^ 1) x -
          (8 * a ^ 2 * lam) *
            iteratedDeriv k (fun y => y ^ 1 / (c * lam + a * y ^ 2) ^ 2) x|
      ≤ |(8 * a ^ 2 / c) * iteratedDeriv k (fun y => y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) x +
            (8 * a ^ 2) * iteratedDeriv k (fun y => y ^ 1 / (c * 1 + a * y ^ 2) ^ 2) x -
            (8 * a ^ 2 / c) * iteratedDeriv k (fun y => y ^ 1 / (c * lam + a * y ^ 2) ^ 1) x| +
          |(8 * a ^ 2 * lam) *
            iteratedDeriv k (fun y => y ^ 1 / (c * lam + a * y ^ 2) ^ 2) x| := abs_sub _ _
    _ ≤ |(8 * a ^ 2 / c) * iteratedDeriv k (fun y => y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) x +
            (8 * a ^ 2) * iteratedDeriv k (fun y => y ^ 1 / (c * 1 + a * y ^ 2) ^ 2) x| +
          |(8 * a ^ 2 / c) * iteratedDeriv k (fun y => y ^ 1 / (c * lam + a * y ^ 2) ^ 1) x| +
          |(8 * a ^ 2 * lam) *
            iteratedDeriv k (fun y => y ^ 1 / (c * lam + a * y ^ 2) ^ 2) x| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ |(8 * a ^ 2 / c) * iteratedDeriv k (fun y => y ^ 1 / (c * 1 + a * y ^ 2) ^ 1) x| +
          |(8 * a ^ 2) * iteratedDeriv k (fun y => y ^ 1 / (c * 1 + a * y ^ 2) ^ 2) x| +
          |(8 * a ^ 2 / c) * iteratedDeriv k (fun y => y ^ 1 / (c * lam + a * y ^ 2) ^ 1) x| +
          |(8 * a ^ 2 * lam) *
            iteratedDeriv k (fun y => y ^ 1 / (c * lam + a * y ^ 2) ^ 2) x| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ 10 * C1 * a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) +
          10 * C2 * a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) +
          10 * C1 * a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) +
          10 * C2 * a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) *
            (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) :=
        add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
    _ = (10 * C1 + 10 * C2 + 10 * C1 + 10 * C2) * a ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) *
          (slowReferenceU a lam x) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by ring

theorem slowReferenceV_inv_sqrt_pow_iteratedDeriv_le (k r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a lam x : ℝ), 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 →
      |iteratedDeriv k (fun y : ℝ => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ r) x| ≤
        C * (if k = 0 then 1 else a) *
          (a / slowReferenceU a lam x) ^ ((k : ℝ) / 2) := by
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    rcases k with _ | k'
    · refine ⟨1, zero_le_one, fun a lam x ha ha' hlam hlam1 => ?_⟩
      simp only [iteratedDeriv_zero, ↓reduceIte, mul_one, Nat.cast_zero, zero_div,
        Real.rpow_zero]
      have hV1 : 1 ≤ slowReferenceV a lam x := one_le_slowReferenceV ha ha' hlam hlam1
      have hsqrt1 : 1 ≤ Real.sqrt (slowReferenceV a lam x) := by
        simpa using Real.sqrt_le_sqrt hV1
      have hinv_pos : 0 ≤ (Real.sqrt (slowReferenceV a lam x))⁻¹ := by positivity
      have hinv_le : (Real.sqrt (slowReferenceV a lam x))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ hsqrt1
      rw [abs_of_nonneg (pow_nonneg hinv_pos r)]
      exact pow_le_one₀ hinv_pos hinv_le
    · have hchoose : ∀ i : ℕ, ∃ Ci : ℝ, 0 ≤ Ci ∧ (i ≤ k' →
          ∀ (a lam x : ℝ), 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 →
            ((k'.choose i : ℝ) *
              |iteratedDeriv (i + 1) (slowReferenceV a lam) x| *
              |iteratedDeriv (k' - i)
                (fun y : ℝ => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ (r + 2)) x|) ≤
              Ci * a * (a / slowReferenceU a lam x) ^ (((k' + 1 : ℕ) : ℝ) / 2)) := by
        intro i
        by_cases hik : i ≤ k'
        · obtain ⟨CV, hCV, hV⟩ := slowReferenceV_iteratedDeriv_succ_le i
          obtain ⟨CG, hCG, hG⟩ := ih (k' - i) (by omega) (r + 2)
          refine ⟨(k'.choose i : ℝ) * CV * CG, by positivity,
            fun _ a lam x ha ha' hlam hlam1 => ?_⟩
          have hU : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
          have hbV := hV a lam x ha ha' hlam hlam1
          have hbG := hG a lam x ha ha' hlam hlam1
          have h1_ge : (if k' - i = 0 then (1 : ℝ) else a) ≤ 1 := by
            split_ifs <;> linarith
          have hbG' : |iteratedDeriv (k' - i)
                (fun y : ℝ => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ (r + 2)) x| ≤
              CG * (a / slowReferenceU a lam x) ^ (((k' - i : ℕ) : ℝ) / 2) := by
            have hmul : CG * (if k' - i = 0 then (1 : ℝ) else a) ≤ CG * 1 :=
              mul_le_mul_of_nonneg_left h1_ge hCG
            rw [mul_one] at hmul
            calc |iteratedDeriv (k' - i) _ x|
                ≤ CG * (if k' - i = 0 then (1 : ℝ) else a) *
                    (a / slowReferenceU a lam x) ^ (((k' - i : ℕ) : ℝ) / 2) := hbG
              _ ≤ CG * (a / slowReferenceU a lam x) ^ (((k' - i : ℕ) : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_right hmul (by positivity)
          have hVpow : a ^ (1 + ((i + 1 : ℕ) : ℝ) / 2) *
                (slowReferenceU a lam x) ^ (-(((i + 1 : ℕ) : ℝ) / 2)) =
              a * (a / slowReferenceU a lam x) ^ (((i + 1 : ℕ) : ℝ) / 2) := by
            rw [Real.rpow_add ha, Real.rpow_one,
              Real.div_rpow ha.le hU.le, div_eq_mul_inv,
              Real.rpow_neg hU.le]
            ring
          have hbV' : |iteratedDeriv (i + 1) (slowReferenceV a lam) x| ≤
              CV * (a * (a / slowReferenceU a lam x) ^ (((i + 1 : ℕ) : ℝ) / 2)) := by
            calc |iteratedDeriv (i + 1) (slowReferenceV a lam) x|
                ≤ CV * a ^ (1 + ((i + 1 : ℕ) : ℝ) / 2) *
                    (slowReferenceU a lam x) ^ (-(((i + 1 : ℕ) : ℝ) / 2)) := hbV
              _ = CV * (a ^ (1 + ((i + 1 : ℕ) : ℝ) / 2) *
                    (slowReferenceU a lam x) ^ (-(((i + 1 : ℕ) : ℝ) / 2))) := by ring
              _ = CV * (a * (a / slowReferenceU a lam x) ^ (((i + 1 : ℕ) : ℝ) / 2)) := by
                    rw [hVpow]
          have hsum_pow : (a / slowReferenceU a lam x) ^ (((i + 1 : ℕ) : ℝ) / 2) *
                (a / slowReferenceU a lam x) ^ (((k' - i : ℕ) : ℝ) / 2) =
              (a / slowReferenceU a lam x) ^ (((k' + 1 : ℕ) : ℝ) / 2) := by
            rw [← Real.rpow_add (div_pos ha hU)]
            congr 1
            have hsub : ((k' - i : ℕ) : ℝ) = (k' : ℝ) - (i : ℝ) := by
              rw [Nat.cast_sub hik]
            rw [hsub]
            push_cast
            ring
          calc (k'.choose i : ℝ) * |iteratedDeriv (i + 1) (slowReferenceV a lam) x| *
                |iteratedDeriv (k' - i)
                  (fun y : ℝ => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ (r + 2)) x|
              ≤ (k'.choose i : ℝ) * (CV * (a * (a / slowReferenceU a lam x) ^
                    (((i + 1 : ℕ) : ℝ) / 2))) *
                  (CG * (a / slowReferenceU a lam x) ^ (((k' - i : ℕ) : ℝ) / 2)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hbV' (Nat.cast_nonneg _)) hbG'
                  (abs_nonneg _) (by positivity)
            _ = (k'.choose i : ℝ) * CV * CG * a *
                  ((a / slowReferenceU a lam x) ^ (((i + 1 : ℕ) : ℝ) / 2) *
                    (a / slowReferenceU a lam x) ^ (((k' - i : ℕ) : ℝ) / 2)) := by ring
            _ = (k'.choose i : ℝ) * CV * CG * a *
                  (a / slowReferenceU a lam x) ^ (((k' + 1 : ℕ) : ℝ) / 2) := by
                rw [hsum_pow]
        · exact ⟨0, le_rfl, fun h => absurd h hik⟩
      choose Ci hCi_nonneg hCi using hchoose
      refine ⟨((r : ℝ) / 2) * ∑ i ∈ Finset.range (k' + 1), Ci i,
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hCi_nonneg i),
        fun a lam x ha ha' hlam hlam1 => ?_⟩
      have hVpos : ∀ y : ℝ, 0 < slowReferenceV a lam y := fun y =>
        lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)
      have hV_smooth : ContDiff ℝ ∞ (slowReferenceV a lam) := contDiff_slowReferenceV ha ha' hlam
      have hsqrt_smooth : ContDiff ℝ ∞ (fun y : ℝ => Real.sqrt (slowReferenceV a lam y)) :=
        hV_smooth.sqrt (fun y => (hVpos y).ne')
      have hinv_smooth : ContDiff ℝ ∞ (fun y : ℝ => (Real.sqrt (slowReferenceV a lam y))⁻¹) :=
        hsqrt_smooth.inv (fun y => ne_of_gt (Real.sqrt_pos.mpr (hVpos y)))
      have hderiv : deriv (fun y : ℝ => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ r) =
          fun y : ℝ => (-(r : ℝ) / 2) *
            (deriv (slowReferenceV a lam) y *
              ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ (r + 2)) := by
        funext y
        have hdV : HasDerivAt (slowReferenceV a lam) (deriv (slowReferenceV a lam) y) y :=
          ((hV_smooth.differentiable (by simp)) y).hasDerivAt
        have hdsqrt : HasDerivAt (fun z => Real.sqrt (slowReferenceV a lam z))
            (deriv (slowReferenceV a lam) y / (2 * Real.sqrt (slowReferenceV a lam y))) y :=
          hdV.sqrt (hVpos y).ne'
        have hsqrt_pos : 0 < Real.sqrt (slowReferenceV a lam y) := Real.sqrt_pos.mpr (hVpos y)
        have hdinv : HasDerivAt (fun z => (Real.sqrt (slowReferenceV a lam z))⁻¹)
            (-(deriv (slowReferenceV a lam) y / (2 * Real.sqrt (slowReferenceV a lam y))) /
              (Real.sqrt (slowReferenceV a lam y)) ^ 2) y :=
          hdsqrt.inv hsqrt_pos.ne'
        have hdpow : HasDerivAt (fun z => ((Real.sqrt (slowReferenceV a lam z))⁻¹) ^ r)
            ((r : ℝ) * ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ (r - 1) *
              (-(deriv (slowReferenceV a lam) y / (2 * Real.sqrt (slowReferenceV a lam y))) /
                (Real.sqrt (slowReferenceV a lam y)) ^ 2)) y :=
          hdinv.pow r
        rw [hdpow.deriv]
        cases r with
        | zero => simp
        | succ r' =>
          push_cast
          rw [div_eq_mul_inv, div_eq_mul_inv, neg_div, neg_mul]
          calc ((r' : ℝ) + 1) * ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ r' *
                (-(deriv (slowReferenceV a lam) y * (2 * Real.sqrt (slowReferenceV a lam y))⁻¹ *
                  ((Real.sqrt (slowReferenceV a lam y)) ^ 2)⁻¹))
              = (-(((r' : ℝ) + 1) / 2)) * (deriv (slowReferenceV a lam) y *
                  (((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ r' *
                    ((Real.sqrt (slowReferenceV a lam y))⁻¹ *
                      ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ 2))) := by
                  rw [mul_inv, inv_pow]; ring
            _ = (-(((r' : ℝ) + 1) / 2)) * (deriv (slowReferenceV a lam) y *
                  ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ (r' + 1 + 2)) := by ring
      rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field]
      have hmul : iteratedDeriv k'
            (fun y => deriv (slowReferenceV a lam) y *
              ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ (r + 2)) x =
          ∑ i ∈ Finset.range (k' + 1),
            (k'.choose i : ℝ) * iteratedDeriv (i + 1) (slowReferenceV a lam) x *
              iteratedDeriv (k' - i)
                (fun y => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ (r + 2)) x := by
        have hdV_cd : ContDiffAt ℝ k' (deriv (slowReferenceV a lam)) x :=
          ((contDiff_infty_iff_deriv.mp hV_smooth).2).contDiffAt.of_le (by simp)
        have hgr_cd : ContDiffAt ℝ k'
            (fun y => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ (r + 2)) x :=
          (hinv_smooth.pow (r + 2)).contDiffAt.of_le (by simp)
        rw [show (fun y => deriv (slowReferenceV a lam) y *
              ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ (r + 2)) =
            (deriv (slowReferenceV a lam)) *
              (fun y => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ (r + 2)) from rfl]
        rw [iteratedDeriv_mul hdV_cd hgr_cd]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← iteratedDeriv_succ' (f := slowReferenceV a lam)]
      rw [hmul, abs_mul]
      have hcoef : |(-(r : ℝ) / 2)| = (r : ℝ) / 2 := by
        rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
      rw [hcoef]
      have hsum_le : |∑ i ∈ Finset.range (k' + 1),
            (k'.choose i : ℝ) * iteratedDeriv (i + 1) (slowReferenceV a lam) x *
              iteratedDeriv (k' - i)
                (fun y => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ (r + 2)) x| ≤
          (∑ i ∈ Finset.range (k' + 1), Ci i) * a *
            (a / slowReferenceU a lam x) ^ (((k' + 1 : ℕ) : ℝ) / 2) := by
        calc |∑ i ∈ Finset.range (k' + 1), _|
            ≤ ∑ i ∈ Finset.range (k' + 1),
                |(k'.choose i : ℝ) * iteratedDeriv (i + 1) (slowReferenceV a lam) x *
                  iteratedDeriv (k' - i)
                    (fun y => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ (r + 2)) x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ Finset.range (k' + 1),
                (k'.choose i : ℝ) * |iteratedDeriv (i + 1) (slowReferenceV a lam) x| *
                  |iteratedDeriv (k' - i)
                    (fun y => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ (r + 2)) x| := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ ∑ i ∈ Finset.range (k' + 1),
                Ci i * a * (a / slowReferenceU a lam x) ^ (((k' + 1 : ℕ) : ℝ) / 2) := by
              refine Finset.sum_le_sum fun i hi => ?_
              exact hCi i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) a lam x ha ha' hlam hlam1
          _ = (∑ i ∈ Finset.range (k' + 1), Ci i) * a *
                (a / slowReferenceU a lam x) ^ (((k' + 1 : ℕ) : ℝ) / 2) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
      calc ((r : ℝ) / 2) * |∑ i ∈ Finset.range (k' + 1), _|
          ≤ ((r : ℝ) / 2) * ((∑ i ∈ Finset.range (k' + 1), Ci i) * a *
              (a / slowReferenceU a lam x) ^ (((k' + 1 : ℕ) : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((r : ℝ) / 2 * ∑ i ∈ Finset.range (k' + 1), Ci i) *
              (if k' + 1 = 0 then 1 else a) *
              (a / slowReferenceU a lam x) ^ (((k' + 1 : ℕ) : ℝ) / 2) := by
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            ring

/-- Uniform weighted derivative control on `ℝ` in the parameters `(a, lam)` of
`lem:slow-reference`. -/
def HasSlowWeightFam (w : ℝ) (M0 : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ (a lam : ℝ), 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 → ContDiff ℝ ∞ (φ a lam)) ∧
  (∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ (a lam x : ℝ),
    0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 →
      |iteratedDeriv j (φ a lam) x| ≤
        Cj * M0 a lam * (slowReferenceU a lam x) ^ (-w / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2))

lemma HasSlowWeightFam.contDiff {w : ℝ} {M0 : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (h : HasSlowWeightFam w M0 φ) {a lam : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ContDiff ℝ ∞ (φ a lam) :=
  h.1 a lam ha ha' hlam hlam1

lemma HasSlowWeightFam.add {w : ℝ} {M0 : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ → ℝ → ℝ}
    (hφ : HasSlowWeightFam w M0 φ) (hψ : HasSlowWeightFam w M0 ψ) :
    HasSlowWeightFam w M0 (fun a lam x => φ a lam x + ψ a lam x) := by
  refine ⟨fun a lam ha ha' hlam hlam1 =>
    (hφ.contDiff ha ha' hlam hlam1).add (hψ.contDiff ha ha' hlam hlam1), fun j => ?_⟩
  obtain ⟨C1, hC1, h1⟩ := hφ.2 j
  obtain ⟨C2, hC2, h2⟩ := hψ.2 j
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun a lam x ha ha' hlam hlam1 => ?_⟩
  have hc1 : ContDiffAt ℝ j (φ a lam) x :=
    (hφ.contDiff ha ha' hlam hlam1).contDiffAt.of_le (by simp)
  have hc2 : ContDiffAt ℝ j (ψ a lam) x :=
    (hψ.contDiff ha ha' hlam hlam1).contDiffAt.of_le (by simp)
  dsimp only
  rw [show (fun x => φ a lam x + ψ a lam x) = φ a lam + ψ a lam from rfl,
    iteratedDeriv_add hc1 hc2]
  have hb1 := h1 a lam x ha ha' hlam hlam1
  have hb2 := h2 a lam x ha ha' hlam hlam1
  calc |iteratedDeriv j (φ a lam) x + iteratedDeriv j (ψ a lam) x|
      ≤ |iteratedDeriv j (φ a lam) x| + |iteratedDeriv j (ψ a lam) x| := abs_add_le _ _
    _ ≤ C1 * M0 a lam * (slowReferenceU a lam x) ^ (-w / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) +
        C2 * M0 a lam * (slowReferenceU a lam x) ^ (-w / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := add_le_add hb1 hb2
    _ = (C1 + C2) * M0 a lam * (slowReferenceU a lam x) ^ (-w / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by ring

lemma HasSlowWeightFam.sub {w : ℝ} {M0 : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ → ℝ → ℝ}
    (hφ : HasSlowWeightFam w M0 φ) (hψ : HasSlowWeightFam w M0 ψ) :
    HasSlowWeightFam w M0 (fun a lam x => φ a lam x - ψ a lam x) := by
  refine ⟨fun a lam ha ha' hlam hlam1 =>
    (hφ.contDiff ha ha' hlam hlam1).sub (hψ.contDiff ha ha' hlam hlam1), fun j => ?_⟩
  obtain ⟨C1, hC1, h1⟩ := hφ.2 j
  obtain ⟨C2, hC2, h2⟩ := hψ.2 j
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun a lam x ha ha' hlam hlam1 => ?_⟩
  have hc1 : ContDiffAt ℝ j (φ a lam) x :=
    (hφ.contDiff ha ha' hlam hlam1).contDiffAt.of_le (by simp)
  have hc2 : ContDiffAt ℝ j (ψ a lam) x :=
    (hψ.contDiff ha ha' hlam hlam1).contDiffAt.of_le (by simp)
  dsimp only
  rw [show (fun x => φ a lam x - ψ a lam x) = φ a lam - ψ a lam from rfl,
    iteratedDeriv_sub hc1 hc2]
  have hb1 := h1 a lam x ha ha' hlam hlam1
  have hb2 := h2 a lam x ha ha' hlam hlam1
  calc |iteratedDeriv j (φ a lam) x - iteratedDeriv j (ψ a lam) x|
      ≤ |iteratedDeriv j (φ a lam) x| + |iteratedDeriv j (ψ a lam) x| := abs_sub _ _
    _ ≤ C1 * M0 a lam * (slowReferenceU a lam x) ^ (-w / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) +
        C2 * M0 a lam * (slowReferenceU a lam x) ^ (-w / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := add_le_add hb1 hb2
    _ = (C1 + C2) * M0 a lam * (slowReferenceU a lam x) ^ (-w / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by ring

lemma HasSlowWeightFam.const_mul {w : ℝ} {M0 : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (c : ℝ) (hφ : HasSlowWeightFam w M0 φ) :
    HasSlowWeightFam w M0 (fun a lam x => c * φ a lam x) := by
  refine ⟨fun a lam ha ha' hlam hlam1 =>
    contDiff_const.mul (hφ.contDiff ha ha' hlam hlam1), fun j => ?_⟩
  obtain ⟨C1, hC1, h1⟩ := hφ.2 j
  refine ⟨|c| * C1, mul_nonneg (abs_nonneg c) hC1, fun a lam x ha ha' hlam hlam1 => ?_⟩
  rw [iteratedDeriv_const_mul_field, abs_mul]
  calc |c| * |iteratedDeriv j (φ a lam) x|
      ≤ |c| * (C1 * M0 a lam * (slowReferenceU a lam x) ^ (-w / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (h1 a lam x ha ha' hlam hlam1) (abs_nonneg c)
    _ = |c| * C1 * M0 a lam * (slowReferenceU a lam x) ^ (-w / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by ring

lemma HasSlowWeightFam.mono_M0 {w : ℝ} {M0 M1 : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : HasSlowWeightFam w M0 φ)
    (hle : ∀ a lam, 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 → M0 a lam ≤ M1 a lam) :
    HasSlowWeightFam w M1 φ := by
  refine ⟨hφ.1, fun j => ?_⟩
  obtain ⟨Cj, hCj, h⟩ := hφ.2 j
  refine ⟨Cj, hCj, fun a lam x ha ha' hlam hlam1 => ?_⟩
  have hU : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
  calc |iteratedDeriv j (φ a lam) x|
      ≤ Cj * M0 a lam * (slowReferenceU a lam x) ^ (-w / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := h a lam x ha ha' hlam hlam1
    _ ≤ Cj * M1 a lam * (slowReferenceU a lam x) ^ (-w / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by
        gcongr
        exact hle a lam ha ha' hlam hlam1

lemma HasSlowWeightFam.mul {w₁ w₂ : ℝ} {M₁ M₂ : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ → ℝ → ℝ}
    (hφ : HasSlowWeightFam w₁ M₁ φ) (hψ : HasSlowWeightFam w₂ M₂ ψ) :
    HasSlowWeightFam (w₁ + w₂) (fun a lam => M₁ a lam * M₂ a lam)
      (fun a lam x => φ a lam x * ψ a lam x) := by
  refine ⟨fun a lam ha ha' hlam hlam1 =>
    (hφ.contDiff ha ha' hlam hlam1).mul (hψ.contDiff ha ha' hlam hlam1), fun j => ?_⟩
  have hchoose : ∀ i : ℕ, ∃ Ci : ℝ, 0 ≤ Ci ∧ (i ≤ j →
      ∀ (a lam x : ℝ), 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 →
        (j.choose i : ℝ) * |iteratedDeriv i (φ a lam) x| *
            |iteratedDeriv (j - i) (ψ a lam) x| ≤
          Ci * (M₁ a lam * M₂ a lam) * (slowReferenceU a lam x) ^ (-(w₁ + w₂) / 2) *
            (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2)) := by
    intro i
    by_cases hij : i ≤ j
    · obtain ⟨C1, hC1, h1⟩ := hφ.2 i
      obtain ⟨C2, hC2, h2⟩ := hψ.2 (j - i)
      refine ⟨(j.choose i : ℝ) * C1 * C2, by positivity,
        fun _ a lam x ha ha' hlam hlam1 => ?_⟩
      have hU : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
      have hb1 := h1 a lam x ha ha' hlam hlam1
      have hb2 := h2 a lam x ha ha' hlam hlam1
      have hUw : (slowReferenceU a lam x) ^ (-w₁ / 2) *
            (slowReferenceU a lam x) ^ (-w₂ / 2) =
          (slowReferenceU a lam x) ^ (-(w₁ + w₂) / 2) := by
        rw [← Real.rpow_add hU]
        congr 1; ring
      have hUpow : (a / slowReferenceU a lam x) ^ ((i : ℝ) / 2) *
            (a / slowReferenceU a lam x) ^ (((j - i : ℕ) : ℝ) / 2) =
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by
        rw [← Real.rpow_add (div_pos ha hU)]
        congr 1
        rw [Nat.cast_sub hij]
        ring
      calc (j.choose i : ℝ) * |iteratedDeriv i (φ a lam) x| *
            |iteratedDeriv (j - i) (ψ a lam) x|
          ≤ (j.choose i : ℝ) * (C1 * M₁ a lam * (slowReferenceU a lam x) ^ (-w₁ / 2) *
              (a / slowReferenceU a lam x) ^ ((i : ℝ) / 2)) *
            (C2 * M₂ a lam * (slowReferenceU a lam x) ^ (-w₂ / 2) *
              (a / slowReferenceU a lam x) ^ (((j - i : ℕ) : ℝ) / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)) hb2
              (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (le_trans (abs_nonneg _) hb1))
        _ = (j.choose i : ℝ) * C1 * C2 * (M₁ a lam * M₂ a lam) *
              ((slowReferenceU a lam x) ^ (-w₁ / 2) * (slowReferenceU a lam x) ^ (-w₂ / 2)) *
              ((a / slowReferenceU a lam x) ^ ((i : ℝ) / 2) *
                (a / slowReferenceU a lam x) ^ (((j - i : ℕ) : ℝ) / 2)) := by ring
        _ = (j.choose i : ℝ) * C1 * C2 * (M₁ a lam * M₂ a lam) *
              (slowReferenceU a lam x) ^ (-(w₁ + w₂) / 2) *
              (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by
            rw [hUw, hUpow]
    · exact ⟨0, le_rfl, fun h => absurd h hij⟩
  choose Ci hCi_nonneg hCi using hchoose
  refine ⟨∑ i ∈ Finset.range (j + 1), Ci i,
    Finset.sum_nonneg fun i _ => hCi_nonneg i, fun a lam x ha ha' hlam hlam1 => ?_⟩
  have h1 : ContDiffAt ℝ j (φ a lam) x :=
    (hφ.contDiff ha ha' hlam hlam1).contDiffAt.of_le (by simp)
  have h2 : ContDiffAt ℝ j (ψ a lam) x :=
    (hψ.contDiff ha ha' hlam hlam1).contDiffAt.of_le (by simp)
  dsimp only
  rw [show (fun y => φ a lam y * ψ a lam y) = φ a lam * ψ a lam from rfl,
    iteratedDeriv_mul h1 h2]
  calc |∑ i ∈ Finset.range (j + 1),
          j.choose i * iteratedDeriv i (φ a lam) x * iteratedDeriv (j - i) (ψ a lam) x|
      ≤ ∑ i ∈ Finset.range (j + 1),
          |j.choose i * iteratedDeriv i (φ a lam) x * iteratedDeriv (j - i) (ψ a lam) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * |iteratedDeriv i (φ a lam) x| *
            |iteratedDeriv (j - i) (ψ a lam) x| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ i ∈ Finset.range (j + 1),
          Ci i * (M₁ a lam * M₂ a lam) * (slowReferenceU a lam x) ^ (-(w₁ + w₂) / 2) *
            (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact hCi i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) a lam x ha ha' hlam hlam1
    _ = (∑ i ∈ Finset.range (j + 1), Ci i) * (M₁ a lam * M₂ a lam) *
          (slowReferenceU a lam x) ^ (-(w₁ + w₂) / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]

lemma HasSlowWeightFam.deriv {w : ℝ} {M0 : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : HasSlowWeightFam w M0 φ) :
    HasSlowWeightFam (w + 1) (fun a lam => Real.sqrt a * M0 a lam)
      (fun a lam x => deriv (φ a lam) x) := by
  refine ⟨fun a lam ha ha' hlam hlam1 =>
    ((contDiff_infty_iff_deriv.mp (hφ.contDiff ha ha' hlam hlam1)).2), fun j => ?_⟩
  obtain ⟨Cj, hCj, hj⟩ := hφ.2 (j + 1)
  refine ⟨Cj, hCj, fun a lam x ha ha' hlam hlam1 => ?_⟩
  have hU : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
  dsimp only
  rw [← iteratedDeriv_succ']
  have hb := hj a lam x ha ha' hlam hlam1
  have hsplit : (slowReferenceU a lam x) ^ (-w / 2) *
        (a / slowReferenceU a lam x) ^ (((j + 1 : ℕ) : ℝ) / 2) =
      Real.sqrt a * (slowReferenceU a lam x) ^ (-(w + 1) / 2) *
        (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by
    have hhalf : (a / slowReferenceU a lam x) ^ (1 / 2 : ℝ) =
        a ^ (1 / 2 : ℝ) * (slowReferenceU a lam x) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow ha.le hU.le, div_eq_mul_inv, ← Real.rpow_neg hU.le]
    have hUw : (slowReferenceU a lam x) ^ (-w / 2) * (slowReferenceU a lam x) ^ (-(1 / 2 : ℝ)) =
        (slowReferenceU a lam x) ^ (-(w + 1) / 2) := by
      rw [← Real.rpow_add hU]
      congr 1; ring
    rw [Real.sqrt_eq_rpow,
      show (((j + 1 : ℕ) : ℝ) / 2) = (j : ℝ) / 2 + 1 / 2 by push_cast; ring,
      Real.rpow_add (div_pos ha hU), hhalf]
    calc (slowReferenceU a lam x) ^ (-w / 2) *
          ((a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) *
            (a ^ (1 / 2 : ℝ) * (slowReferenceU a lam x) ^ (-(1 / 2 : ℝ))))
        = a ^ (1 / 2 : ℝ) * ((slowReferenceU a lam x) ^ (-w / 2) *
            (slowReferenceU a lam x) ^ (-(1 / 2 : ℝ))) *
            (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by ring
      _ = a ^ (1 / 2 : ℝ) * (slowReferenceU a lam x) ^ (-(w + 1) / 2) *
            (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by rw [hUw]
  rw [mul_assoc (Cj * M0 a lam), hsplit] at hb
  calc |iteratedDeriv (j + 1) (φ a lam) x|
      ≤ Cj * M0 a lam * (Real.sqrt a * (slowReferenceU a lam x) ^ (-(w + 1) / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2)) := hb
    _ = Cj * (Real.sqrt a * M0 a lam) * (slowReferenceU a lam x) ^ (-(w + 1) / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by ring

lemma slowWeightFam_V_inv_sqrt_pow (r : ℕ) :
    HasSlowWeightFam 0 (fun _ _ => 1)
      (fun a lam x => ((Real.sqrt (slowReferenceV a lam x))⁻¹) ^ r) := by
  refine ⟨fun a lam ha ha' hlam hlam1 => ?_, fun j => ?_⟩
  · have hVpos : ∀ x, 0 < slowReferenceV a lam x := fun x =>
      lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)
    exact ((contDiff_slowReferenceV ha ha' hlam).sqrt (fun x => (hVpos x).ne')).inv
      (fun x => ne_of_gt (Real.sqrt_pos.mpr (hVpos x))) |>.pow r
  · obtain ⟨C, hC, h⟩ := slowReferenceV_inv_sqrt_pow_iteratedDeriv_le j r
    refine ⟨C, hC, fun a lam x ha ha' hlam hlam1 => ?_⟩
    have hU : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
    have hb := h a lam x ha ha' hlam hlam1
    have hif : (if j = 0 then (1 : ℝ) else a) ≤ 1 := by split_ifs <;> linarith
    have hmul : C * (if j = 0 then (1 : ℝ) else a) ≤ C * 1 :=
      mul_le_mul_of_nonneg_left hif hC
    rw [mul_one] at hmul
    have hrpow : 0 ≤ (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg ha.le hU.le) _
    dsimp only
    calc |iteratedDeriv j (fun y => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ r) x|
        ≤ C * (if j = 0 then (1 : ℝ) else a) *
            (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := hb
      _ ≤ C * (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hmul hrpow
      _ = C * 1 * (slowReferenceU a lam x) ^ (-(0 : ℝ) / 2) *
            (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by simp

lemma slowWeightFam_V_inv_sqrt :
    HasSlowWeightFam 0 (fun _ _ => 1)
      (fun a lam x => (Real.sqrt (slowReferenceV a lam x))⁻¹) := by
  simpa using slowWeightFam_V_inv_sqrt_pow 1

lemma slowWeightFam_V_inv :
    HasSlowWeightFam 0 (fun _ _ => 1)
      (fun a lam x => (slowReferenceV a lam x)⁻¹) := by
  refine ⟨fun a lam ha ha' hlam hlam1 => ?_, fun j => ?_⟩
  · exact (contDiff_slowReferenceV ha ha' hlam).inv fun x =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1))
  · obtain ⟨C, hC, h⟩ := (slowWeightFam_V_inv_sqrt_pow 2).2 j
    refine ⟨C, hC, fun a lam x ha ha' hlam hlam1 => ?_⟩
    have hfun : (fun y => (slowReferenceV a lam y)⁻¹) =
        fun y => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ 2 := by
      funext y
      have hVpos : 0 ≤ slowReferenceV a lam y :=
        le_trans zero_le_one (one_le_slowReferenceV ha ha' hlam hlam1)
      rw [inv_pow, Real.sq_sqrt hVpos]
    dsimp only
    rw [hfun]
    exact h a lam x ha ha' hlam hlam1

lemma slowWeightFam_one_sub_V_inv :
    HasSlowWeightFam 0 (fun a lam => a * (1 + |Real.log lam|))
      (fun a lam x => 1 - (slowReferenceV a lam x)⁻¹) := by
  refine ⟨fun a lam ha ha' hlam hlam1 => ?_, fun j => ?_⟩
  · exact contDiff_const.sub ((slowWeightFam_V_inv.contDiff ha ha' hlam hlam1))
  · rcases j with _ | j'
    · refine ⟨5, by norm_num, fun a lam x ha ha' hlam hlam1 => ?_⟩
      simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
      have hV1 : 1 ≤ slowReferenceV a lam x := one_le_slowReferenceV ha ha' hlam hlam1
      have hVle : slowReferenceV a lam x ≤ 1 + 5 * a * Real.log (1 / lam) :=
        slowReferenceV_le ha ha' hlam hlam1
      have hlog : Real.log (1 / lam) = |Real.log lam| := by
        rw [one_div, Real.log_inv]
        have hle : Real.log lam ≤ 0 := Real.log_nonpos hlam.le hlam1
        rw [abs_of_nonpos hle]
      have h0 : 0 ≤ 1 - (slowReferenceV a lam x)⁻¹ := by
        rw [sub_nonneg]
        exact inv_le_one_of_one_le₀ hV1
      have hdiff : 1 - (slowReferenceV a lam x)⁻¹ ≤ slowReferenceV a lam x - 1 := by
        have hVpos : 0 < slowReferenceV a lam x := lt_of_lt_of_le zero_lt_one hV1
        have hinv_le : (slowReferenceV a lam x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV1
        nlinarith [mul_inv_cancel₀ hVpos.ne']
      rw [abs_of_nonneg h0]
      calc 1 - (slowReferenceV a lam x)⁻¹ ≤ slowReferenceV a lam x - 1 := hdiff
        _ ≤ 5 * a * Real.log (1 / lam) := by linarith
        _ = 5 * a * |Real.log lam| := by rw [hlog]
        _ ≤ 5 * (a * (1 + |Real.log lam|)) := by nlinarith [abs_nonneg (Real.log lam)]
    · obtain ⟨C, hC, h⟩ := slowReferenceV_inv_sqrt_pow_iteratedDeriv_le (j' + 1) 2
      refine ⟨C, hC, fun a lam x ha ha' hlam hlam1 => ?_⟩
      have hfun : (fun y => 1 - (slowReferenceV a lam y)⁻¹) =
          fun y => 1 - ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ 2 := by
        funext y
        have hVpos : 0 ≤ slowReferenceV a lam y :=
          le_trans zero_le_one (one_le_slowReferenceV ha ha' hlam hlam1)
        rw [inv_pow, Real.sq_sqrt hVpos]
      have hcd : ContDiffAt ℝ (j' + 1)
          (fun y => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ 2) x :=
        ((slowWeightFam_V_inv_sqrt_pow 2).contDiff ha ha' hlam hlam1).contDiffAt.of_le (by simp)
      dsimp only
      rw [hfun, show (fun y => 1 - ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ 2) =
          (fun _ => (1 : ℝ)) - (fun y => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ 2) from rfl,
        iteratedDeriv_sub contDiffAt_const hcd,
        iteratedDeriv_const,
        ite_eq_right_iff.mpr (fun h => absurd h (Nat.add_one_ne_zero j')),
        zero_sub, abs_neg]
      have hUpos : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
      have hb := h a lam x ha ha' hlam hlam1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hb
      have hlog_ge : a ≤ a * (1 + |Real.log lam|) := by
        nlinarith [abs_nonneg (Real.log lam)]
      calc |iteratedDeriv (j' + 1) (fun y => ((Real.sqrt (slowReferenceV a lam y))⁻¹) ^ 2) x|
          ≤ C * a * (a / slowReferenceU a lam x) ^ (((j' + 1 : ℕ) : ℝ) / 2) := hb
        _ ≤ C * (a * (1 + |Real.log lam|)) * (slowReferenceU a lam x) ^ (-(0 : ℝ) / 2) *
              (a / slowReferenceU a lam x) ^ (((j' + 1 : ℕ) : ℝ) / 2) := by
            simp only [neg_zero, zero_div, Real.rpow_zero, mul_one]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_ge hC)
              (Real.rpow_nonneg (div_nonneg ha.le hUpos.le) _)

lemma slowWeightFam_U_inv :
    HasSlowWeightFam 2 (fun _ _ => 1) (fun a lam x => (slowReferenceU a lam x)⁻¹) := by
  refine ⟨fun a lam ha ha' hlam _ => (contDiff_slowReferenceU a lam).inv fun x =>
    (slowReferenceU_pos ha ha' hlam).ne', fun j => ?_⟩
  obtain ⟨C, hC, h⟩ := iteratedDeriv_poly_div_slowU_le j 0 1
  refine ⟨C, hC, fun a lam x ha ha' hlam _ => ?_⟩
  set c : ℝ := 1 - 2 * a
  have hc : 0 < c := by dsimp [c]; linarith
  have hU : slowReferenceU a lam x = c * lam + a * x ^ 2 := by unfold slowReferenceU; ring
  have hUpos : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
  have hfun : (fun y => (slowReferenceU a lam y)⁻¹) =
      fun y => y ^ 0 / (c * lam + a * y ^ 2) ^ 1 := by
    funext y
    have hy : slowReferenceU a lam y = c * lam + a * y ^ 2 := by unfold slowReferenceU; ring
    simp [hy]
  dsimp only
  rw [hfun]
  have hb := h a lam c x ha hlam hc
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, mul_one, zero_sub] at hb
  rw [← hU] at hb
  have hpow : a ^ ((j : ℝ) / 2) * (slowReferenceU a lam x) ^ ((-2 - (j : ℝ)) / 2) =
      (slowReferenceU a lam x) ^ (-(2 : ℝ) / 2) *
        (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by
    rw [Real.div_rpow ha.le hUpos.le, div_eq_mul_inv (a ^ ((j : ℝ) / 2)), ← Real.rpow_neg hUpos.le]
    have hUw : (slowReferenceU a lam x) ^ (-(2 : ℝ) / 2) *
          (slowReferenceU a lam x) ^ (-((j : ℝ) / 2)) =
        (slowReferenceU a lam x) ^ ((-2 - (j : ℝ)) / 2) := by
      rw [← Real.rpow_add hUpos]
      congr 1; ring
    rw [← hUw]
    ring
  rw [mul_assoc C, hpow] at hb
  simpa only [mul_assoc, mul_one] using hb

lemma slowWeightFam_U_deriv :
    HasSlowWeightFam (-1) (fun a _ => Real.sqrt a)
      (fun a lam x => deriv (slowReferenceU a lam) x) := by
  refine ⟨fun a lam _ _ _ _ =>
    (contDiff_infty_iff_deriv.mp (contDiff_slowReferenceU a lam)).2, fun j => ?_⟩
  have hfun : ∀ a lam, deriv (slowReferenceU a lam) = fun x : ℝ => 2 * a * x :=
    fun a lam => funext (deriv_slowReferenceU a lam)
  rcases j with _ | _ | j'
  · refine ⟨2, by norm_num, fun a lam x ha ha' hlam _ => ?_⟩
    dsimp only
    rw [hfun, iteratedDeriv_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one,
      neg_neg, show (1 : ℝ) / 2 = 1 / 2 from rfl]
    have hU : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
    have hax : a * x ^ 2 ≤ slowReferenceU a lam x := slowReferenceU_ge_a_sq ha ha' hlam.le x
    have hx_le : a * |x| ≤ Real.sqrt a * (slowReferenceU a lam x) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc a * |x| = Real.sqrt a * Real.sqrt (a * x ^ 2) := by
            rw [Real.sqrt_mul ha.le, Real.sqrt_sq_eq_abs]
            rw [← mul_assoc, Real.mul_self_sqrt ha.le]
        _ ≤ Real.sqrt a * Real.sqrt (slowReferenceU a lam x) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hax) (Real.sqrt_nonneg a)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ha]
    nlinarith
  · refine ⟨2, by norm_num, fun a lam x ha ha' hlam _ => ?_⟩
    dsimp only
    rw [hfun, iteratedDeriv_one, deriv_const_mul_id]
    have hU : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
    rw [abs_of_pos (by positivity : 0 < 2 * a), neg_neg]
    have hpow : Real.sqrt a * (slowReferenceU a lam x) ^ (1 / 2 : ℝ) *
          (a / slowReferenceU a lam x) ^ (((1 : ℕ) : ℝ) / 2) = a := by
      simp only [Nat.cast_one]
      rw [Real.sqrt_eq_rpow, Real.div_rpow ha.le hU.le, div_eq_mul_inv (a ^ (1 / 2 : ℝ)),
        ← Real.rpow_neg hU.le]
      have h1 : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
        rw [← Real.rpow_add ha]; norm_num
      have h2 : (slowReferenceU a lam x) ^ (1 / 2 : ℝ) *
          (slowReferenceU a lam x) ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hU]; norm_num
      calc a ^ (1 / 2 : ℝ) * (slowReferenceU a lam x) ^ (1 / 2 : ℝ) *
            (a ^ (1 / 2 : ℝ) * (slowReferenceU a lam x) ^ (-(1 / 2 : ℝ)))
          = (a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ)) *
              ((slowReferenceU a lam x) ^ (1 / 2 : ℝ) *
                (slowReferenceU a lam x) ^ (-(1 / 2 : ℝ))) := by ring
        _ = a * 1 := by rw [h1, h2]
        _ = a := mul_one a
    calc 2 * a = 2 * (Real.sqrt a * (slowReferenceU a lam x) ^ (1 / 2 : ℝ) *
          (a / slowReferenceU a lam x) ^ (((1 : ℕ) : ℝ) / 2)) := by rw [hpow]
      _ ≤ 2 * Real.sqrt a * (slowReferenceU a lam x) ^ (1 / 2 : ℝ) *
          (a / slowReferenceU a lam x) ^ (((0 + 1 : ℕ) : ℝ) / 2) := by
          rw [show ((0 + 1 : ℕ) : ℝ) = (1 : ℕ) by norm_num]
          exact le_of_eq (by ring)
  · refine ⟨0, le_rfl, fun a lam x ha _ hlam _ => ?_⟩
    dsimp only
    rw [hfun]
    have hd2 : iteratedDeriv (j' + 2) (fun y : ℝ => 2 * a * y) x = 0 := by
      rw [show j' + 2 = (j' + 1) + 1 by omega, iteratedDeriv_succ']
      rw [show deriv (fun y : ℝ => 2 * a * y) = fun _ : ℝ => 2 * a from
        funext fun y => deriv_const_mul_id (2 * a)]
      rw [iteratedDeriv_const,
        ite_eq_right_iff.mpr (fun h => absurd h (Nat.add_one_ne_zero j'))]
    rw [hd2, abs_zero]
    simp

lemma slowWeightFam_V_deriv :
    HasSlowWeightFam 1 (fun a _ => a * Real.sqrt a)
      (fun a lam x => deriv (slowReferenceV a lam) x) := by
  refine ⟨fun a lam ha ha' hlam _ =>
    (contDiff_infty_iff_deriv.mp (contDiff_slowReferenceV ha ha' hlam)).2, fun j => ?_⟩
  obtain ⟨C, hC, h⟩ := slowReferenceV_iteratedDeriv_succ_le j
  refine ⟨C, hC, fun a lam x ha ha' hlam hlam1 => ?_⟩
  have hU : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
  dsimp only
  rw [← iteratedDeriv_succ']
  have hb := h a lam x ha ha' hlam hlam1
  have hsplit : a ^ (1 + ((j + 1 : ℕ) : ℝ) / 2) *
        (slowReferenceU a lam x) ^ (-(((j + 1 : ℕ) : ℝ) / 2)) =
      (a * Real.sqrt a) * (slowReferenceU a lam x) ^ (-(1 : ℝ) / 2) *
        (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by
    have hhalf : (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) =
        a ^ ((j : ℝ) / 2) * (slowReferenceU a lam x) ^ (-((j : ℝ) / 2)) := by
      rw [Real.div_rpow ha.le hU.le, div_eq_mul_inv, ← Real.rpow_neg hU.le]
    rw [Real.sqrt_eq_rpow,
      show 1 + ((j + 1 : ℕ) : ℝ) / 2 = (1 + 1 / 2 : ℝ) + (j : ℝ) / 2 by push_cast; ring,
      Real.rpow_add ha, Real.rpow_add ha, Real.rpow_one,
      show -(((j + 1 : ℕ) : ℝ) / 2) = -(1 : ℝ) / 2 + -((j : ℝ) / 2) by push_cast; ring,
      Real.rpow_add hU, hhalf]
    ring
  rw [mul_assoc C, hsplit] at hb
  simpa only [mul_assoc] using hb

lemma slowWeightFam_connectionH :
    HasSlowWeightFam 1 (fun _ _ => 1)
      (fun a lam x => deriv (slowReferenceU a lam) x /
        (2 * slowReferenceU a lam x * Real.sqrt (slowReferenceV a lam x))) := by
  have h0 :=
    ((slowWeightFam_U_deriv.mul slowWeightFam_U_inv).mul slowWeightFam_V_inv_sqrt).const_mul
      (1 / 2 : ℝ)
  have h1 := h0.mono_M0 (M1 := fun _ _ => 1) fun a lam ha ha' _ _ => by
    have hsq : Real.sqrt a ≤ 1 := by
      have : a ≤ 1 := by linarith
      simpa using Real.sqrt_le_sqrt this
    calc Real.sqrt a * 1 * 1 = Real.sqrt a := by ring
      _ ≤ 1 := hsq
  have heq : (fun a lam x => (1 / 2 : ℝ) *
        (deriv (slowReferenceU a lam) x * (slowReferenceU a lam x)⁻¹ *
          (Real.sqrt (slowReferenceV a lam x))⁻¹)) =
      (fun a lam x => deriv (slowReferenceU a lam) x /
        (2 * slowReferenceU a lam x * Real.sqrt (slowReferenceV a lam x))) := by
    funext a lam x; ring
  rw [← heq]
  simpa only [show ((-1 : ℝ) + 2 + 0) = (1 : ℝ) by norm_num] using h1

lemma slowWeightFam_KS :
    HasSlowWeightFam 2 (fun _ _ => 1)
      (fun a lam x => 1 / (2 * slowReferenceU a lam x) -
        (a * x) ^ 2 / ((slowReferenceU a lam x) ^ 2 * slowReferenceV a lam x)) := by
  have hterm1 : HasSlowWeightFam 2 (fun _ _ => 1)
      (fun a lam x => (1 / 2 : ℝ) * (slowReferenceU a lam x)⁻¹) :=
    slowWeightFam_U_inv.const_mul (1 / 2 : ℝ)
  have hUx := (slowWeightFam_U_deriv.mul slowWeightFam_U_inv).const_mul (1 / 2 : ℝ)
  have hterm2 := ((hUx.mul hUx).mul slowWeightFam_V_inv).mono_M0 (M1 := fun _ _ => 1)
    fun a lam ha ha' _ _ => by
      have hsq : Real.sqrt a * 1 * (Real.sqrt a * 1) * 1 = a := by
        calc Real.sqrt a * 1 * (Real.sqrt a * 1) * 1
            = Real.sqrt a * Real.sqrt a := by ring
          _ = a := Real.mul_self_sqrt ha.le
      rw [hsq]
      linarith
  have heq : (fun a lam x => (1 / 2 : ℝ) * (slowReferenceU a lam x)⁻¹ -
        (((1 / 2 : ℝ) * (deriv (slowReferenceU a lam) x * (slowReferenceU a lam x)⁻¹)) *
          ((1 / 2 : ℝ) * (deriv (slowReferenceU a lam) x * (slowReferenceU a lam x)⁻¹)) *
          (slowReferenceV a lam x)⁻¹)) =
      (fun a lam x => 1 / (2 * slowReferenceU a lam x) -
        (a * x) ^ 2 / ((slowReferenceU a lam x) ^ 2 * slowReferenceV a lam x)) := by
    funext a lam x
    rw [deriv_slowReferenceU]
    ring
  rw [← heq]
  exact hterm1.sub
    (by simpa only [show ((-1 : ℝ) + 2 + (-1 + 2) + 0) = (2 : ℝ) by norm_num] using hterm2)

lemma slowWeightFam_c_lam_div_U_sq :
    HasSlowWeightFam 2 (fun _ _ => 1)
      (fun a lam x => (1 - 2 * a) * lam / (slowReferenceU a lam x) ^ 2) := by
  refine ⟨fun a lam ha ha' hlam _ => (contDiff_const.div
    ((contDiff_slowReferenceU a lam).pow 2) fun x =>
      pow_ne_zero 2 (slowReferenceU_pos ha ha' hlam).ne'), fun j => ?_⟩
  obtain ⟨C, hC, h⟩ := iteratedDeriv_poly_div_slowU_le j 0 2
  refine ⟨C, hC, fun a lam x ha ha' hlam _ => ?_⟩
  set c : ℝ := 1 - 2 * a
  have hc : 0 < c := by dsimp [c]; linarith
  have hUpos : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
  have hU_ge : c * lam ≤ slowReferenceU a lam x := slowReferenceU_ge ha ha' x
  have hU_eq : slowReferenceU a lam x = c * lam + a * x ^ 2 := by unfold slowReferenceU; ring
  have hfun : (fun y : ℝ => c * lam / (slowReferenceU a lam y) ^ 2) =
      fun y => (c * lam) * (y ^ 0 / (c * lam + a * y ^ 2) ^ 2) := by
    funext y
    have hy : slowReferenceU a lam y = c * lam + a * y ^ 2 := by unfold slowReferenceU; ring
    rw [hy, pow_zero, one_div, div_eq_mul_inv]
  dsimp only
  rw [hfun, iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c * lam)]
  have hb := h a lam c x ha hlam hc
  simp only [Nat.cast_zero, sub_zero, Nat.cast_ofNat, zero_sub] at hb
  have hexp : (-(2 * (2 : ℝ)) - (j : ℝ)) / 2 = (-4 - (j : ℝ)) / 2 := by ring
  rw [← hU_eq, hexp] at hb
  have hpow : (c * lam) * (slowReferenceU a lam x) ^ ((-4 - (j : ℝ)) / 2) ≤
      (slowReferenceU a lam x) ^ (-(2 : ℝ) / 2) * (slowReferenceU a lam x) ^ (-((j : ℝ) / 2)) := by
    have hsplit : (-4 - (j : ℝ)) / 2 = -1 + (-2 - (j : ℝ)) / 2 := by ring
    have hsplit2 : (-2 - (j : ℝ)) / 2 = -(2 : ℝ) / 2 + -((j : ℝ) / 2) := by ring
    rw [hsplit, Real.rpow_add hUpos, Real.rpow_neg_one, hsplit2, Real.rpow_add hUpos]
    have hcl : (c * lam) * (slowReferenceU a lam x)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hUpos]
      exact hU_ge
    have hnonneg : 0 ≤ (slowReferenceU a lam x) ^ (-(2 : ℝ) / 2) *
        (slowReferenceU a lam x) ^ (-((j : ℝ) / 2)) := by positivity
    calc (c * lam) * ((slowReferenceU a lam x)⁻¹ *
            ((slowReferenceU a lam x) ^ (-(2 : ℝ) / 2) *
              (slowReferenceU a lam x) ^ (-((j : ℝ) / 2))))
        = ((c * lam) * (slowReferenceU a lam x)⁻¹) *
            ((slowReferenceU a lam x) ^ (-(2 : ℝ) / 2) *
              (slowReferenceU a lam x) ^ (-((j : ℝ) / 2))) := by ring
      _ ≤ 1 * ((slowReferenceU a lam x) ^ (-(2 : ℝ) / 2) *
            (slowReferenceU a lam x) ^ (-((j : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_right hcl hnonneg
      _ = _ := one_mul _
  have hpow2 : a ^ ((j : ℝ) / 2) *
        ((slowReferenceU a lam x) ^ (-(2 : ℝ) / 2) *
          (slowReferenceU a lam x) ^ (-((j : ℝ) / 2))) =
      (slowReferenceU a lam x) ^ (-(2 : ℝ) / 2) *
        (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by
    rw [Real.div_rpow ha.le hUpos.le, div_eq_mul_inv (a ^ ((j : ℝ) / 2)), ← Real.rpow_neg hUpos.le]
    ring
  calc (c * lam) * |iteratedDeriv j (fun y => y ^ 0 / (c * lam + a * y ^ 2) ^ 2) x|
      ≤ (c * lam) * (C * a ^ ((j : ℝ) / 2) *
          (slowReferenceU a lam x) ^ ((-4 - (j : ℝ)) / 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C * a ^ ((j : ℝ) / 2) * ((c * lam) * (slowReferenceU a lam x) ^ ((-4 - (j : ℝ)) / 2)) := by
        ring
    _ ≤ C * a ^ ((j : ℝ) / 2) *
          ((slowReferenceU a lam x) ^ (-(2 : ℝ) / 2) *
            (slowReferenceU a lam x) ^ (-((j : ℝ) / 2))) := by gcongr
    _ = C * 1 * (slowReferenceU a lam x) ^ (-(2 : ℝ) / 2) *
          (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by rw [mul_assoc C, hpow2]; ring

lemma slowWeightFam_Kr :
    HasSlowWeightFam 2 (fun a _ => a)
      (fun a lam x => -(a * (1 - 2 * a) * lam) /
          ((slowReferenceU a lam x) ^ 2 * slowReferenceV a lam x) +
        a * x * deriv (slowReferenceV a lam) x /
          (2 * slowReferenceU a lam x * (slowReferenceV a lam x) ^ 2)) := by
  have h1 : HasSlowWeightFam 2 (fun a _ => a)
      (fun a lam x => a * (-(1 : ℝ) * ((1 - 2 * a) * lam / (slowReferenceU a lam x) ^ 2 *
        (slowReferenceV a lam x)⁻¹))) := by
    have hbase := (slowWeightFam_c_lam_div_U_sq.mul slowWeightFam_V_inv).const_mul (-1 : ℝ)
    refine ⟨fun a lam ha ha' hlam hlam1 =>
        contDiff_const.mul (hbase.contDiff ha ha' hlam hlam1), fun j => ?_⟩
    obtain ⟨C, hC, h⟩ := hbase.2 j
    refine ⟨C, hC, fun a lam x ha ha' hlam hlam1 => ?_⟩
    dsimp only
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos ha]
    have hb := h a lam x ha ha' hlam hlam1
    simp only [mul_one, add_zero] at hb
    calc a * |iteratedDeriv j (fun y => -1 *
            ((1 - 2 * a) * lam / (slowReferenceU a lam y) ^ 2 *
              (slowReferenceV a lam y)⁻¹)) x|
        ≤ a * (C * (slowReferenceU a lam x) ^ (-(2 : ℝ) / 2) *
            (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2)) := mul_le_mul_of_nonneg_left hb ha.le
      _ = C * a * (slowReferenceU a lam x) ^ (-(2 : ℝ) / 2) *
            (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by ring
  have hU_der_prod :=
    ((slowWeightFam_U_deriv.mul slowWeightFam_V_deriv).mul slowWeightFam_U_inv).mul
      (slowWeightFam_V_inv.mul slowWeightFam_V_inv)
  have h2 := (hU_der_prod.const_mul (1 / 4 : ℝ)).mono_M0 (M1 := fun a _ => a)
    fun a lam ha ha' _ _ => by
      have hsq : Real.sqrt a * (a * Real.sqrt a) * 1 * (1 * 1) = a ^ 2 := by
        have hs : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
        calc Real.sqrt a * (a * Real.sqrt a) * 1 * (1 * 1)
            = a * (Real.sqrt a * Real.sqrt a) := by ring
          _ = a * a := by rw [hs]
          _ = a ^ 2 := by ring
      rw [hsq]
      nlinarith
  have heq : (fun a lam x => a * (-1 * ((1 - 2 * a) * lam / (slowReferenceU a lam x) ^ 2 *
          (slowReferenceV a lam x)⁻¹)) +
        (1 / 4 : ℝ) * (deriv (slowReferenceU a lam) x * deriv (slowReferenceV a lam) x *
          (slowReferenceU a lam x)⁻¹ *
          ((slowReferenceV a lam x)⁻¹ * (slowReferenceV a lam x)⁻¹))) =
      (fun a lam x => -(a * (1 - 2 * a) * lam) /
          ((slowReferenceU a lam x) ^ 2 * slowReferenceV a lam x) +
        a * x * deriv (slowReferenceV a lam) x /
          (2 * slowReferenceU a lam x * (slowReferenceV a lam x) ^ 2)) := by
    funext a lam x
    rw [deriv_slowReferenceU]
    ring
  rw [← heq]
  exact h1.add
    (by simpa only [show ((-1 : ℝ) + 1 + 2 + (0 + 0)) = (2 : ℝ) by norm_num] using h2)

lemma slowWeightFam_GxxDivV :
    HasSlowWeightFam 2 (fun a _ => a ^ 2)
      (fun a lam x => deriv (slowReferenceV a lam) x * deriv (slowReferenceU a lam) x /
        ((slowReferenceV a lam x) ^ 2 * slowReferenceU a lam x)) := by
  have h0 := ((slowWeightFam_V_deriv.mul slowWeightFam_U_deriv).mul
    ((slowWeightFam_V_inv.mul slowWeightFam_V_inv).mul slowWeightFam_U_inv)).mono_M0
    (M1 := fun a _ => a ^ 2)
    fun a lam ha _ _ _ => by
      have hs : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
      calc a * Real.sqrt a * Real.sqrt a * (1 * 1 * 1)
          = a * (Real.sqrt a * Real.sqrt a) := by ring
        _ = a ^ 2 := by rw [hs]; ring
        _ ≤ a ^ 2 := le_rfl
  have heq : (fun a lam x => deriv (slowReferenceV a lam) x * deriv (slowReferenceU a lam) x *
        ((slowReferenceV a lam x)⁻¹ * (slowReferenceV a lam x)⁻¹ *
          (slowReferenceU a lam x)⁻¹)) =
      (fun a lam x => deriv (slowReferenceV a lam) x * deriv (slowReferenceU a lam) x /
        ((slowReferenceV a lam x) ^ 2 * slowReferenceU a lam x)) := by
    funext a lam x; ring
  rw [← heq]
  simpa only [show ((1 : ℝ) + -1 + (0 + 0 + 2)) = (2 : ℝ) by norm_num] using h0

lemma slowWeightFam_GSDivU :
    HasSlowWeightFam 2 (fun a lam => a ^ 2 * (1 + |Real.log lam|))
      (fun a lam x => (2 * a * (1 - (slowReferenceV a lam x)⁻¹) +
          deriv (slowReferenceU a lam) x * deriv (slowReferenceV a lam) x /
            (2 * (slowReferenceV a lam x) ^ 2)) /
        slowReferenceU a lam x) := by
  have h1 : HasSlowWeightFam 0 (fun a lam => a ^ 2 * (1 + |Real.log lam|))
      (fun a lam x => 2 * a * (1 - (slowReferenceV a lam x)⁻¹)) := by
    refine ⟨fun a lam ha ha' hlam hlam1 =>
        contDiff_const.mul (slowWeightFam_one_sub_V_inv.contDiff ha ha' hlam hlam1), fun j => ?_⟩
    obtain ⟨C, hC, h⟩ := slowWeightFam_one_sub_V_inv.2 j
    refine ⟨2 * C, by positivity, fun a lam x ha ha' hlam hlam1 => ?_⟩
    dsimp only
    rw [show (fun y => 2 * a * (1 - (slowReferenceV a lam y)⁻¹)) =
        fun y => (2 * a) * (1 - (slowReferenceV a lam y)⁻¹) from rfl,
      iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (by positivity : 0 < 2 * a)]
    have hb := h a lam x ha ha' hlam hlam1
    calc (2 * a) * |iteratedDeriv j (fun y => 1 - (slowReferenceV a lam y)⁻¹) x|
        ≤ (2 * a) * (C * (a * (1 + |Real.log lam|)) * (slowReferenceU a lam x) ^ (-(0 : ℝ) / 2) *
            (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (2 * C) * (a ^ 2 * (1 + |Real.log lam|)) *
            (slowReferenceU a lam x) ^ (-(0 : ℝ) / 2) *
            (a / slowReferenceU a lam x) ^ ((j : ℝ) / 2) := by ring
  have h2 := (((slowWeightFam_U_deriv.mul slowWeightFam_V_deriv).mul
    (slowWeightFam_V_inv.mul slowWeightFam_V_inv)).const_mul (1 / 2 : ℝ)).mono_M0
    (M1 := fun a lam => a ^ 2 * (1 + |Real.log lam|))
    fun a lam ha _ _ _ => by
      have hs : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
      calc Real.sqrt a * (a * Real.sqrt a) * (1 * 1)
          = a * (Real.sqrt a * Real.sqrt a) := by ring
        _ = a ^ 2 := by rw [hs]; ring
        _ ≤ a ^ 2 * (1 + |Real.log lam|) := by nlinarith [abs_nonneg (Real.log lam)]
  have hnum := h1.add
    (by simpa only [show ((-1 : ℝ) + 1 + (0 + 0)) = (0 : ℝ) by norm_num] using h2)
  have hfull := (hnum.mul slowWeightFam_U_inv).mono_M0
    (M1 := fun a lam => a ^ 2 * (1 + |Real.log lam|))
    fun a lam _ _ _ _ => by rw [mul_one]
  have heq : (fun a lam x => (2 * a * (1 - (slowReferenceV a lam x)⁻¹) +
          (1 / 2 : ℝ) * (deriv (slowReferenceU a lam) x * deriv (slowReferenceV a lam) x *
            ((slowReferenceV a lam x)⁻¹ * (slowReferenceV a lam x)⁻¹))) *
        (slowReferenceU a lam x)⁻¹) =
      (fun a lam x => (2 * a * (1 - (slowReferenceV a lam x)⁻¹) +
          deriv (slowReferenceU a lam) x * deriv (slowReferenceV a lam) x /
            (2 * (slowReferenceV a lam x) ^ 2)) /
        slowReferenceU a lam x) := by
    funext a lam x; ring
  rw [← heq]
  simpa only [show ((0 : ℝ) + 2) = (2 : ℝ) by norm_num] using hfull

/-! ## 4. Tensor calculus, Hessian, Riemann, and Ricci-flow error formulas on `Cyl` -/

section TensorAlgebra

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.CheegerGromovCompactness

/-- The arclength diffeomorphism `s(x) = ∫₀ˣ √(V(y)) dy` on `ℝ` for `(a, lam)`. -/
def slowArclengthDiffeo (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
  doublyWarpedArclengthDiffeo (slowReferenceV a lam)
    (contDiff_slowReferenceV ha ha' hlam) (cV := 1) zero_lt_one
    (fun _ => one_le_slowReferenceV ha ha' hlam hlam1)

lemma contDiff_slowArclengthDiffeo_symm (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ContDiff ℝ ∞
      ((slowArclengthDiffeo a lam ha ha' hlam hlam1).symm : ℝ → ℝ) :=
  contMDiff_iff_contDiff.mp (slowArclengthDiffeo a lam ha ha' hlam hlam1).symm.contMDiff

/-- The spherical warping radius `f(s) = √(U(x(s)))` in the arclength coordinate `s`. -/
def slowSphericalCoeff (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (s : ℝ) : ℝ :=
  Real.sqrt (slowReferenceU a lam
    ((slowArclengthDiffeo a lam ha ha' hlam hlam1).symm s))

lemma slowSphericalCoeff_pos (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (s : ℝ) :
    0 < slowSphericalCoeff a lam ha ha' hlam hlam1 s :=
  Real.sqrt_pos.mpr (slowReferenceU_pos ha ha' hlam)

lemma contDiff_slowSphericalCoeff (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ContDiff ℝ ∞ (slowSphericalCoeff a lam ha ha' hlam hlam1) :=
  ((contDiff_slowReferenceU a lam).comp
    (contDiff_slowArclengthDiffeo_symm a lam ha ha' hlam hlam1)).sqrt
    fun _ => (slowReferenceU_pos ha ha' hlam).ne'

/-- Diffeomorphism `(y, x) ↦ (y, s(x))` from `Cyl` to `WarpedCylinder`. -/
def slowCylDiffeo (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    Cyl ≃ₘ⟮CylModel, WarpedCylinderModel⟯ WarpedCylinder :=
  (Diffeomorph.refl (𝓡 2) WarpedCylinderSphere ∞).prodCongr
    (slowArclengthDiffeo a lam ha ha' hlam hlam1)

/-- Diffeomorphism `(y, x) ↦ (s(x), y)` from `Cyl` to `WarpedCylinderBase = ℝ × S²`. -/
def slowBaseDiffeo (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    Cyl ≃ₘ⟮CylModel, WarpedCylinderBaseModel⟯ WarpedCylinderBase :=
  (slowCylDiffeo a lam ha ha' hlam hlam1).trans
    (Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) WarpedCylinderSphere ℝ ∞)

lemma slow_mfderiv_real_apply {f : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAt f d x)
    (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm
        (d * NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) := by
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

lemma mfderiv_slowCylDiffeo (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (p : Cyl) (v : TangentSpace CylModel p) :
    mfderiv CylModel WarpedCylinderModel
        (slowCylDiffeo a lam ha ha' hlam hlam1 : Cyl → WarpedCylinder) p v =
      (v.1, Real.sqrt (slowReferenceV a lam p.2) * v.2) := by
  let s := slowArclengthDiffeo a lam ha ha' hlam hlam1
  have hfst := hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) p
  have hsnd := (s.contMDiff.mdifferentiable (by simp) p.2).hasMFDerivAt.comp p
    (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) p)
  have hprod := hfst.prodMk hsnd
  have hfn : (slowCylDiffeo a lam ha ha' hlam hlam1 : Cyl → WarpedCylinder) =
      fun y : Cyl => (y.1, ((s : ℝ → ℝ) ∘ Prod.snd) y) := by
    ext q <;> rfl
  rw [hfn, hprod.mfderiv]
  have hds : HasDerivAt (s : ℝ → ℝ) (Real.sqrt (slowReferenceV a lam p.2)) p.2 := by
    rw [← deriv_doublyWarpedArclengthDiffeo (slowReferenceV a lam)
      (contDiff_slowReferenceV ha ha' hlam) zero_lt_one
      (fun _ => one_le_slowReferenceV ha ha' hlam hlam1) p.2]
    exact ((contMDiff_iff_contDiff.mp s.contMDiff).differentiable (by simp) p.2).hasDerivAt
  erw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    slow_mfderiv_real_apply hds]
  rfl

lemma mfderiv_slowBaseDiffeo (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (p : Cyl) (v : TangentSpace CylModel p) :
    mfderiv CylModel WarpedCylinderBaseModel
        (slowBaseDiffeo a lam ha ha' hlam hlam1 : Cyl → WarpedCylinderBase) p v =
      (Real.sqrt (slowReferenceV a lam p.2) * v.2, v.1) := by
  let s := slowArclengthDiffeo a lam ha ha' hlam hlam1
  have hfst := hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) p
  have hsnd := (s.contMDiff.mdifferentiable (by simp) p.2).hasMFDerivAt.comp p
    (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) p)
  have hprod := hsnd.prodMk hfst
  have hfn : (slowBaseDiffeo a lam ha ha' hlam hlam1 : Cyl → WarpedCylinderBase) =
      fun y : Cyl => (((s : ℝ → ℝ) ∘ Prod.snd) y, y.1) := by
    ext q <;> rfl
  rw [hfn, hprod.mfderiv]
  have hds : HasDerivAt (s : ℝ → ℝ) (Real.sqrt (slowReferenceV a lam p.2)) p.2 := by
    rw [← deriv_doublyWarpedArclengthDiffeo (slowReferenceV a lam)
      (contDiff_slowReferenceV ha ha' hlam) zero_lt_one
      (fun _ => one_le_slowReferenceV ha ha' hlam hlam1) p.2]
    exact ((contMDiff_iff_contDiff.mp s.contMDiff).differentiable (by simp) p.2).hasDerivAt
  erw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    slow_mfderiv_real_apply hds]
  rfl

lemma slowReferenceDoublyWarpedMetric_eq_pullbackCyl (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1 =
      Diffeomorph.pullbackMetricCross
        (warpedCylinderMetric (slowSphericalCoeff a lam ha ha' hlam hlam1)
          (contDiff_slowSphericalCoeff a lam ha ha' hlam hlam1)
          (slowSphericalCoeff_pos a lam ha ha' hlam hlam1))
        (slowCylDiffeo a lam ha ha' hlam hlam1) := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  rw [Diffeomorph.pullbackMetricCross_inner, mfderiv_slowCylDiffeo, mfderiv_slowCylDiffeo,
    slowReferenceDoublyWarpedMetric, doublyWarpedCylinderMetric_inner]
  erw [warpedCylinderMetric_inner]
  have hVpos : 0 ≤ slowReferenceV a lam p.2 :=
    le_trans zero_le_one (one_le_slowReferenceV ha ha' hlam hlam1)
  have hUpos : 0 ≤ slowReferenceU a lam p.2 := (slowReferenceU_pos ha ha' hlam).le
  have hcoef : slowSphericalCoeff a lam ha ha' hlam hlam1
      ((slowCylDiffeo a lam ha ha' hlam hlam1 p).2) ^ 2 = slowReferenceU a lam p.2 := by
    change Real.sqrt (slowReferenceU a lam
      ((slowArclengthDiffeo a lam ha ha' hlam hlam1).symm
        ((slowArclengthDiffeo a lam ha ha' hlam hlam1) p.2))) ^ 2 = slowReferenceU a lam p.2
    rw [Diffeomorph.symm_apply_apply]
    exact Real.sq_sqrt hUpos
  have hp1 : ((slowCylDiffeo a lam ha ha' hlam hlam1) p).1 = p.1 := rfl
  rw [hcoef, hp1]
  dsimp only
  have hsqV : Real.sqrt (slowReferenceV a lam p.2) *
      Real.sqrt (slowReferenceV a lam p.2) = slowReferenceV a lam p.2 :=
    Real.mul_self_sqrt hVpos
  calc slowReferenceV a lam p.2 * (v.2 * w.2) +
        slowReferenceU a lam p.2 * cylinderSphereMetric.inner p.1 v.1 w.1
      = (Real.sqrt (slowReferenceV a lam p.2) * Real.sqrt (slowReferenceV a lam p.2)) *
          (v.2 * w.2) +
        slowReferenceU a lam p.2 * cylinderSphereMetric.inner p.1 v.1 w.1 := by rw [hsqV]
    _ = (Real.sqrt (slowReferenceV a lam p.2) * v.2) *
          (Real.sqrt (slowReferenceV a lam p.2) * w.2) +
        slowReferenceU a lam p.2 * cylinderSphereMetric.inner p.1 v.1 w.1 := by ring

lemma slowReferenceDoublyWarpedMetric_eq_pullbackBase (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1 =
      Diffeomorph.pullbackMetricCross
        (warpedCylinderBaseMetric (slowSphericalCoeff a lam ha ha' hlam hlam1)
          (contDiff_slowSphericalCoeff a lam ha ha' hlam hlam1)
          (slowSphericalCoeff_pos a lam ha ha' hlam hlam1))
        (slowBaseDiffeo a lam ha ha' hlam hlam1) := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  rw [Diffeomorph.pullbackMetricCross_inner, mfderiv_slowBaseDiffeo, mfderiv_slowBaseDiffeo,
    slowReferenceDoublyWarpedMetric]
  rw [doublyWarpedCylinderMetric_inner]
  erw [warpedCylinderBase_inner_pair]
  have hVpos : 0 ≤ slowReferenceV a lam p.2 :=
    le_trans zero_le_one (one_le_slowReferenceV ha ha' hlam hlam1)
  have hUpos : 0 ≤ slowReferenceU a lam p.2 := (slowReferenceU_pos ha ha' hlam).le
  have hcoef : slowSphericalCoeff a lam ha ha' hlam hlam1
      ((slowCylDiffeo a lam ha ha' hlam hlam1).toEquiv p).2 ^ 2 = slowReferenceU a lam p.2 := by
    change Real.sqrt (slowReferenceU a lam
      ((slowArclengthDiffeo a lam ha ha' hlam hlam1).symm
        ((slowArclengthDiffeo a lam ha ha' hlam hlam1) p.2))) ^ 2 = slowReferenceU a lam p.2
    rw [Diffeomorph.symm_apply_apply]
    exact Real.sq_sqrt hUpos
  have hp2 : ((slowCylDiffeo a lam ha ha' hlam hlam1).toEquiv p).1 = p.1 := rfl
  rw [hcoef, hp2]
  calc slowReferenceV a lam p.2 * (v.2 * w.2) +
        slowReferenceU a lam p.2 * cylinderSphereMetric.inner p.1 v.1 w.1
      = (Real.sqrt (slowReferenceV a lam p.2) * Real.sqrt (slowReferenceV a lam p.2)) *
          (v.2 * w.2) +
        slowReferenceU a lam p.2 * cylinderSphereMetric.inner p.1 v.1 w.1 := by
        rw [Real.mul_self_sqrt hVpos]
    _ = (Real.sqrt (slowReferenceV a lam p.2) * v.2) *
          (Real.sqrt (slowReferenceV a lam p.2) * w.2) +
        slowReferenceU a lam p.2 * cylinderSphereMetric.inner p.1 v.1 w.1 := by ring

lemma deriv_slowArclengthDiffeo_symm (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (x : ℝ) :
    deriv ((slowArclengthDiffeo a lam ha ha' hlam hlam1).symm : ℝ → ℝ)
      ((slowArclengthDiffeo a lam ha ha' hlam hlam1) x) =
      (Real.sqrt (slowReferenceV a lam x))⁻¹ := by
  let s := slowArclengthDiffeo a lam ha ha' hlam hlam1
  have hcd := contDiff_slowArclengthDiffeo_symm a lam ha ha' hlam hlam1
  have hds : HasDerivAt (s : ℝ → ℝ) (Real.sqrt (slowReferenceV a lam x)) x := by
    rw [← deriv_doublyWarpedArclengthDiffeo (slowReferenceV a lam)
      (contDiff_slowReferenceV ha ha' hlam) zero_lt_one
      (fun _ => one_le_slowReferenceV ha ha' hlam hlam1) x]
    exact ((contMDiff_iff_contDiff.mp s.contMDiff).differentiable (by simp) x).hasDerivAt
  have hdsymm : HasDerivAt (s.symm : ℝ → ℝ)
      (deriv (s.symm : ℝ → ℝ) (s x)) (s x) :=
    ((hcd.differentiable (by simp)) (s x)).hasDerivAt
  have hcomp := hdsymm.comp x hds
  rw [show ((s.symm : ℝ → ℝ) ∘ (s : ℝ → ℝ)) = id from funext s.symm_apply_apply] at hcomp
  have hid := hcomp.unique (hasDerivAt_id x)
  exact eq_inv_of_mul_eq_one_left hid

lemma deriv_deriv_slowArclengthDiffeo_symm (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (x : ℝ) :
    deriv (deriv ((slowArclengthDiffeo a lam ha ha' hlam hlam1).symm : ℝ → ℝ))
      ((slowArclengthDiffeo a lam ha ha' hlam hlam1) x) =
      -deriv (slowReferenceV a lam) x / (2 * (slowReferenceV a lam x) ^ 2) := by
  let s := slowArclengthDiffeo a lam ha ha' hlam hlam1
  have hsymm_cd := contDiff_slowArclengthDiffeo_symm a lam ha ha' hlam hlam1
  have hformula : deriv (s.symm : ℝ → ℝ) =
      fun y => (Real.sqrt (slowReferenceV a lam (s.symm y)))⁻¹ := by
    funext y
    conv_lhs => rw [← s.apply_symm_apply y]
    exact deriv_slowArclengthDiffeo_symm a lam ha ha' hlam hlam1 (s.symm y)
  rw [hformula]
  have hVpos : ∀ y, 0 < slowReferenceV a lam y := fun y =>
    lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)
  have hsqrt_pos : ∀ y, 0 < Real.sqrt (slowReferenceV a lam y) := fun y =>
    Real.sqrt_pos.mpr (hVpos y)
  have hd_symm : HasDerivAt (s.symm : ℝ → ℝ) (Real.sqrt (slowReferenceV a lam x))⁻¹ (s x) := by
    have h := ((hsymm_cd.differentiable (by simp)) (s x)).hasDerivAt
    rwa [deriv_slowArclengthDiffeo_symm a lam ha ha' hlam hlam1 x] at h
  have hdV : HasDerivAt (slowReferenceV a lam)
      (deriv (slowReferenceV a lam) x) (s.symm (s x)) := by
    rw [s.symm_apply_apply]
    exact ((contDiff_slowReferenceV ha ha' hlam).differentiable (by simp) x).hasDerivAt
  have hdVs : HasDerivAt (fun y => slowReferenceV a lam (s.symm y))
      (deriv (slowReferenceV a lam) x * (Real.sqrt (slowReferenceV a lam x))⁻¹) (s x) :=
    hdV.comp (s x) hd_symm
  have hdsq : HasDerivAt (fun y => Real.sqrt (slowReferenceV a lam (s.symm y)))
      ((deriv (slowReferenceV a lam) x * (Real.sqrt (slowReferenceV a lam x))⁻¹) /
        (2 * Real.sqrt (slowReferenceV a lam x))) (s x) := by
    have h := hdVs.sqrt (hVpos _).ne'
    rwa [s.symm_apply_apply] at h
  have hdinv : HasDerivAt (fun y => (Real.sqrt (slowReferenceV a lam (s.symm y)))⁻¹)
      (-((deriv (slowReferenceV a lam) x * (Real.sqrt (slowReferenceV a lam x))⁻¹) /
          (2 * Real.sqrt (slowReferenceV a lam x))) /
        (Real.sqrt (slowReferenceV a lam x)) ^ 2) (s x) := by
    have h := hdsq.inv (hsqrt_pos _).ne'
    rwa [s.symm_apply_apply] at h
  rw [hdinv.deriv]
  have hsq : Real.sqrt (slowReferenceV a lam x) ^ 2 = slowReferenceV a lam x :=
    Real.sq_sqrt (hVpos x).le
  have h4 : Real.sqrt (slowReferenceV a lam x) ^ 4 = slowReferenceV a lam x ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
  field_simp [(hVpos x).ne', (hsqrt_pos x).ne']
  rw [h4]

lemma slow_duSec_apply_vec {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (p : M) (v : TangentSpace I p) :
    duSec f hf p ![v] = mvfderiv (I := I) f p v := by
  have h : (![v] : Fin 1 → TangentSpace I p) = fun _ => v := by
    funext i; fin_cases i; rfl
  rw [h, duSec_apply, differential1FormFun_apply_eq_mvfderiv]

lemma sphereGS_eq_cylinderSphereMetric (y : WarpedCylinderSphere)
    (u v : TangentSpace (𝓡 2) y) :
    sphereGS y u v = cylinderSphereMetric.inner y u v := by
  rw [sphereGS_apply]
  rfl

lemma duSec_slowHeightFun (p : Cyl) (v : TangentSpace CylModel p) :
    duSec slowHeightFun contMDiff_slowHeightFun p ![v] = v.2 := by
  rw [slow_duSec_apply_vec, DifferentialGeometry.mvfderiv_real_eq_mfderiv]
  have hfn : slowHeightFun = Prod.snd := rfl
  rw [hfn, (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) p).mfderiv]
  rfl

/-- Exact Hessian bilinear form of `x` with respect to `g_*`. -/
theorem hessFun_slowReference_height (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (p : Cyl) (v w : TangentSpace CylModel p) :
    hessFun (I := CylModel)
        (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1)
        slowHeightFun p v w =
      (-deriv (slowReferenceV a lam) p.2 / (2 * slowReferenceV a lam p.2)) * v.2 * w.2 +
        (deriv (slowReferenceU a lam) p.2 / (2 * slowReferenceV a lam p.2)) *
          sphereGS p.1 v.1 w.1 := by
  let s := slowArclengthDiffeo a lam ha ha' hlam hlam1
  let f := slowSphericalCoeff a lam ha ha' hlam hlam1
  have hf := contDiff_slowSphericalCoeff a lam ha ha' hlam hlam1
  have hfpos := slowSphericalCoeff_pos a lam ha ha' hlam hlam1
  let Gcyl := warpedCylinderMetric f hf hfpos
  let xFn : WarpedCylinder → ℝ := fun q => s.symm q.2
  have hxFn : ContMDiff WarpedCylinderModel 𝓘(ℝ, ℝ) ∞ xFn :=
    (contMDiff_iff_contDiff.mpr (contDiff_slowArclengthDiffeo_symm a lam ha ha' hlam hlam1)).comp
      contMDiff_snd
  let xMap : C^∞⟮WarpedCylinderModel, WarpedCylinder; ℝ⟯ := ⟨xFn, hxFn⟩
  rw [slowReferenceDoublyWarpedMetric_eq_pullbackCyl]
  have hp := hessFun_pullbackCross (I := CylModel) (J := WarpedCylinderModel)
    Gcyl (slowCylDiffeo a lam ha ha' hlam hlam1) xMap p v w
  have hcomp_val :
      (⇑(xMap.comp (slowCylDiffeo a lam ha ha' hlam hlam1).toContMDiffMap) : Cyl → ℝ) =
        slowHeightFun := by
    funext q
    change s.symm (s q.2) = q.2
    exact s.symm_apply_apply q.2
  change hessFun (I := CylModel) (Diffeomorph.pullbackMetricCross Gcyl _)
      (⇑(xMap.comp (slowCylDiffeo a lam ha ha' hlam hlam1).toContMDiffMap)) p v w = _ at hp
  rw [hcomp_val] at hp
  rw [hp, mfderiv_slowCylDiffeo, mfderiv_slowCylDiffeo]
  have hmetric : ∀ (q : WarpedCylinder)
      (u₁ u₂ : TangentSpace WarpedCylinderModel q),
      Gcyl.inner q u₁ u₂ = u₁.2 * u₂.2 + f q.2 ^ 2 * cylinderSphereMetric.inner q.1 u₁.1 u₂.1 :=
    fun q u₁ u₂ => warpedCylinderMetric_inner f hf hfpos q u₁ u₂
  let q0 := (slowCylDiffeo a lam ha ha' hlam hlam1) p
  have hh := DifferentialGeometry.Geometry.Metric.WarpedProduct.hess_height_comp
    (I := 𝓡 2) (h := cylinderSphereMetric)
    (G := Gcyl) f hf hmetric (contDiff_slowArclengthDiffeo_symm a lam ha ha' hlam hlam1) q0
    (v.1, Real.sqrt (slowReferenceV a lam p.2) * v.2)
    (w.1, Real.sqrt (slowReferenceV a lam p.2) * w.2)
  change hessFun Gcyl (xMap : WarpedCylinder → ℝ) q0 _ _ = _ at hh
  rw [hh]
  dsimp only [q0]
  have hsnd_eq : ((slowCylDiffeo a lam ha ha' hlam hlam1) p).2 = s p.2 := rfl
  have hfst_eq : ((slowCylDiffeo a lam ha ha' hlam hlam1) p).1 = p.1 := rfl
  rw [hsnd_eq, hfst_eq, deriv_slowArclengthDiffeo_symm, deriv_deriv_slowArclengthDiffeo_symm]
  have hff' : f (s p.2) * deriv f (s p.2) =
      deriv (slowReferenceU a lam) p.2 / (2 * Real.sqrt (slowReferenceV a lam p.2)) := by
    have hUpos : ∀ z, 0 < slowReferenceU a lam z := fun _ => slowReferenceU_pos ha ha' hlam
    have hf_sq : f (s p.2) = Real.sqrt (slowReferenceU a lam p.2) := by
      simp only [f, slowSphericalCoeff, s, Diffeomorph.symm_apply_apply]
    have hderiv_f : deriv f (s p.2) =
        (deriv (slowReferenceU a lam) p.2 * (Real.sqrt (slowReferenceV a lam p.2))⁻¹) /
          (2 * Real.sqrt (slowReferenceU a lam p.2)) := by
      have hd_symm : HasDerivAt (s.symm : ℝ → ℝ)
          (Real.sqrt (slowReferenceV a lam p.2))⁻¹ (s p.2) := by
        have h := ((contDiff_slowArclengthDiffeo_symm a lam ha ha' hlam hlam1).differentiable
          (by simp) (s p.2)).hasDerivAt
        rwa [deriv_slowArclengthDiffeo_symm] at h
      have hdU : HasDerivAt (slowReferenceU a lam)
          (deriv (slowReferenceU a lam) p.2) (s.symm (s p.2)) := by
        rw [s.symm_apply_apply]
        exact ((contDiff_slowReferenceU a lam).differentiable (by simp) p.2).hasDerivAt
      have hdUs : HasDerivAt (fun z => slowReferenceU a lam (s.symm z))
          (deriv (slowReferenceU a lam) p.2 * (Real.sqrt (slowReferenceV a lam p.2))⁻¹)
          (s p.2) :=
        hdU.comp (s p.2) hd_symm
      have hdf : HasDerivAt f
          ((deriv (slowReferenceU a lam) p.2 * (Real.sqrt (slowReferenceV a lam p.2))⁻¹) /
            (2 * Real.sqrt (slowReferenceU a lam p.2))) (s p.2) := by
        have h := hdUs.sqrt (hUpos _).ne'
        rwa [s.symm_apply_apply] at h
      exact hdf.deriv
    rw [hf_sq, hderiv_f]
    have hsqU : 0 < Real.sqrt (slowReferenceU a lam p.2) := Real.sqrt_pos.mpr (hUpos p.2)
    have hsqV : 0 < Real.sqrt (slowReferenceV a lam p.2) := Real.sqrt_pos.mpr
      (lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1))
    field_simp [hsqU.ne', hsqV.ne']
  rw [hff']
  erw [← sphereGS_eq_cylinderSphereMetric]
  have hVpos : 0 < slowReferenceV a lam p.2 :=
    lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)
  have hsqV4 : Real.sqrt (slowReferenceV a lam p.2) ^ 4 = slowReferenceV a lam p.2 ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hVpos.le]
  have hsqV_pos : 0 < Real.sqrt (slowReferenceV a lam p.2) := Real.sqrt_pos.mpr hVpos
  field_simp [hVpos.ne', hsqV_pos.ne']
  rw [hsqV4, Real.sq_sqrt hVpos.le]
  ring

lemma slow_covStep_duSec_apply_vec
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (v w : TangentSpace I x) :
    covStep (I := I) g 1 (duSec f hf) x ![v, w] = hessFun g f x v w := by
  have hvec : ![v, w] = vec2 v w := by funext i; fin_cases i <;> rfl
  rw [hvec]
  exact hessianSec_metricCov_eq_hessFun g hf x v w

theorem hessianTensorAt_eq_covStep_duSec
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (x : M) :
    hessianTensorAt (I := I) g f x = covStep (I := I) g 1 (duSec f hf) x := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply Tensor0SBundle.tensor0SSpace_ext 2 x
  intro v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  have hlhs : hessianTensorAt (I := I) g f x ![v 0, v 1] =
      abstractHessian (I := I) g f x (v 0) (v 1) := rfl
  rw [hlhs, slow_covStep_duSec_apply_vec g f hf x (v 0) (v 1)]
  exact (hessFun_eq_abstract g hf x (v 0) (v 1)).symm

/-- Orthonormal basis of `(S², cylinderSphereMetric)` at `y : WarpedCylinderSphere`. -/
noncomputable def slowSphereFrame (y : WarpedCylinderSphere) :
    Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) y) :=
  let b := Classical.choose (Tensor0SBundle.exists_orthonormal_basis
    (I := 𝓡 2) cylinderSphereMetric y)
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) y) = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
    exact finrank_euclideanSpace_fin
  b.reindex (finCongr hdim)

lemma slowSphereFrame_orthonormal (y : WarpedCylinderSphere) (i j : Fin 2) :
    cylinderSphereMetric.inner y (slowSphereFrame y i) (slowSphereFrame y j) =
      if i = j then (1 : ℝ) else 0 := by
  have hbON := Classical.choose_spec (Tensor0SBundle.exists_orthonormal_basis
    (I := 𝓡 2) cylinderSphereMetric y)
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) y) = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
    exact finrank_euclideanSpace_fin
  simpa [slowSphereFrame] using hbON ((finCongr hdim).symm i) ((finCongr hdim).symm j)

def slowFrameEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun := Sum.elim (fun i => Fin.succ i) (fun _ => 0)
  invFun := fun i => Fin.cases (Sum.inr 0) (fun j => Sum.inl j) i
  left_inv s := by
    rcases s with i | j
    · simp
    · simp [Fin.eq_zero j]
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

@[simp] lemma slowFrameEquiv_symm_zero : slowFrameEquiv.symm 0 = Sum.inr 0 := rfl
@[simp] lemma slowFrameEquiv_symm_succ (i : Fin 2) :
    slowFrameEquiv.symm i.succ = Sum.inl i := by
  fin_cases i <;> rfl

/-- Canonical orthonormal frame on `(Cyl, slowReferenceDoublyWarpedMetric)` at `p : Cyl`. -/
noncomputable def slowCylFrame (a lam : ℝ)
    (_ha : 0 < a) (_ha' : a ≤ 1 / 10) (_hlam : 0 < lam) (_hlam1 : lam ≤ 1) (p : Cyl) :
    Module.Basis (Fin 3) ℝ (TangentSpace CylModel p) := by
  let sV := (Real.sqrt (slowReferenceV a lam p.2))⁻¹
  let sU := (Real.sqrt (slowReferenceU a lam p.2))⁻¹
  let bCyl : Module.Basis (Fin 2 ⊕ Fin 1) ℝ (TangentSpace CylModel p) :=
    (slowSphereFrame p.1).prod (Module.Basis.singleton (Fin 1) ℝ)
  let eScale : Fin 3 → ℝ := ![sV, sU, sU]
  have hsV : sV ≠ 0 := by
    dsimp [sV]
    exact inv_ne_zero (Real.sqrt_pos.mpr
      (lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV _ha _ha' _hlam _hlam1))).ne'
  have hsU : sU ≠ 0 := by
    dsimp [sU]
    exact inv_ne_zero (Real.sqrt_pos.mpr (slowReferenceU_pos _ha _ha' _hlam)).ne'
  have heScale : ∀ i : Fin 3, eScale i ≠ 0 := fun i => by
    fin_cases i <;> [exact hsV; exact hsU; exact hsU]
  exact (bCyl.reindex slowFrameEquiv).unitsSMul (fun i => Units.mk0 (eScale i) (heScale i))

lemma slowCylFrame_zero (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (p : Cyl) :
    slowCylFrame a lam ha ha' hlam hlam1 p 0 =
      ((0 : TangentSpace (𝓡 2) p.1), ((Real.sqrt (slowReferenceV a lam p.2))⁻¹ : ℝ)) := by
  unfold slowCylFrame
  erw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, slowFrameEquiv_symm_zero,
    Units.smul_def, Units.val_mk0, Matrix.cons_val_zero]
  have hbase : ((slowSphereFrame p.1).prod (Module.Basis.singleton (Fin 1) ℝ))
      (Sum.inr 0) = ((0 : TangentSpace (𝓡 2) p.1), (1 : ℝ)) := by
    ext <;> simp
  erw [hbase, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]

lemma slowCylFrame_succ (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (p : Cyl)
    (i : Fin 2) :
    slowCylFrame a lam ha ha' hlam hlam1 p i.succ =
      ((Real.sqrt (slowReferenceU a lam p.2))⁻¹ • slowSphereFrame p.1 i, (0 : ℝ)) := by
  unfold slowCylFrame
  erw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, slowFrameEquiv_symm_succ,
    Units.smul_def, Units.val_mk0]
  have hbase : ((slowSphereFrame p.1).prod (Module.Basis.singleton (Fin 1) ℝ))
      (Sum.inl i) = (slowSphereFrame p.1 i, (0 : ℝ)) := by
    ext <;> simp
  erw [hbase, Prod.smul_mk, smul_zero]
  fin_cases i <;> rfl

lemma smInner_zero_left {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (p : M) (w : TangentSpace I p) :
    g.inner p 0 w = 0 := by
  rw [(g.inner p).map_zero]; rfl

lemma smInner_zero_right {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    g.inner p v 0 = 0 :=
  (g.inner p v).map_zero

lemma smInner_add_left {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (p : M) (u₁ u₂ w : TangentSpace I p) :
    g.inner p (u₁ + u₂) w = g.inner p u₁ w + g.inner p u₂ w := by
  rw [(g.inner p).map_add]; rfl

lemma smInner_add_right {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (p : M) (u v₁ v₂ : TangentSpace I p) :
    g.inner p u (v₁ + v₂) = g.inner p u v₁ + g.inner p u v₂ :=
  (g.inner p u).map_add v₁ v₂

lemma smInner_smul_left {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (p : M) (c : ℝ) (v w : TangentSpace I p) :
    g.inner p (c • v) w = c * g.inner p v w := by
  rw [(g.inner p).map_smul]; rfl

lemma smInner_smul_right {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (p : M) (c : ℝ) (v w : TangentSpace I p) :
    g.inner p v (c • w) = c * g.inner p v w :=
  (g.inner p v).map_smul c w

lemma slowCylFrame_orthonormal (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (p : Cyl) :
    ∀ i j : Fin 3,
      (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1).inner p
          (slowCylFrame a lam ha ha' hlam hlam1 p i)
          (slowCylFrame a lam ha ha' hlam hlam1 p j) =
        if i = j then (1 : ℝ) else 0 := by
  have hVpos : 0 < slowReferenceV a lam p.2 :=
    lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)
  have hUpos : 0 < slowReferenceU a lam p.2 := slowReferenceU_pos ha ha' hlam
  have hVsq : Real.sqrt (slowReferenceV a lam p.2) ^ 2 = slowReferenceV a lam p.2 :=
    Real.sq_sqrt hVpos.le
  have hUsq : Real.sqrt (slowReferenceU a lam p.2) ^ 2 = slowReferenceU a lam p.2 :=
    Real.sq_sqrt hUpos.le
  intro i j
  rw [slowReferenceDoublyWarpedMetric, doublyWarpedCylinderMetric_inner]
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · erw [slowCylFrame_zero]
    dsimp only
    rw [smInner_zero_left]
    simp only [mul_zero, add_zero, ↓reduceIte]
    rw [← mul_inv, Real.mul_self_sqrt hVpos.le, mul_inv_cancel₀ hVpos.ne']
  · intro j'
    erw [slowCylFrame_zero, slowCylFrame_succ]
    dsimp only
    rw [smInner_zero_left]
    fin_cases j' <;> simp
  · intro i'
    erw [slowCylFrame_succ, slowCylFrame_zero]
    dsimp only
    rw [smInner_zero_right]
    fin_cases i' <;> simp
  · intro i' j'
    erw [slowCylFrame_succ, slowCylFrame_succ]
    dsimp only
    erw [smInner_smul_left, smInner_smul_right]
    simp only [Fin.succ_inj, mul_zero, zero_add]
    split_ifs with h
    · erw [slowSphereFrame_orthonormal p.1 j' i']
      simp only [h, ↓reduceIte, mul_one]
      rw [← mul_inv, Real.mul_self_sqrt hUpos.le, mul_inv_cancel₀ hUpos.ne']
    · have hne : j' ≠ i' := h
      erw [slowSphereFrame_orthonormal p.1 j' i']
      simp [hne]

lemma normSq0S_eq_sum_slowCylFrame (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (p : Cyl) (s : ℕ) (T : Tensor0SSpace s CylModel p) :
    normSq0S (I := CylModel)
        (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) p s T =
      ∑ idx : Fin s → Fin 3,
        (T (fun r => slowCylFrame a lam ha ha' hlam hlam1 p (idx r))) ^ 2 := by
  let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
  let B := slowCylFrame a lam ha ha' hlam hlam1 p
  have hON := slowCylFrame_orthonormal a lam ha ha' hlam hlam1 p
  have hinv := Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := CylModel) G B hON
  rw [Tensor0SBundle.normSq0S_identity_eq_sum_sq (I := CylModel) G p s B hinv T]
  rfl

/-- Manuscript radial bound `g_*(∂_x, ∂_x) = V ≥ 1` and dual `|dx|_{g_*}^2 = V⁻¹ ≤ 1`. -/
theorem slowReference_radial_ge_one (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (p : Cyl) :
    1 ≤ (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1).inner p (0, 1) (0, 1) := by
  erw [slowReferenceDoublyWarpedMetric_inner, slowReferenceCoeff_radial]
  exact one_le_slowReferenceV (x := p.2) ha ha' hlam hlam1

theorem slowReference_dx_normSq_le_one (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (p : Cyl) :
    normSq0S (I := CylModel) (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) p 1
        (duSec slowHeightFun contMDiff_slowHeightFun p) ≤ 1 := by
  rw [normSq0S_eq_sum_slowCylFrame]
  have h1 : ∀ idx : Fin 1 → Fin 3,
      (duSec slowHeightFun contMDiff_slowHeightFun p
        (fun r => slowCylFrame a lam ha ha' hlam hlam1 p (idx r))) ^ 2 =
      if idx 0 = 0 then (slowReferenceV a lam p.2)⁻¹ else 0 := by
    intro idx
    have heq : (fun r : Fin 1 => slowCylFrame a lam ha ha' hlam hlam1 p (idx r)) =
        ![slowCylFrame a lam ha ha' hlam hlam1 p (idx 0)] := by
      funext r; fin_cases r; rfl
    rw [heq, duSec_slowHeightFun]
    refine Fin.cases ?_ ?_ (idx 0)
    · rw [slowCylFrame_zero]
      simp only [↓reduceIte, inv_pow,
        Real.sq_sqrt (le_trans zero_le_one (one_le_slowReferenceV (x := p.2) ha ha' hlam hlam1))]
    · intro i
      rw [slowCylFrame_succ]
      simp
  have hsum : (∑ idx : Fin 1 → Fin 3,
      (duSec slowHeightFun contMDiff_slowHeightFun p
        (fun r => slowCylFrame a lam ha ha' hlam hlam1 p (idx r))) ^ 2) =
      (slowReferenceV a lam p.2)⁻¹ := by
    trans ∑ k : Fin 3, if k = 0 then (slowReferenceV a lam p.2)⁻¹ else 0
    · exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _
        (fun k : Fin 3 => if k = 0 then (slowReferenceV a lam p.2)⁻¹ else 0)
        (fun idx => h1 idx)
    · simp
  rw [hsum]
  exact inv_le_one_of_one_le₀ (one_le_slowReferenceV (x := p.2) ha ha' hlam hlam1)

/-- Pointwise bound `|∇² x|_{g_*} ≤ C √(a / U)`. -/
theorem hessianNorm_slowReference_le (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (p : Cyl) :
    hessianNorm (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1)
        slowHeightFun p ≤
      12 * Real.sqrt (a / slowReferenceU a lam p.2) := by
  let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
  let B := slowCylFrame a lam ha ha' hlam hlam1 p
  let x := p.2
  have hV1 : 1 ≤ slowReferenceV a lam x := one_le_slowReferenceV ha ha' hlam hlam1
  have hVpos : 0 < slowReferenceV a lam x := lt_of_lt_of_le zero_lt_one hV1
  have hUpos : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
  have hHess_eq : ∀ v w : TangentSpace CylModel p,
      hessianTensorAt (I := CylModel) G slowHeightFun p ![v, w] =
        (-deriv (slowReferenceV a lam) x / (2 * slowReferenceV a lam x)) * v.2 * w.2 +
          (deriv (slowReferenceU a lam) x / (2 * slowReferenceV a lam x)) *
            sphereGS p.1 v.1 w.1 := by
    intro v w
    rw [hessianTensorAt_eq_covStep_duSec G slowHeightFun contMDiff_slowHeightFun p,
      slow_covStep_duSec_apply_vec]
    exact hessFun_slowReference_height a lam ha ha' hlam hlam1 p v w
  have hns : normSq0S (I := CylModel) G p 2 (hessianTensorAt (I := CylModel) G slowHeightFun p) =
      (-deriv (slowReferenceV a lam) x / (2 * (slowReferenceV a lam x) ^ 2)) ^ 2 +
        2 * (deriv (slowReferenceU a lam) x /
          (2 * slowReferenceV a lam x * slowReferenceU a lam x)) ^ 2 := by
    rw [normSq0S_eq_sum_slowCylFrame]
    have hidx : ∀ idx : Fin 2 → Fin 3,
        (hessianTensorAt (I := CylModel) G slowHeightFun p
          (fun r => B (idx r))) ^ 2 =
        if idx 0 = 0 ∧ idx 1 = 0 then
          (-deriv (slowReferenceV a lam) x / (2 * (slowReferenceV a lam x) ^ 2)) ^ 2
        else if idx 0 = 1 ∧ idx 1 = 1 then
          (deriv (slowReferenceU a lam) x /
            (2 * slowReferenceV a lam x * slowReferenceU a lam x)) ^ 2
        else if idx 0 = 2 ∧ idx 1 = 2 then
          (deriv (slowReferenceU a lam) x /
            (2 * slowReferenceV a lam x * slowReferenceU a lam x)) ^ 2
        else 0 := by
      have hsqV : Real.sqrt (slowReferenceV a lam x) ^ 2 = slowReferenceV a lam x :=
        Real.sq_sqrt hVpos.le
      have hsqU : Real.sqrt (slowReferenceU a lam x) ^ 2 = slowReferenceU a lam x :=
        Real.sq_sqrt hUpos.le
      have hB0 : B 0 = ((0 : TangentSpace (𝓡 2) p.1),
          (Real.sqrt (slowReferenceV a lam x))⁻¹) :=
        slowCylFrame_zero a lam ha ha' hlam hlam1 p
      have hB1 : B 1 = ((Real.sqrt (slowReferenceU a lam x))⁻¹ • slowSphereFrame p.1 0,
          (0 : ℝ)) :=
        slowCylFrame_succ a lam ha ha' hlam hlam1 p 0
      have hB2 : B 2 = ((Real.sqrt (slowReferenceU a lam x))⁻¹ • slowSphereFrame p.1 1,
          (0 : ℝ)) :=
        slowCylFrame_succ a lam ha ha' hlam hlam1 p 1
      have hmat : ∀ k0 k1 : Fin 3,
          (hessianTensorAt (I := CylModel) G slowHeightFun p ![B k0, B k1]) ^ 2 =
          if k0 = 0 ∧ k1 = 0 then
            (-deriv (slowReferenceV a lam) x / (2 * (slowReferenceV a lam x) ^ 2)) ^ 2
          else if k0 = 1 ∧ k1 = 1 then
            (deriv (slowReferenceU a lam) x /
              (2 * slowReferenceV a lam x * slowReferenceU a lam x)) ^ 2
          else if k0 = 2 ∧ k1 = 2 then
            (deriv (slowReferenceU a lam) x /
              (2 * slowReferenceV a lam x * slowReferenceU a lam x)) ^ 2
          else 0 := by
        intro k0 k1
        rw [hHess_eq]
        fin_cases k0 <;> fin_cases k1 <;> dsimp
        · rw [hB0]; erw [sphereGS_eq_cylinderSphereMetric]
          dsimp only; rw [smInner_zero_left]
          simp only [mul_zero, add_zero]
          congr 1; field_simp [hVpos.ne']; rw [hsqV]
        · rw [hB0, hB1]; erw [sphereGS_eq_cylinderSphereMetric]
          dsimp only; rw [smInner_zero_left]; simp
        · rw [hB0, hB2]; erw [sphereGS_eq_cylinderSphereMetric]
          dsimp only; rw [smInner_zero_left]; simp
        · rw [hB1, hB0]; erw [sphereGS_eq_cylinderSphereMetric]
          dsimp only; rw [smInner_zero_right]; simp
        · rw [hB1]; erw [sphereGS_eq_cylinderSphereMetric]
          dsimp only
          have hs1 : cylinderSphereMetric.inner p.1
              ((Real.sqrt (slowReferenceU a lam x))⁻¹ • slowSphereFrame p.1 0)
              ((Real.sqrt (slowReferenceU a lam x))⁻¹ • slowSphereFrame p.1 0) =
              (slowReferenceU a lam x)⁻¹ := by
            rw [smInner_smul_left, smInner_smul_right,
              slowSphereFrame_orthonormal p.1 0 0]
            simp only [↓reduceIte, mul_one, ← mul_inv, Real.mul_self_sqrt hUpos.le]
          rw [hs1]
          simp only [mul_zero, zero_add]
          congr 1; field_simp [hVpos.ne', hUpos.ne']
        · rw [hB1, hB2]; erw [sphereGS_eq_cylinderSphereMetric]
          dsimp only
          rw [smInner_smul_left, smInner_smul_right,
            slowSphereFrame_orthonormal p.1 0 1]
          simp
        · rw [hB2, hB0]; erw [sphereGS_eq_cylinderSphereMetric]
          dsimp only; rw [smInner_zero_right]; simp
        · rw [hB2, hB1]; erw [sphereGS_eq_cylinderSphereMetric]
          dsimp only
          rw [smInner_smul_left, smInner_smul_right,
            slowSphereFrame_orthonormal p.1 1 0]
          simp
        · rw [hB2]; erw [sphereGS_eq_cylinderSphereMetric]
          dsimp only
          have hs2 : cylinderSphereMetric.inner p.1
              ((Real.sqrt (slowReferenceU a lam x))⁻¹ • slowSphereFrame p.1 1)
              ((Real.sqrt (slowReferenceU a lam x))⁻¹ • slowSphereFrame p.1 1) =
              (slowReferenceU a lam x)⁻¹ := by
            rw [smInner_smul_left, smInner_smul_right,
              slowSphereFrame_orthonormal p.1 1 1]
            simp only [↓reduceIte, mul_one, ← mul_inv, Real.mul_self_sqrt hUpos.le]
          rw [hs2]
          simp only [mul_zero, zero_add]
          congr 1; field_simp [hVpos.ne', hUpos.ne']
      intro idx
      have heq : (fun r : Fin 2 => B (idx r)) = ![B (idx 0), B (idx 1)] := by
        funext r; fin_cases r <;> rfl
      rw [heq]
      exact hmat (idx 0) (idx 1)
    have he := Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _
      (fun q : Fin 3 × Fin 3 =>
        if q.1 = 0 ∧ q.2 = 0 then
          (-deriv (slowReferenceV a lam) x / (2 * (slowReferenceV a lam x) ^ 2)) ^ 2
        else if q.1 = 1 ∧ q.2 = 1 then
          (deriv (slowReferenceU a lam) x /
            (2 * slowReferenceV a lam x * slowReferenceU a lam x)) ^ 2
        else if q.1 = 2 ∧ q.2 = 2 then
          (deriv (slowReferenceU a lam) x /
            (2 * slowReferenceV a lam x * slowReferenceU a lam x)) ^ 2
        else 0)
      (fun idx => by simpa [finTwoArrowEquiv] using hidx idx)
    rw [he, Fintype.sum_prod_type]
    simp [Fin.sum_univ_three]
    ring
  have hax_le : a * |x| / slowReferenceU a lam x ≤ Real.sqrt (a / slowReferenceU a lam x) := by
    have h1 : a * |x| ≤ Real.sqrt a * Real.sqrt (slowReferenceU a lam x) := by
      calc a * |x| = Real.sqrt a * Real.sqrt (a * x ^ 2) := by
            rw [Real.sqrt_mul ha.le, Real.sqrt_sq_eq_abs, ← mul_assoc,
              Real.mul_self_sqrt ha.le]
        _ ≤ Real.sqrt a * Real.sqrt (slowReferenceU a lam x) :=
            mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (slowReferenceU_ge_a_sq ha ha' hlam.le x))
              (Real.sqrt_nonneg a)
    calc a * |x| / slowReferenceU a lam x
        ≤ (Real.sqrt a * Real.sqrt (slowReferenceU a lam x)) / slowReferenceU a lam x :=
          div_le_div_of_nonneg_right h1 hUpos.le
      _ = Real.sqrt a / Real.sqrt (slowReferenceU a lam x) := by
          have hsq : Real.sqrt (slowReferenceU a lam x) ^ 2 = slowReferenceU a lam x :=
            Real.sq_sqrt hUpos.le
          have hsq_pos : 0 < Real.sqrt (slowReferenceU a lam x) := Real.sqrt_pos.mpr hUpos
          field_simp [hsq_pos.ne']
          rw [hsq]
      _ = Real.sqrt (a / slowReferenceU a lam x) := (Real.sqrt_div ha.le _).symm
  have hV'_bound : |-deriv (slowReferenceV a lam) x / (2 * (slowReferenceV a lam x) ^ 2)| ^ 2 ≤
      a / slowReferenceU a lam x := by
    have hV'_le : |deriv (slowReferenceV a lam) x| ≤
        2 * Real.sqrt (a / slowReferenceU a lam x) := by
      by_cases hx0 : x = 0
      · rw [hx0, deriv_slowReferenceV_eq_rational ha ha' hlam 0]
        simp only [mul_zero, zero_mul, zero_div, abs_zero]
        positivity
      · have hnx := slowReference_neg_x_deriv_V_le ha ha' hlam hlam1 x
        have hnx0 := slowReference_neg_x_deriv_V_nonneg ha ha' hlam hlam1 x
        have hxpos : 0 < |x| := abs_pos.mpr hx0
        have habs_eq : |deriv (slowReferenceV a lam) x| * |x| =
            -x * deriv (slowReferenceV a lam) x := by
          calc |deriv (slowReferenceV a lam) x| * |x|
              = |-x| * |deriv (slowReferenceV a lam) x| := by rw [abs_neg, mul_comm]
            _ = |-x * deriv (slowReferenceV a lam) x| := (abs_mul _ _).symm
            _ = -x * deriv (slowReferenceV a lam) x := abs_of_nonneg hnx0
        have hdiv : |deriv (slowReferenceV a lam) x| ≤
            (16 * a / (1 - 2 * a)) * (a * |x| / slowReferenceU a lam x) := by
          calc |deriv (slowReferenceV a lam) x|
              = (|deriv (slowReferenceV a lam) x| * |x|) / |x| :=
                (mul_div_cancel_right₀ _ hxpos.ne').symm
            _ = (-x * deriv (slowReferenceV a lam) x) / |x| := by rw [habs_eq]
            _ ≤ ((16 * a / (1 - 2 * a)) * (a * x ^ 2 / slowReferenceU a lam x)) / |x| :=
                div_le_div_of_nonneg_right hnx hxpos.le
            _ = (16 * a / (1 - 2 * a)) * (a * |x| / slowReferenceU a lam x) := by
                have hxsq : x ^ 2 = |x| * |x| := by rw [← sq_abs, sq]
                rw [hxsq]
                field_simp [hxpos.ne', hUpos.ne']
        have hpref : 16 * a / (1 - 2 * a) ≤ 2 := by
          have hc : 0 < 1 - 2 * a := by linarith
          rw [div_le_iff₀ hc]
          linarith
        calc |deriv (slowReferenceV a lam) x|
            ≤ (16 * a / (1 - 2 * a)) * (a * |x| / slowReferenceU a lam x) := hdiv
          _ ≤ 2 * Real.sqrt (a / slowReferenceU a lam x) :=
              mul_le_mul hpref hax_le (div_nonneg (by positivity) hUpos.le) (by norm_num)
    have hV2 : 2 ≤ 2 * (slowReferenceV a lam x) ^ 2 := by nlinarith [hV1]
    have hterm : |-deriv (slowReferenceV a lam) x / (2 * (slowReferenceV a lam x) ^ 2)| ≤
        Real.sqrt (a / slowReferenceU a lam x) := by
      rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * (slowReferenceV a lam x) ^ 2)]
      calc |deriv (slowReferenceV a lam) x| / (2 * (slowReferenceV a lam x) ^ 2)
          ≤ (2 * Real.sqrt (a / slowReferenceU a lam x)) / 2 :=
            div_le_div₀ (by positivity) hV'_le (by positivity) hV2
        _ = Real.sqrt (a / slowReferenceU a lam x) := by ring
    calc |-deriv (slowReferenceV a lam) x / (2 * (slowReferenceV a lam x) ^ 2)| ^ 2
        ≤ (Real.sqrt (a / slowReferenceU a lam x)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hterm 2
      _ = a / slowReferenceU a lam x := Real.sq_sqrt (div_nonneg ha.le hUpos.le)
  have hU'_bound :
      |deriv (slowReferenceU a lam) x / (2 * slowReferenceV a lam x * slowReferenceU a lam x)| ^ 2 ≤
        a / slowReferenceU a lam x := by
    have hterm : |deriv (slowReferenceU a lam) x /
        (2 * slowReferenceV a lam x * slowReferenceU a lam x)| ≤
        Real.sqrt (a / slowReferenceU a lam x) := by
      rw [deriv_slowReferenceU, abs_div, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ha,
        abs_of_pos (by positivity : 0 < 2 * slowReferenceV a lam x * slowReferenceU a lam x)]
      calc (2 * a * |x|) / (2 * slowReferenceV a lam x * slowReferenceU a lam x)
          = (a * |x| / slowReferenceU a lam x) / slowReferenceV a lam x := by
            field_simp [hVpos.ne', hUpos.ne']
        _ ≤ Real.sqrt (a / slowReferenceU a lam x) / 1 :=
            div_le_div₀ (Real.sqrt_nonneg _) hax_le zero_lt_one hV1
        _ = Real.sqrt (a / slowReferenceU a lam x) := div_one _
    calc |deriv (slowReferenceU a lam) x /
            (2 * slowReferenceV a lam x * slowReferenceU a lam x)| ^ 2
        ≤ (Real.sqrt (a / slowReferenceU a lam x)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hterm 2
      _ = a / slowReferenceU a lam x := Real.sq_sqrt (div_nonneg ha.le hUpos.le)
  have hns_le : normSq0S (I := CylModel) G p 2
      (hessianTensorAt (I := CylModel) G slowHeightFun p) ≤
      12 ^ 2 * (a / slowReferenceU a lam x) := by
    rw [hns, ← sq_abs (-deriv (slowReferenceV a lam) x / (2 * (slowReferenceV a lam x) ^ 2)),
      ← sq_abs (deriv (slowReferenceU a lam) x /
        (2 * slowReferenceV a lam x * slowReferenceU a lam x))]
    nlinarith [div_nonneg ha.le hUpos.le]
  calc hessianNorm G slowHeightFun p
      = Real.sqrt (normSq0S (I := CylModel) G p 2
          (hessianTensorAt (I := CylModel) G slowHeightFun p)) := rfl
    _ ≤ Real.sqrt (12 ^ 2 * (a / slowReferenceU a lam x)) := Real.sqrt_le_sqrt hns_le
    _ = 12 * Real.sqrt (a / slowReferenceU a lam x) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- The canonical unit radial `1`-form `θ = √V dx` on `(Cyl, slowReferenceDoublyWarpedMetric)`. -/
def slowRadForm (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) 1 :=
  tensor0SFieldSmulByFun (∞ : WithTop ℕ∞)
    (fun q : Cyl => Real.sqrt (slowReferenceV a lam q.2))
    (((contMDiff_iff_contDiff.mpr ((contDiff_slowReferenceV ha ha' hlam).sqrt
      fun _ => (lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)).ne'))).comp
      contMDiff_snd)
    (duSec slowHeightFun contMDiff_slowHeightFun)

@[simp] lemma slowRadForm_apply (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (p : Cyl) (v : TangentSpace CylModel p) :
    slowRadForm a lam ha ha' hlam hlam1 p ![v] =
      Real.sqrt (slowReferenceV a lam p.2) * v.2 := by
  change (Real.sqrt (slowReferenceV a lam p.2) •
    duSec slowHeightFun contMDiff_slowHeightFun p) ![v] = _
  rw [smul_apply, smul_eq_mul, duSec_slowHeightFun]

/-- The spherical `(0, 2)`-tensor `η = g_* - θ ⊗ θ = U g_S` on `Cyl`. -/
def slowSphTensor (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) 2 :=
  let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
  let θ := slowRadForm a lam ha ha' hlam hlam1
  Tensor0SBundle.metricTensorField (I := CylModel) G -
    tensor0SFieldProduct (∞ : WithTop ℕ∞) θ θ

@[simp] lemma slowSphTensor_apply (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (p : Cyl) (v w : TangentSpace CylModel p) :
    slowSphTensor a lam ha ha' hlam hlam1 p ![v, w] =
      slowReferenceU a lam p.2 * sphereGS p.1 v.1 w.1 := by
  let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
  let θ := slowRadForm a lam ha ha' hlam hlam1
  change (Tensor0SBundle.metricTensorField (I := CylModel) G p) ![v, w] -
    (tensor0SFieldProduct (∞ : WithTop ℕ∞) θ θ p) ![v, w] = _
  rw [Tensor0SBundle.metricTensorField_apply]
  have hprod : (tensor0SFieldProduct (∞ : WithTop ℕ∞) θ θ p) ![v, w] =
      θ p ![v] * θ p ![w] := by
    rw [tensor0SField_product_apply]
    have h1 : (![v, w] ∘ Fin.castAdd 1) = ![v] := by
      funext r; fin_cases r; rfl
    have h2 : (![v, w] ∘ Fin.natAdd 1) = ![w] := by
      funext r; fin_cases r; rfl
    rw [h1, h2]
  rw [hprod, slowRadForm_apply, slowRadForm_apply,
    slowReferenceDoublyWarpedMetric_inner]
  rw [slowReferenceCoeff_apply]
  have hV : Real.sqrt (slowReferenceV a lam p.2) * Real.sqrt (slowReferenceV a lam p.2) =
      slowReferenceV a lam p.2 :=
    Real.mul_self_sqrt (le_trans zero_le_one (one_le_slowReferenceV ha ha' hlam hlam1))
  calc slowReferenceV a lam p.2 * (v.2 * w.2) + slowReferenceU a lam p.2 * sphereGS p.1 v.1 w.1 -
        (Real.sqrt (slowReferenceV a lam p.2) * v.2) *
          (Real.sqrt (slowReferenceV a lam p.2) * w.2)
      = (slowReferenceV a lam p.2 -
          Real.sqrt (slowReferenceV a lam p.2) * Real.sqrt (slowReferenceV a lam p.2)) *
          (v.2 * w.2) +
        slowReferenceU a lam p.2 * sphereGS p.1 v.1 w.1 := by ring
    _ = slowReferenceU a lam p.2 * sphereGS p.1 v.1 w.1 := by rw [hV]; ring

lemma duSec_comp_height (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    let hcoeff : ContMDiff CylModel 𝓘(ℝ, ℝ) ∞
        (fun q : Cyl => (Real.sqrt (slowReferenceV a lam q.2))⁻¹ * deriv φ q.2) :=
      ((contMDiff_iff_contDiff.mpr
        (((contDiff_slowReferenceV ha ha' hlam).sqrt
          fun _ => (lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)).ne').inv
          fun _ => (Real.sqrt_pos.mpr
            (lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1))).ne')).mul
        (contMDiff_iff_contDiff.mpr (contDiff_infty_iff_deriv.mp hφ).2)).comp contMDiff_snd
    duSec (I := CylModel) (fun q : Cyl => φ q.2)
        ((contMDiff_iff_contDiff.mpr hφ).comp contMDiff_snd) =
      tensor0SFieldSmulByFun (∞ : WithTop ℕ∞)
        (fun q : Cyl => (Real.sqrt (slowReferenceV a lam q.2))⁻¹ * deriv φ q.2)
        hcoeff
        (slowRadForm a lam ha ha' hlam hlam1) := by
  intro hcoeff
  refine DFunLike.ext _ _ fun p => ?_
  apply Tensor0SBundle.tensor0SSpace_ext 1 p
  intro v
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [hv]
  have hrhs : (tensor0SFieldSmulByFun (∞ : WithTop ℕ∞)
        (fun q : Cyl => (Real.sqrt (slowReferenceV a lam q.2))⁻¹ * deriv φ q.2) hcoeff
        (slowRadForm a lam ha ha' hlam hlam1) p) ![v 0] =
      ((Real.sqrt (slowReferenceV a lam p.2))⁻¹ * deriv φ p.2) *
        (slowRadForm a lam ha ha' hlam hlam1 p ![v 0]) := rfl
  rw [slow_duSec_apply_vec, hrhs, slowRadForm_apply]
  have hmf : mvfderiv (I := CylModel) (fun q : Cyl => φ q.2) p (v 0) =
      deriv φ p.2 * (v 0).2 := by
    have hcomp := ((contMDiff_iff_contDiff.mpr hφ).mdifferentiable (by simp) p.2).hasMFDerivAt.comp
      p (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) p)
    rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv]
    change mfderiv CylModel 𝓘(ℝ, ℝ) (φ ∘ Prod.snd) p (v 0) = _
    rw [hcomp.mfderiv]
    have hds := (hφ.differentiable (by simp) p.2).hasDerivAt
    erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      slow_mfderiv_real_apply hds]
    rfl
  rw [hmf]
  have hsq_pos : 0 < Real.sqrt (slowReferenceV a lam p.2) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1))
  field_simp [hsq_pos.ne']

lemma covStep_smulByFun
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (α : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    covStep (I := I) g s (tensor0SFieldSmulByFun (∞ : WithTop ℕ∞) φ hφ α) =
      Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (finCongr (Nat.add_comm 1 s))
          (tensor0SFieldProduct (∞ : WithTop ℕ∞) (duSec (I := I) φ hφ) α) +
        tensor0SFieldSmulByFun (∞ : WithTop ℕ∞) φ hφ (covStep (I := I) g s α) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    change IsManifold I ∞ M; infer_instance
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine DFunLike.ext _ _ fun x => ?_
  apply Tensor0SBundle.tensor0SSpace_ext (s + 1) x
  intro v
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (v 0)
  have hV : ∀ q : Fin s, ∃ Vq : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _),
      Vq x = v q.succ := fun q =>
    ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x
      (v q.succ)
  choose V hVx using hV
  have hv_eq : v = Fin.cons (X x) (fun q => V q x) := by
    funext i
    refine Fin.cases (by simp [hX]) (fun q => by simp [hVx q]) i
  rw [hv_eq, covStep_apply, totalNabla0SFun_apply_section]
  dsimp only [ContMDiffSection.coe_add, Pi.add_apply]
  rw [add_apply, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply, tensor0SField_product_apply, duSec_apply]
  have hidx0 : (finCongr (Nat.add_comm 1 s)) (Fin.castAdd s (0 : Fin 1)) = 0 := by
    ext; simp
  have hleft1 : (fun i : Fin 1 => Fin.cons (α := fun _ : Fin (s + 1) => TangentSpace I x)
      (X x) (fun q => V q x) ((finCongr (Nat.add_comm 1 s)) (Fin.castAdd s i))) =
      fun _ => X x := by
    funext r
    rw [Fin.eq_zero r, hidx0, Fin.cons_zero]
  have hright1 : (fun x_1 : Fin s =>
      Fin.cons (α := fun _ : Fin (s + 1) => TangentSpace I x) (X x) (fun q => V q x)
        ((finCongr (Nat.add_comm 1 s)) (Fin.natAdd 1 x_1))) = fun q => V q x := by
    funext q
    have hidx : (finCongr (Nat.add_comm 1 s)) (Fin.natAdd 1 q) = q.succ := by
      ext; simp
    simp [hidx]
  dsimp only [Function.comp_def]
  rw [hleft1, hright1, differential1FormFun_apply_eq_mvfderiv,
    nabla0SFun_eval_smooth_slots (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)]
  simp only [tensor0SField_smulByFun_apply, Tensor0SSpace.smul_apply, smul_eq_mul]
  have hαV_cd : ContMDiff I 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) (fun y => α y (fun q => V q y)) :=
    TensorMultilinear.contMDiff_tensor0SField_apply (I := I) (M := M) α V
  have hmul : mvfderiv (I := I) (fun y => φ y * α y (fun q => V q y)) x (X x) =
      mvfderiv (I := I) φ x (X x) * α x (fun q => V q x) +
        φ x * mvfderiv (I := I) (fun y => α y (fun q => V q y)) x (X x) := by
    have hmv := Geometry.Operator.mvfderiv_mul (I := I)
      (f := φ) (h := fun y => α y (fun q => V q y)) (X x)
      (hφ.mdifferentiable (by simp) x) (hαV_cd.mdifferentiable (by simp) x)
    linarith [hmv]
  rw [hmul, covStep_apply, totalNabla0SFun_apply_section,
    nabla0SFun_eval_smooth_slots (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M),
    ← Finset.mul_sum]
  ring

/-- Exact covariant derivative of `θ`: `∇^{g_*} θ = h • η`, where `h = U' / (2 U √V)`. -/
theorem covStep_slowRadForm (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    let hφ : ContMDiff CylModel 𝓘(ℝ, ℝ) ∞
        (fun q : Cyl => deriv (slowReferenceU a lam) q.2 /
          (2 * slowReferenceU a lam q.2 * Real.sqrt (slowReferenceV a lam q.2))) :=
      (contMDiff_iff_contDiff.mpr
        (slowWeightFam_connectionH.contDiff ha ha' hlam hlam1)).comp contMDiff_snd
    covStep (I := CylModel) (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) 1
        (slowRadForm a lam ha ha' hlam hlam1) =
      tensor0SFieldSmulByFun (∞ : WithTop ℕ∞) _ hφ (slowSphTensor a lam ha ha' hlam hlam1) := by
  intro hφ
  let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
  let sV : Cyl → ℝ := fun q => Real.sqrt (slowReferenceV a lam q.2)
  have hsV : ContMDiff CylModel 𝓘(ℝ, ℝ) ∞ sV :=
    (contMDiff_iff_contDiff.mpr ((contDiff_slowReferenceV ha ha' hlam).sqrt
      fun _ => (lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)).ne')).comp
      contMDiff_snd
  change covStep (I := CylModel) G 1
      (tensor0SFieldSmulByFun (∞ : WithTop ℕ∞) sV hsV
        (duSec slowHeightFun contMDiff_slowHeightFun)) = _
  rw [covStep_smulByFun]
  refine DFunLike.ext _ _ fun p => ?_
  apply Tensor0SBundle.tensor0SSpace_ext 2 p
  intro v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  have hVpos : 0 < slowReferenceV a lam p.2 :=
    lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)
  have hUpos : 0 < slowReferenceU a lam p.2 := slowReferenceU_pos ha ha' hlam
  have hsqV : Real.sqrt (slowReferenceV a lam p.2) * Real.sqrt (slowReferenceV a lam p.2) =
      slowReferenceV a lam p.2 := Real.mul_self_sqrt hVpos.le
  have hsqV_pos : 0 < Real.sqrt (slowReferenceV a lam p.2) := Real.sqrt_pos.mpr hVpos
  have h1 : (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (finCongr (Nat.add_comm 1 1))
      (tensor0SFieldProduct (∞ : WithTop ℕ∞) (duSec sV hsV)
        (duSec slowHeightFun contMDiff_slowHeightFun)) p) ![v 0, v 1] =
      (deriv (slowReferenceV a lam) p.2 / (2 * Real.sqrt (slowReferenceV a lam p.2))) *
        (v 0).2 * (v 1).2 := by
    rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
      tensor0SField_product_apply]
    change ((duSec sV hsV) p) (![v 0, v 1] ∘ finCongr (Nat.add_comm 1 1) ∘ Fin.castAdd 1) *
      ((duSec slowHeightFun contMDiff_slowHeightFun) p)
        (![v 0, v 1] ∘ finCongr (Nat.add_comm 1 1) ∘ Fin.natAdd 1) = _
    have hl : (fun i : Fin 1 => ![v 0, v 1] ((finCongr (Nat.add_comm 1 1)) (Fin.castAdd 1 i))) =
        ![v 0] := by
      funext r; fin_cases r; rfl
    have hr : (fun i : Fin 1 => ![v 0, v 1] ((finCongr (Nat.add_comm 1 1)) (Fin.natAdd 1 i))) =
        ![v 1] := by
      funext r; fin_cases r; rfl
    dsimp only [Function.comp_def]
    change ((duSec sV hsV) p) _ * ((duSec slowHeightFun contMDiff_slowHeightFun) p) _ = _
    rw [hl, hr, slow_duSec_apply_vec, duSec_slowHeightFun]
    have hdsV : mvfderiv (I := CylModel) sV p (v 0) =
        (deriv (slowReferenceV a lam) p.2 / (2 * Real.sqrt (slowReferenceV a lam p.2))) *
          (v 0).2 := by
      have hdV := ((contDiff_slowReferenceV ha ha' hlam).differentiable (by simp) p.2).hasDerivAt
      have hds := hdV.sqrt hVpos.ne'
      have hsqrt_cd : ContDiff ℝ ∞ (fun x => Real.sqrt (slowReferenceV a lam x)) :=
        (contDiff_slowReferenceV ha ha' hlam).sqrt
          fun _ => (lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)).ne'
      have hcomp :=
        ((contMDiff_iff_contDiff.mpr hsqrt_cd).mdifferentiable (by simp) p.2).hasMFDerivAt.comp
          p (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) p)
      rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv]
      change mfderiv CylModel 𝓘(ℝ, ℝ)
          ((fun x => Real.sqrt (slowReferenceV a lam x)) ∘ Prod.snd) p (v 0) = _
      rw [hcomp.mfderiv]
      erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        slow_mfderiv_real_apply hds]
      change (deriv (slowReferenceV a lam) p.2 * (2 * Real.sqrt (slowReferenceV a lam p.2))⁻¹) *
        (v 0).2 = _
      ring
    rw [hdsV]
  have h2 : (tensor0SFieldSmulByFun (∞ : WithTop ℕ∞) sV hsV
      (covStep (I := CylModel) G 1 (duSec slowHeightFun contMDiff_slowHeightFun)) p) ![v 0, v 1] =
      Real.sqrt (slowReferenceV a lam p.2) *
        ((-deriv (slowReferenceV a lam) p.2 / (2 * slowReferenceV a lam p.2)) * (v 0).2 * (v 1).2 +
          (deriv (slowReferenceU a lam) p.2 / (2 * slowReferenceV a lam p.2)) *
            sphereGS p.1 (v 0).1 (v 1).1) := by
    change sV p *
      (covStep (I := CylModel) G 1 (duSec slowHeightFun contMDiff_slowHeightFun) p ![v 0, v 1]) = _
    rw [slow_covStep_duSec_apply_vec, hessFun_slowReference_height]
  change ((Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (finCongr (Nat.add_comm 1 1))
      (tensor0SFieldProduct (∞ : WithTop ℕ∞) (duSec sV hsV)
        (duSec slowHeightFun contMDiff_slowHeightFun)) p) ![v 0, v 1] +
      (tensor0SFieldSmulByFun (∞ : WithTop ℕ∞) sV hsV
        (covStep (I := CylModel) G 1 (duSec slowHeightFun contMDiff_slowHeightFun)) p)
        ![v 0, v 1]) = _
  rw [h1, h2]
  change _ = (deriv (slowReferenceU a lam) p.2 /
      (2 * slowReferenceU a lam p.2 * Real.sqrt (slowReferenceV a lam p.2))) *
        slowSphTensor a lam ha ha' hlam hlam1 p ![v 0, v 1]
  rw [slowSphTensor_apply]
  field_simp [hVpos.ne', hUpos.ne', hsqV_pos.ne']
  rw [Real.sq_sqrt hVpos.le]
  ring

lemma slow_covStep_product
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {s q : ℕ}
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) q) :
    covStep (I := I) g (s + q) (tensor0SFieldProduct (∞ : WithTop ℕ∞) A B) =
      Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (leibnizLeftEquiv s q)
          (tensor0SFieldProduct (∞ : WithTop ℕ∞) (covStep (I := I) g s A) B) +
        Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (leibnizRightEquiv s q)
          (tensor0SFieldProduct (∞ : WithTop ℕ∞) A (covStep (I := I) g q B)) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : IsManifold I 2 M :=
    IsManifold.of_le (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  exact DifferentialGeometry.Tensor0SBundle.totalNabla0SRealizes_unique
    (iterCov_realizes (I := I) g (tensor0SFieldProduct (∞ : WithTop ℕ∞) A B) 0)
    (nabla0S_product_realizes (I := I) (leviCivitaConnection (I := I) g) A B _ _
      (iterCov_realizes (I := I) g A 0) (iterCov_realizes (I := I) g B 0))

/-- Exact covariant derivative of `η = g_* - θ ⊗ θ`:
`∇^{g_*} η = -(h • η ⊗ θ + θ ⊗ h • η)` (permuted via Leibniz equivalences). -/
theorem covStep_slowSphTensor (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
    let θ := slowRadForm a lam ha ha' hlam hlam1
    let dθ := covStep (I := CylModel) G 1 θ
    covStep (I := CylModel) G 2 (slowSphTensor a lam ha ha' hlam hlam1) =
      -(Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (leibnizLeftEquiv 1 1)
          (tensor0SFieldProduct (∞ : WithTop ℕ∞) dθ θ) +
        Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (leibnizRightEquiv 1 1)
          (tensor0SFieldProduct (∞ : WithTop ℕ∞) θ dθ)) := by
  intro G θ dθ
  have hmetric : covStep (I := CylModel) G 2
      (Tensor0SBundle.metricTensorField (I := CylModel) G) = 0 :=
    iterCov_metric_zero (I := CylModel) G 0
  change covStep (I := CylModel) G 2
      (Tensor0SBundle.metricTensorField (I := CylModel) G -
        tensor0SFieldProduct (∞ : WithTop ℕ∞) θ θ) = _
  rw [covStep_sub, hmetric, zero_sub]
  change -(covStep (I := CylModel) G (1 + 1) (tensor0SFieldProduct (∞ : WithTop ℕ∞) θ θ)) = _
  rw [slow_covStep_product]

lemma alg_smul2 {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V → V → V → V → ℝ} (hB : IsAlgCurvForm B) (c : ℝ) (x y z w : V) :
    B x (c • y) z w = c * B x y z w := by
  rw [hB.anti_first x (c • y), hB.smul_left, hB.anti_first]; ring

lemma alg_smul3 {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V → V → V → V → ℝ} (hB : IsAlgCurvForm B) (c : ℝ) (x y z w : V) :
    B x y (c • z) w = c * B x y z w := by
  rw [hB.pair_swap, hB.smul_left, hB.pair_swap]

lemma alg_smul4 {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V → V → V → V → ℝ} (hB : IsAlgCurvForm B) (c : ℝ) (x y z w : V) :
    B x y z (c • w) = c * B x y z w := by
  rw [hB.anti_last x y z (c • w), hB.pair_swap, hB.smul_left, hB.pair_swap, hB.anti_last]; ring

/-- Constant curvature `+1/2` of the 2-sphere factor `cylinderSphereMetric = 2 • g_{S²(1)}`. -/
private lemma algCurv_diag_twoBasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    {R : V → V → V → V → ℝ} (hR : IsAlgCurvForm R) (b0 b1 : V) (K : ℝ)
    (h10 : R b0 b1 b0 b1 = K) (h01 : R b0 b1 b1 b0 = -K)
    (a0 a1 c0 c1 : ℝ) :
    R (a0 • b0 + a1 • b1) (c0 • b0 + c1 • b1) (a0 • b0 + a1 • b1) (c0 • b0 + c1 • b1) =
      K * (a0 * c1 - a1 * c0) ^ 2 := by
  have h_exp : ∀ w : V,
      R (a0 • b0 + a1 • b1) w (a0 • b0 + a1 • b1) w =
        a0 ^ 2 * R b0 w b0 w + 2 * a0 * a1 * R b0 w b1 w + a1 ^ 2 * R b1 w b1 w := by
    intro w
    simp only [hR.add_left, hR.add_three, hR.smul_left, alg_smul3 hR]
    rw [hR.pair_swap b1 w b0 w]
    ring
  have h0 : R b0 (c0 • b0 + c1 • b1) b0 (c0 • b0 + c1 • b1) = c1 ^ 2 * K := by
    simp only [hR.add_two, hR.add_four, alg_smul2 hR, alg_smul4 hR]
    have hz0 : R b0 b0 b0 b0 = 0 := by linarith [hR.anti_first b0 b0 b0 b0]
    have hz01 : R b0 b0 b0 b1 = 0 := by linarith [hR.anti_first b0 b0 b0 b1]
    have hz10 : R b0 b1 b0 b0 = 0 := by linarith [hR.anti_last b0 b1 b0 b0]
    rw [hz0, hz01, hz10, h10]
    ring
  have h1 : R b1 (c0 • b0 + c1 • b1) b1 (c0 • b0 + c1 • b1) = c0 ^ 2 * K := by
    simp only [hR.add_two, hR.add_four, alg_smul2 hR, alg_smul4 hR]
    have hz1 : R b1 b1 b1 b1 = 0 := by linarith [hR.anti_first b1 b1 b1 b1]
    have hz10 : R b1 b1 b1 b0 = 0 := by linarith [hR.anti_first b1 b1 b1 b0]
    have hz01 : R b1 b0 b1 b1 = 0 := by linarith [hR.anti_last b1 b0 b1 b1]
    have h1010 : R b1 b0 b1 b0 = K := by
      rw [hR.anti_first, hR.anti_last]; linarith [h10]
    rw [hz1, hz10, hz01, h1010]
    ring
  have hm : R b0 (c0 • b0 + c1 • b1) b1 (c0 • b0 + c1 • b1) = -(c0 * c1 * K) := by
    simp only [hR.add_two, hR.add_four, alg_smul2 hR, alg_smul4 hR]
    have hz00 : R b0 b0 b1 b0 = 0 := by linarith [hR.anti_first b0 b0 b1 b0]
    have hz01 : R b0 b0 b1 b1 = 0 := by linarith [hR.anti_first b0 b0 b1 b1]
    have hz11 : R b0 b1 b1 b1 = 0 := by linarith [hR.anti_last b0 b1 b1 b1]
    rw [hz00, hz01, hz11, h01]
    ring
  rw [h_exp, h0, h1, hm]
  ring

theorem metricRm04At_cylinderSphereMetric (p : WarpedCylinderSphere)
    (u v w t : TangentSpace (𝓡 2) p) :
    metricRm04StandardAt (I := 𝓡 2) cylinderSphereMetric p u v w t =
      (1 / 2 : ℝ) *
        (cylinderSphereMetric.inner p v w * cylinderSphereMetric.inner p t u -
          cylinderSphereMetric.inner p u w * cylinderSphereMetric.inner p t v) := by
  let B : (a b c d : TangentSpace (𝓡 2) p) → ℝ := fun a b c d =>
    (1 / 2 : ℝ) *
      (cylinderSphereMetric.inner p b c * cylinderSphereMetric.inner p d a -
        cylinderSphereMetric.inner p a c * cylinderSphereMetric.inner p d b)
  have hB : IsAlgCurvForm B :=
    { add_left := fun x₁ x₂ y z w => by
        simp only [B, smInner_add_left, smInner_add_right]; ring
      smul_left := fun c x y z w => by
        simp only [B, smInner_smul_left, smInner_smul_right]; ring
      anti_first := fun x y z w => by
        simp only [B]
        try rw [cylinderSphereMetric.symm p y x]
        try rw [cylinderSphereMetric.symm p z x]
        try rw [cylinderSphereMetric.symm p w x]
        try rw [cylinderSphereMetric.symm p z y]
        try rw [cylinderSphereMetric.symm p w y]
        try rw [cylinderSphereMetric.symm p w z]
        ring
      anti_last := fun x y z w => by
        simp only [B]
        try rw [cylinderSphereMetric.symm p y x]
        try rw [cylinderSphereMetric.symm p z x]
        try rw [cylinderSphereMetric.symm p w x]
        try rw [cylinderSphereMetric.symm p z y]
        try rw [cylinderSphereMetric.symm p w y]
        try rw [cylinderSphereMetric.symm p w z]
        ring
      bianchi := fun x y z w => by
        simp only [B]
        try rw [cylinderSphereMetric.symm p y x]
        try rw [cylinderSphereMetric.symm p z x]
        try rw [cylinderSphereMetric.symm p w x]
        try rw [cylinderSphereMetric.symm p z y]
        try rw [cylinderSphereMetric.symm p w y]
        try rw [cylinderSphereMetric.symm p w z]
        ring }
  have hR : IsAlgCurvForm (metricRm04StandardAt (I := 𝓡 2) cylinderSphereMetric p) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule cylinderSphereMetric p)
  have hdiag : ∀ x y : TangentSpace (𝓡 2) p,
      metricRm04StandardAt (I := 𝓡 2) cylinderSphereMetric p x y x y = B x y x y := by
    let b := Classical.choose (Tensor0SBundle.exists_orthonormal_basis
      (I := 𝓡 2) cylinderSphereMetric p)
    have hbON := Classical.choose_spec (Tensor0SBundle.exists_orthonormal_basis
      (I := 𝓡 2) cylinderSphereMetric p)
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
      exact finrank_euclideanSpace_fin
    let b2 : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p) := b.reindex (finCongr hdim)
    have hb2 : ∀ i j : Fin 2, cylinderSphereMetric.inner p (b2 i) (b2 j) =
        if i = j then (1 : ℝ) else 0 := by
      intro i j
      simpa [b2, b] using hbON ((finCongr hdim).symm i) ((finCongr hdim).symm j)
    have hsc :=
      metricScalarAt_eq_sum_metricRm04_orthonormal (I := 𝓡 2) cylinderSphereMetric p b2 hb2
    rw [metricScalarAt_cylinderSphereMetric p] at hsc
    have hR01 : metricRm04StandardAt (I := 𝓡 2) cylinderSphereMetric p
        (b2 0) (b2 1) (b2 1) (b2 0) = 1 / 2 := by
      have h00 : metricRm04StandardAt cylinderSphereMetric p (b2 0) (b2 0) (b2 0) (b2 0) = 0 :=
        metricRm04StandardAt_self_eq_zero cylinderSphereMetric p (b2 0)
      have h11 : metricRm04StandardAt cylinderSphereMetric p (b2 1) (b2 1) (b2 1) (b2 1) = 0 :=
        metricRm04StandardAt_self_eq_zero cylinderSphereMetric p (b2 1)
      have hswap : metricRm04StandardAt (I := 𝓡 2) cylinderSphereMetric p
          (b2 1) (b2 0) (b2 0) (b2 1) =
          metricRm04StandardAt (I := 𝓡 2) cylinderSphereMetric p
            (b2 0) (b2 1) (b2 1) (b2 0) := by
        rw [hR.anti_first, hR.anti_last]; ring
      have h00' : (metricRm04 cylinderSphereMetric p)
          (vec4 (b2 0) (b2 0) (b2 0) (b2 0)) = 0 := by
        rw [metricRm04_apply]; exact h00
      have h11' : (metricRm04 cylinderSphereMetric p)
          (vec4 (b2 1) (b2 1) (b2 1) (b2 1)) = 0 := by
        rw [metricRm04_apply]; exact h11
      have hswap' : (metricRm04 cylinderSphereMetric p) (vec4 (b2 1) (b2 0) (b2 0) (b2 1)) =
          (metricRm04 cylinderSphereMetric p) (vec4 (b2 0) (b2 1) (b2 1) (b2 0)) := by
        simp only [metricRm04_apply]; exact hswap
      simp only [Fin.sum_univ_two] at hsc
      erw [h00', h11', hswap'] at hsc
      have hR01' : (metricRm04 cylinderSphereMetric p)
          (vec4 (b2 0) (b2 1) (b2 1) (b2 0)) = 1 / 2 := by
        linarith
      rw [metricRm04_apply] at hR01'
      exact hR01'
    have hR10 : metricRm04StandardAt (I := 𝓡 2) cylinderSphereMetric p
        (b2 0) (b2 1) (b2 0) (b2 1) = -(1 / 2) := by
      have ha := hR.anti_last (b2 0) (b2 1) (b2 0) (b2 1)
      linarith
    intro x y
    have hx : x = b2.repr x 0 • b2 0 + b2.repr x 1 • b2 1 := by
      conv_lhs => rw [← b2.sum_repr x]
      rw [Fin.sum_univ_two]
    have hy : y = b2.repr y 0 • b2 0 + b2.repr y 1 • b2 1 := by
      conv_lhs => rw [← b2.sum_repr y]
      rw [Fin.sum_univ_two]
    rw [hx, hy]
    set x0 := b2.repr x 0
    set x1 := b2.repr x 1
    set y0 := b2.repr y 0
    set y1 := b2.repr y 1
    have hB_bilin : ∀ a₀ a₁ c₀ c₁ : ℝ,
        metricRm04StandardAt (I := 𝓡 2) cylinderSphereMetric p
          (a₀ • b2 0 + a₁ • b2 1) (c₀ • b2 0 + c₁ • b2 1)
          (a₀ • b2 0 + a₁ • b2 1) (c₀ • b2 0 + c₁ • b2 1) =
        -(1 / 2 : ℝ) * (a₀ * c₁ - a₁ * c₀) ^ 2 :=
      algCurv_diag_twoBasis hR (b2 0) (b2 1) (-(1 / 2 : ℝ)) hR10 (by linarith [hR01])
    rw [hB_bilin]
    simp only [B, smInner_add_left, smInner_add_right, smInner_smul_left, smInner_smul_right, hb2]
    norm_num
    ring
  exact hR.ext hB hdiag u v w t

/-- Exact Riemann curvature tensor of `warpedCylinderBaseMetric f hf hpos` on `ℝ × S²`. -/
private lemma baseAlgCurv_mk {S : Type*} [AddCommGroup S] [Module ℝ S]
    (KS Kr : ℝ) (hS : S → S → ℝ)
    (hS_add_l : ∀ u₁ u₂ v, hS (u₁ + u₂) v = hS u₁ v + hS u₂ v)
    (hS_smul_l : ∀ r u v, hS (r • u) v = r * hS u v)
    (hS_symm : ∀ u v, hS u v = hS v u) :
    IsAlgCurvForm (V := ℝ × S) (fun a b c d =>
      KS * (hS b.2 c.2 * hS a.2 d.2 - hS a.2 c.2 * hS b.2 d.2) +
        Kr * (a.1 * d.1 * hS b.2 c.2 - b.1 * d.1 * hS a.2 c.2 -
          a.1 * c.1 * hS b.2 d.2 + b.1 * c.1 * hS a.2 d.2)) where
  add_left x₁ x₂ y z w := by simp only [Prod.fst_add, Prod.snd_add, hS_add_l]; ring
  smul_left c x y z w := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hS_smul_l]; ring
  anti_first x y z w := by ring
  anti_last x y z w := by ring
  bianchi x y z w := by
    try rw [hS_symm y.2 x.2]
    try rw [hS_symm z.2 x.2]
    try rw [hS_symm w.2 x.2]
    try rw [hS_symm z.2 y.2]
    try rw [hS_symm w.2 y.2]
    try rw [hS_symm w.2 z.2]
    ring

private lemma metricRm04StandardAt_sphere_zero (q : WarpedCylinderSphere)
    (u v w : TangentSpace (𝓡 2) q) :
    metricRm04StandardAt (I := 𝓡 2) cylinderSphereMetric q u v w 0 = 0 := by
  rw [metricRm04At_cylinderSphereMetric]
  simp

private lemma algCurv_diag_split {V : Type*} [AddCommGroup V] [Module ℝ V]
    {R : V → V → V → V → ℝ} (hR : IsAlgCurvForm R) (e0 sa sb : V)
    (a1 b1 Haa Hbb Hab Kvv : ℝ)
    (haa : R e0 sa sa e0 = -Haa) (hbb : R e0 sb sb e0 = -Hbb)
    (hab : R e0 sb sa e0 = -Hab) (hvv : R sa sb sa sb = Kvv)
    (h3_bab : R sb sa sb e0 = 0) (h3_aba : R sa sb sa e0 = 0) :
    R (a1 • e0 + sa) (b1 • e0 + sb) (a1 • e0 + sa) (b1 • e0 + sb) =
      a1 ^ 2 * Hbb + 2 * a1 * (-b1 * Hab) + b1 ^ 2 * Haa + Kvv := by
  have h3_eab : R e0 sb sa sb = 0 := by
    have hps := hR.pair_swap e0 sb sa sb
    have hal := hR.anti_last sa sb e0 sb
    have haf := hR.anti_first sa sb sb e0
    linarith [h3_bab]
  have h3_ae0 : R sa e0 sa sb = 0 := by
    have haf := hR.anti_first sa e0 sa sb
    have hps := hR.pair_swap e0 sa sa sb
    have hal := hR.anti_last sa sb e0 sa
    linarith [h3_aba]
  have h_exp : ∀ w : V,
      R (a1 • e0 + sa) w (a1 • e0 + sa) w =
        a1 ^ 2 * R e0 w e0 w + 2 * a1 * R e0 w sa w + R sa w sa w := by
    intro w
    simp only [hR.add_left, hR.add_three, hR.smul_left, alg_smul3 hR]
    rw [hR.pair_swap sa w e0 w]
    ring
  have he0w : R e0 (b1 • e0 + sb) e0 (b1 • e0 + sb) = Hbb := by
    simp only [hR.add_two, hR.add_four, alg_smul2 hR, alg_smul4 hR]
    have hz0 : R e0 e0 e0 e0 = 0 := by linarith [hR.anti_first e0 e0 e0 e0]
    have hz1 : R e0 e0 e0 sb = 0 := by linarith [hR.anti_first e0 e0 e0 sb]
    have hz2 : R e0 sb e0 e0 = 0 := by linarith [hR.anti_last e0 sb e0 e0]
    have hsb : R e0 sb e0 sb = Hbb := by linarith [hR.anti_last e0 sb sb e0]
    rw [hz0, hz1, hz2, hsb]
    ring
  have hmw : R e0 (b1 • e0 + sb) sa (b1 • e0 + sb) = -(b1 * Hab) := by
    simp only [hR.add_two, hR.add_four, alg_smul2 hR, alg_smul4 hR]
    have hz0 : R e0 e0 sa e0 = 0 := by linarith [hR.anti_first e0 e0 sa e0]
    have hz1 : R e0 e0 sa sb = 0 := by linarith [hR.anti_first e0 e0 sa sb]
    rw [hz0, hz1, h3_eab, hab]
    ring
  have hsaw : R sa (b1 • e0 + sb) sa (b1 • e0 + sb) = b1 ^ 2 * Haa + Kvv := by
    simp only [hR.add_two, hR.add_four, alg_smul2 hR, alg_smul4 hR]
    have haa' : R sa e0 sa e0 = Haa := by
      have h1 := hR.anti_first sa e0 sa e0
      have h2 := hR.anti_last e0 sa sa e0
      linarith [haa]
    rw [haa', h3_ae0, h3_aba, hvv]
    ring
  rw [h_exp, he0w, hmw, hsaw]
  ring

private lemma metricRm04StandardAt_warpedBase_mixed
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (p : WarpedCylinderBase) (u v : TangentSpace (𝓡 2) p.2)
    (hhess : (euclideanMetric (E := ℝ)).inner p.1 (1 : ℝ)
      ((leviCivitaConnection (euclideanMetric (E := ℝ)))
        (gradFun (euclideanMetric (E := ℝ)) f) p.1 (1 : ℝ)) = deriv (deriv f) p.1) :
    metricRm04StandardAt (I := WarpedCylinderBaseModel)
        (warpedCylinderBaseMetric f hf hpos) p
        ((1 : ℝ), (0 : TangentSpace (𝓡 2) p.2)) ((0 : ℝ), u) ((0 : ℝ), v)
        ((1 : ℝ), (0 : TangentSpace (𝓡 2) p.2)) =
      -f p.1 * cylinderSphereMetric.inner p.2 u v * deriv (deriv f) p.1 := by
  have hm := metricRm04StandardAt_warpedProduct_mixed
    (euclideanMetric (E := ℝ)) cylinderSphereMetric f hf.contMDiff hpos p 1 1 u v
  erw [hm, hhess]
  ring

private lemma metricRm04StandardAt_warpedBase_vert
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (p : WarpedCylinderBase) (u v w t : TangentSpace (𝓡 2) p.2)
    (hgrad_sq : (euclideanMetric (E := ℝ)).inner p.1
      (gradFun (euclideanMetric (E := ℝ)) f p.1)
      (gradFun (euclideanMetric (E := ℝ)) f p.1) = (deriv f p.1) ^ 2) :
    metricRm04StandardAt (I := WarpedCylinderBaseModel)
        (warpedCylinderBaseMetric f hf hpos) p
        ((0 : ℝ), u) ((0 : ℝ), v) ((0 : ℝ), w) ((0 : ℝ), t) =
      f p.1 ^ 2 * ((1 / 2 - (deriv f p.1) ^ 2) *
        (cylinderSphereMetric.inner p.2 v w * cylinderSphereMetric.inner p.2 t u -
          cylinderSphereMetric.inner p.2 u w * cylinderSphereMetric.inner p.2 t v)) := by
  have hv := metricRm04StandardAt_warpedProduct_vertical
    (euclideanMetric (E := ℝ)) cylinderSphereMetric f hf.contMDiff hpos p u v w t 0
  erw [hv, metricRm04At_cylinderSphereMetric p.2 u v w t, hgrad_sq]
  ring

private lemma metricRm04StandardAt_warpedBase_three_vert
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (p : WarpedCylinderBase) (u v w : TangentSpace (𝓡 2) p.2) :
    metricRm04StandardAt (I := WarpedCylinderBaseModel)
        (warpedCylinderBaseMetric f hf hpos) p
        ((0 : ℝ), u) ((0 : ℝ), v) ((0 : ℝ), w)
        ((1 : ℝ), (0 : TangentSpace (𝓡 2) p.2)) = 0 := by
  have hv := metricRm04StandardAt_warpedProduct_vertical
    (euclideanMetric (E := ℝ)) cylinderSphereMetric f hf.contMDiff hpos p u v w
    (0 : TangentSpace (𝓡 2) p.2) 1
  have hzS : metricRm04StandardAt (I := 𝓡 2) cylinderSphereMetric p.2 u v w 0 = 0 :=
    metricRm04StandardAt_sphere_zero p.2 u v w
  erw [hv, hzS]
  simp

private lemma warpedBase_hess_one
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x) (p : WarpedCylinderBase) :
    (euclideanMetric (E := ℝ)).inner p.1 (1 : ℝ)
      ((leviCivitaConnection (euclideanMetric (E := ℝ)))
        (gradFun (euclideanMetric (E := ℝ)) f) p.1 (1 : ℝ)) = deriv (deriv f) p.1 := by
  let G := warpedCylinderBaseMetric f hf hpos
  let swap : WarpedCylinder ≃ₘ⟮WarpedCylinderModel, WarpedCylinderBaseModel⟯
      WarpedCylinderBase := Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) WarpedCylinderSphere ℝ ∞
  have hR : IsAlgCurvForm (metricRm04StandardAt (I := WarpedCylinderBaseModel) G p) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule G p)
  have hmf : ∀ (q : WarpedCylinder) (v : TangentSpace WarpedCylinderModel q),
      mfderiv WarpedCylinderModel WarpedCylinderBaseModel (swap : _ → _) q v = (v.2, v.1) := by
    intro q v
    have hfn : (swap : WarpedCylinder → WarpedCylinderBase) = fun z => (z.2, z.1) := by
      ext z <;> rfl
    have hp := (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) q).prodMk
      (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) q)
    rw [hfn, hp.mfderiv]
    rfl
  have hpb : warpedCylinderMetric f hf hpos = Diffeomorph.pullbackMetricCross G swap := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v₁ v₂
    rw [Diffeomorph.pullbackMetricCross_inner, hmf, hmf, warpedCylinderMetric_inner]
    erw [warpedCylinderBase_inner_pair]
  have hRic1 := metricRicciAt_warpedCylinderMetric_radial f hf hpos p.2 p.1
  rw [hpb, ← metricRicci_apply, metricRicci_cross] at hRic1
  simp_rw [hmf] at hRic1
  have hswap_pt : swap (p.2, p.1) = p := by ext <;> rfl
  rw [hswap_pt] at hRic1
  have hRic2 : metricRicci (I := WarpedCylinderBaseModel) G p
      (fun _ => (1, (0 : TangentSpace (𝓡 2) p.2))) =
      -2 * ((euclideanMetric (E := ℝ)).inner p.1 (1 : ℝ)
        ((leviCivitaConnection (euclideanMetric (E := ℝ)))
          (gradFun (euclideanMetric (E := ℝ)) f) p.1 (1 : ℝ))) / f p.1 := by
    obtain ⟨bs, hbs⟩ := Tensor0SBundle.exists_orthonormal_basis
      (I := 𝓡 2) cylinderSphereMetric p.2
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) p.2) = 2 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
      exact finrank_euclideanSpace_fin
    let bs2 : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p.2) := bs.reindex (finCongr hdim)
    have hbs2 : ∀ i j : Fin 2, cylinderSphereMetric.inner p.2 (bs2 i) (bs2 j) =
        if i = j then (1 : ℝ) else 0 := fun i j => by
      simpa [bs2] using hbs ((finCongr hdim).symm i) ((finCongr hdim).symm j)
    let B3 : Fin 3 → TangentSpace WarpedCylinderBaseModel p :=
      ![(1, 0), (0, (f p.1)⁻¹ • bs2 0), (0, (f p.1)⁻¹ • bs2 1)]
    have hB3 : ∀ i j : Fin 3, G.inner p (B3 i) (B3 j) = if i = j then (1 : ℝ) else 0 := by
      intro i j
      have hfne : f p.1 ≠ 0 := (hpos p.1).ne'
      dsimp only [G]
      fin_cases i <;> fin_cases j <;> erw [warpedCylinderBase_inner_pair]
      · dsimp only [B3, Matrix.cons_val_zero]; erw [smInner_zero_left]; simp
      · dsimp only [B3, Matrix.cons_val_zero, Matrix.cons_val_one]
        erw [smInner_zero_left]; simp
      · dsimp only [B3, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_one]
        erw [smInner_zero_left]; simp
      · dsimp only [B3, Matrix.cons_val_one, Matrix.cons_val_zero]
        erw [smInner_zero_right]; simp
      · dsimp only [B3, Matrix.cons_val_one]
        rw [smInner_smul_left, smInner_smul_right, hbs2 0 0]
        simp only [↓reduceIte, mul_one, mul_zero, zero_add]
        field_simp [hfne]
      · dsimp only [B3, Matrix.cons_val_one, Matrix.cons_val_two]
        rw [smInner_smul_left, smInner_smul_right, hbs2 0 1]
        simp
      · dsimp only [B3, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero]
        erw [smInner_zero_right]; simp
      · dsimp only [B3, Matrix.cons_val_two, Matrix.cons_val_one]
        rw [smInner_smul_left, smInner_smul_right, hbs2 1 0]
        simp
      · dsimp only [B3, Matrix.cons_val_two, Matrix.cons_val_one]
        rw [smInner_smul_left, smInner_smul_right, hbs2 1 1]
        simp only [↓reduceIte, mul_one, mul_zero, zero_add]
        field_simp [hfne]
    have hdimB : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    let Bbasis : Fin (Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2))) →
        TangentSpace WarpedCylinderBaseModel p := fun k => B3 (finCongr hdimB k)
    have hBbasis : ∀ i j, G.inner p (Bbasis i) (Bbasis j) = if i = j then (1 : ℝ) else 0 :=
      fun i j => by simpa [Bbasis] using hB3 (finCongr hdimB i) (finCongr hdimB j)
    rw [metricRicci_apply]
    have hevec : (fun _ : Fin 2 => ((1 : ℝ), (0 : TangentSpace (𝓡 2) p.2))) =
        vec2 (I := WarpedCylinderBaseModel) (M := WarpedCylinderBase) (x := p)
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) := by
      funext i; fin_cases i <;> rfl
    erw [hevec, metricRicciAt_eq_sum_metricRm04_of_orthonormal G p Bbasis hBbasis]
    have hsum3 : (∑ i, metricRm04StandardAt (I := WarpedCylinderBaseModel) G p
        (Bbasis i) (1, 0) (1, 0) (Bbasis i)) =
        ∑ i : Fin 3, metricRm04StandardAt (I := WarpedCylinderBaseModel) G p
          (B3 i) (1, 0) (1, 0) (B3 i) :=
      Fintype.sum_equiv (finCongr hdimB) _ _ fun _ => rfl
    erw [hsum3, Fin.sum_univ_three]
    have hm0 : metricRm04StandardAt (I := WarpedCylinderBaseModel) G p
        (B3 0) (1, 0) (1, 0) (B3 0) = 0 :=
      metricRm04StandardAt_self_eq_zero G p (1, 0)
    have hm_unit : ∀ u : TangentSpace (𝓡 2) p.2,
        cylinderSphereMetric.inner p.2 u u = 1 →
        metricRm04StandardAt (I := WarpedCylinderBaseModel) G p
          ((0 : ℝ), (f p.1)⁻¹ • u) (1, 0) (1, 0) ((0 : ℝ), (f p.1)⁻¹ • u) =
        -((euclideanMetric (E := ℝ)).inner p.1 (1 : ℝ)
          ((leviCivitaConnection (euclideanMetric (E := ℝ)))
            (gradFun (euclideanMetric (E := ℝ)) f) p.1 (1 : ℝ))) / f p.1 := by
      intro u hu
      have hswap1 := hR.anti_first ((0 : ℝ), (f p.1)⁻¹ • u) (1, 0) (1, 0)
        ((0 : ℝ), (f p.1)⁻¹ • u)
      have hswap2 := hR.anti_last (1, 0) ((0 : ℝ), (f p.1)⁻¹ • u) (1, 0)
        ((0 : ℝ), (f p.1)⁻¹ • u)
      have hmix := metricRm04StandardAt_warpedProduct_mixed
        (euclideanMetric (E := ℝ)) cylinderSphereMetric f hf.contMDiff hpos p 1 1
        ((f p.1)⁻¹ • u) ((f p.1)⁻¹ • u)
      have hinn : cylinderSphereMetric.inner p.2
          ((f p.1)⁻¹ • u) ((f p.1)⁻¹ • u) = (f p.1)⁻¹ ^ 2 := by
        rw [smInner_smul_left, smInner_smul_right, hu]
        simp [sq]
      have hfx : f p.1 ≠ 0 := (hpos p.1).ne'
      calc metricRm04StandardAt (I := WarpedCylinderBaseModel) G p
            ((0 : ℝ), (f p.1)⁻¹ • u) (1, 0) (1, 0) ((0 : ℝ), (f p.1)⁻¹ • u)
          = metricRm04StandardAt (I := WarpedCylinderBaseModel) G p
              (1, 0) ((0 : ℝ), (f p.1)⁻¹ • u) ((0 : ℝ), (f p.1)⁻¹ • u) (1, 0) := by
            linarith [hswap1, hswap2]
        _ = -(f p.1 * (f p.1)⁻¹ ^ 2) * (euclideanMetric (E := ℝ)).inner p.1 1
              ((leviCivitaConnection (euclideanMetric (E := ℝ)))
                (gradFun (euclideanMetric (E := ℝ)) f) p.1 1) := by
            dsimp only [G]
            erw [hmix, hinn]
        _ = _ := by field_simp [hfx]; rfl
    have hm1 : metricRm04StandardAt (I := WarpedCylinderBaseModel) G p
        (B3 1) (1, 0) (1, 0) (B3 1) =
        -((euclideanMetric (E := ℝ)).inner p.1 (1 : ℝ)
          ((leviCivitaConnection (euclideanMetric (E := ℝ)))
            (gradFun (euclideanMetric (E := ℝ)) f) p.1 (1 : ℝ))) / f p.1 := by
      dsimp only [B3, Matrix.cons_val_one]
      exact hm_unit (bs2 0) (by simpa using hbs2 0 0)
    have hm2 : metricRm04StandardAt (I := WarpedCylinderBaseModel) G p
        (B3 2) (1, 0) (1, 0) (B3 2) =
        -((euclideanMetric (E := ℝ)).inner p.1 (1 : ℝ)
          ((leviCivitaConnection (euclideanMetric (E := ℝ)))
            (gradFun (euclideanMetric (E := ℝ)) f) p.1 (1 : ℝ))) / f p.1 := by
      dsimp only [B3, Matrix.cons_val_two, Matrix.cons_val_one]
      exact hm_unit (bs2 1) (by simpa using hbs2 1 1)
    rw [hm0, hm1, hm2]
    ring
  have hvec_eq : (fun i : Fin 2 =>
      ((vec2 (I := WarpedCylinderModel) (M := WarpedCylinder) (x := (p.2, p.1))
        ((0 : TangentSpace (𝓡 2) p.2), (1 : ℝ))
        ((0 : TangentSpace (𝓡 2) p.2), (1 : ℝ)) i).2,
        (vec2 (I := WarpedCylinderModel) (M := WarpedCylinder) (x := (p.2, p.1))
          ((0 : TangentSpace (𝓡 2) p.2), (1 : ℝ))
          ((0 : TangentSpace (𝓡 2) p.2), (1 : ℝ)) i).1)) =
      fun _ : Fin 2 => ((1 : ℝ), (0 : TangentSpace (𝓡 2) p.2)) := by
    funext i
    fin_cases i <;> rfl
  change (metricRicci (I := WarpedCylinderBaseModel) G p) _ = _ at hRic1
  erw [hvec_eq, hRic2] at hRic1
  have hfx : f p.1 ≠ 0 := (hpos p.1).ne'
  have h1 := congrArg (fun z => z * f p.1) hRic1
  simp only [div_mul_cancel₀ _ hfx] at h1
  linarith

theorem metricRm04At_warpedCylinderBaseMetric
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (p : WarpedCylinderBase) (w₀ w₁ w₂ w₃ : TangentSpace WarpedCylinderBaseModel p) :
    metricRm04StandardAt (I := WarpedCylinderBaseModel)
        (warpedCylinderBaseMetric f hf hpos) p w₀ w₁ w₂ w₃ =
      ((1 / 2 - (deriv f p.1) ^ 2) / (f p.1) ^ 2) *
          ((f p.1 ^ 2 * cylinderSphereMetric.inner p.2 w₁.2 w₂.2) *
            (f p.1 ^ 2 * cylinderSphereMetric.inner p.2 w₀.2 w₃.2) -
          (f p.1 ^ 2 * cylinderSphereMetric.inner p.2 w₀.2 w₂.2) *
            (f p.1 ^ 2 * cylinderSphereMetric.inner p.2 w₁.2 w₃.2)) +
        (-deriv (deriv f) p.1 / f p.1) *
          (w₀.1 * w₃.1 * (f p.1 ^ 2 * cylinderSphereMetric.inner p.2 w₁.2 w₂.2) -
           w₁.1 * w₃.1 * (f p.1 ^ 2 * cylinderSphereMetric.inner p.2 w₀.2 w₂.2) -
           w₀.1 * w₂.1 * (f p.1 ^ 2 * cylinderSphereMetric.inner p.2 w₁.2 w₃.2) +
           w₁.1 * w₂.1 * (f p.1 ^ 2 * cylinderSphereMetric.inner p.2 w₀.2 w₃.2)) := by
  let G := warpedCylinderBaseMetric f hf hpos
  let KS : ℝ := (1 / 2 - (deriv f p.1) ^ 2) / (f p.1) ^ 2
  let Kr : ℝ := -deriv (deriv f) p.1 / f p.1
  let hS : TangentSpace (𝓡 2) p.2 → TangentSpace (𝓡 2) p.2 → ℝ :=
    fun u v => f p.1 ^ 2 * cylinderSphereMetric.inner p.2 u v
  let B : (a b c d : TangentSpace WarpedCylinderBaseModel p) → ℝ := fun a b c d =>
    KS * (hS b.2 c.2 * hS a.2 d.2 - hS a.2 c.2 * hS b.2 d.2) +
      Kr * (a.1 * d.1 * hS b.2 c.2 - b.1 * d.1 * hS a.2 c.2 -
        a.1 * c.1 * hS b.2 d.2 + b.1 * c.1 * hS a.2 d.2)
  have hS_add_l : ∀ u₁ u₂ v, hS (u₁ + u₂) v = hS u₁ v + hS u₂ v := fun _ _ _ => by
    dsimp only [hS]; rw [smInner_add_left, mul_add]
  have hS_smul_l : ∀ r u v, hS (r • u) v = r * hS u v := fun _ _ _ => by
    dsimp only [hS]; rw [smInner_smul_left]; ring
  have hS_symm : ∀ u v, hS u v = hS v u := fun u v => by
    dsimp only [hS]; rw [cylinderSphereMetric.symm p.2 u v]
  have hB : IsAlgCurvForm B :=
    baseAlgCurv_mk (S := TangentSpace (𝓡 2) p.2) KS Kr hS
      hS_add_l hS_smul_l hS_symm
  have hR : IsAlgCurvForm (metricRm04StandardAt (I := WarpedCylinderBaseModel) G p) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule G p)
  have hdiag : ∀ a b : TangentSpace WarpedCylinderBaseModel p,
      metricRm04StandardAt (I := WarpedCylinderBaseModel) G p a b a b = B a b a b := by
    intro a b
    have hgrad_sq : (euclideanMetric (E := ℝ)).inner p.1
        (gradFun (euclideanMetric (E := ℝ)) f p.1)
        (gradFun (euclideanMetric (E := ℝ)) f p.1) = (deriv f p.1) ^ 2 := by
      have hg : gradFun (euclideanMetric (E := ℝ)) f p.1 = deriv f p.1 := by
        have hh := gradFun_metricDual_mvfderiv (euclideanMetric (E := ℝ)) f p.1 1
        rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv,
          slow_mfderiv_real_apply ((hf.differentiable (by simp) p.1).hasDerivAt),
          ContinuousLinearEquiv.apply_symm_apply] at hh
        erw [euclideanMetric_inner] at hh
        have hl : inner ℝ (gradFun (euclideanMetric (E := ℝ)) f p.1)
            (1 : TangentSpace 𝓘(ℝ, ℝ) p.1) =
            NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
              (gradFun (euclideanMetric (E := ℝ)) f p.1) := by
          change (1 : ℝ) * NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
              (gradFun (euclideanMetric (E := ℝ)) f p.1) = _
          rw [one_mul]
        have hr : deriv f p.1 * NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
            (1 : TangentSpace 𝓘(ℝ, ℝ) p.1) = deriv f p.1 := by
          change deriv f p.1 * (1 : ℝ) = deriv f p.1
          rw [mul_one]
        rw [hl, hr] at hh
        exact hh
      erw [hg, euclideanMetric_inner]
      change deriv f p.1 * deriv f p.1 = deriv f p.1 ^ 2
      ring
    have hhess_one : (euclideanMetric (E := ℝ)).inner p.1 (1 : ℝ)
        ((leviCivitaConnection (euclideanMetric (E := ℝ)))
          (gradFun (euclideanMetric (E := ℝ)) f) p.1 (1 : ℝ)) = deriv (deriv f) p.1 :=
      warpedBase_hess_one f hf hpos p
    let e0 : TangentSpace WarpedCylinderBaseModel p := ((1 : ℝ), (0 : TangentSpace (𝓡 2) p.2))
    let sa : TangentSpace WarpedCylinderBaseModel p := ((0 : ℝ), a.2)
    let sb : TangentSpace WarpedCylinderBaseModel p := ((0 : ℝ), b.2)
    have hsplit_a : a = a.1 • e0 + sa := by
      erw [Prod.ext_iff]; constructor
      · change a.1 = a.1 * 1 + 0; ring
      · change (a.2 : EuclideanSpace ℝ (Fin 2)) =
          a.1 • (0 : EuclideanSpace ℝ (Fin 2)) + a.2
        simp
    have hsplit_b : b = b.1 • e0 + sb := by
      erw [Prod.ext_iff]; constructor
      · change b.1 = b.1 * 1 + 0; ring
      · change (b.2 : EuclideanSpace ℝ (Fin 2)) =
          b.1 • (0 : EuclideanSpace ℝ (Fin 2)) + b.2
        simp
    have h01_a : metricRm04StandardAt (I := WarpedCylinderBaseModel) G p e0 sa sa e0 =
        -f p.1 * cylinderSphereMetric.inner p.2 a.2 a.2 * deriv (deriv f) p.1 := by
      dsimp only [G, e0, sa]
      exact metricRm04StandardAt_warpedBase_mixed f hf hpos p a.2 a.2 hhess_one
    have h01_b : metricRm04StandardAt (I := WarpedCylinderBaseModel) G p e0 sb sb e0 =
        -f p.1 * cylinderSphereMetric.inner p.2 b.2 b.2 * deriv (deriv f) p.1 := by
      dsimp only [G, e0, sb]
      exact metricRm04StandardAt_warpedBase_mixed f hf hpos p b.2 b.2 hhess_one
    have h01_ab : metricRm04StandardAt (I := WarpedCylinderBaseModel) G p e0 sb sa e0 =
        -f p.1 * cylinderSphereMetric.inner p.2 b.2 a.2 * deriv (deriv f) p.1 := by
      dsimp only [G, e0, sa, sb]
      exact metricRm04StandardAt_warpedBase_mixed f hf hpos p b.2 a.2 hhess_one
    have hvert_ab : metricRm04StandardAt (I := WarpedCylinderBaseModel) G p sa sb sa sb =
        f p.1 ^ 2 * ((1 / 2 - (deriv f p.1) ^ 2) *
          (cylinderSphereMetric.inner p.2 b.2 a.2 * cylinderSphereMetric.inner p.2 b.2 a.2 -
            cylinderSphereMetric.inner p.2 a.2 a.2 * cylinderSphereMetric.inner p.2 b.2 b.2)) := by
      dsimp only [G, sa, sb]
      exact metricRm04StandardAt_warpedBase_vert f hf hpos p a.2 b.2 a.2 b.2 hgrad_sq
    have h3s_bab : metricRm04StandardAt (I := WarpedCylinderBaseModel) G p sb sa sb e0 = 0 := by
      dsimp only [G, e0, sa, sb]
      exact metricRm04StandardAt_warpedBase_three_vert f hf hpos p b.2 a.2 b.2
    have h3s_aba : metricRm04StandardAt (I := WarpedCylinderBaseModel) G p sa sb sa e0 = 0 := by
      dsimp only [G, e0, sa, sb]
      exact metricRm04StandardAt_warpedBase_three_vert f hf hpos p a.2 b.2 a.2
    have hdiag_val := algCurv_diag_split hR e0 sa sb a.1 b.1
      (f p.1 * cylinderSphereMetric.inner p.2 a.2 a.2 * deriv (deriv f) p.1)
      (f p.1 * cylinderSphereMetric.inner p.2 b.2 b.2 * deriv (deriv f) p.1)
      (f p.1 * cylinderSphereMetric.inner p.2 a.2 b.2 * deriv (deriv f) p.1)
      (f p.1 ^ 2 * ((1 / 2 - (deriv f p.1) ^ 2) *
        (cylinderSphereMetric.inner p.2 b.2 a.2 * cylinderSphereMetric.inner p.2 b.2 a.2 -
          cylinderSphereMetric.inner p.2 a.2 a.2 * cylinderSphereMetric.inner p.2 b.2 b.2)))
      (by ring_nf at h01_a ⊢; exact h01_a)
      (by ring_nf at h01_b ⊢; exact h01_b)
      (by rw [cylinderSphereMetric.symm p.2 b.2 a.2] at h01_ab; ring_nf at h01_ab ⊢; exact h01_ab)
      hvert_ab h3s_bab h3s_aba
    rw [← hsplit_a, ← hsplit_b] at hdiag_val
    rw [hdiag_val]
    have hfx : f p.1 ≠ 0 := (hpos p.1).ne'
    simp only [B, KS, Kr, hS]
    rw [cylinderSphereMetric.symm p.2 b.2 a.2]
    field_simp [hfx]
    ring
  exact hR.ext hB hdiag w₀ w₁ w₂ w₃

/-- Permutation on `Fin 4` picking slots `(i₀, i₁, i₂, i₃)` when mutually distinct. -/
def slowPerm4 (i₀ i₁ i₂ i₃ : Fin 4)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) : Equiv.Perm (Fin 4) where
  toFun := ![i₀, i₁, i₂, i₃]
  invFun k := if k = i₀ then 0 else if k = i₁ then 1 else if k = i₂ then 2 else 3
  left_inv k := by
    fin_cases k <;> simp [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  right_inv k := by
    fin_cases k <;> fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
      first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h03
            | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23 | rfl

/-- Spherical curvature basis `(0,4)`-tensor `P_S = (η ⊗ η)_{1203} - (η ⊗ η)_{0213}` on `Cyl`. -/
def slowCurvSphForm (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) 4 :=
  let η := slowSphTensor a lam ha ha' hlam hlam1
  let eA := slowPerm4 1 2 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let eB := slowPerm4 0 2 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) eA (tensor0SFieldProduct (∞ : WithTop ℕ∞) η η) -
    Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) eB (tensor0SFieldProduct (∞ : WithTop ℕ∞) η η)

/-- Radial-mixed curvature basis `(0,4)`-tensor `P_r` built from `θ ⊗ θ ⊗ η` on `Cyl`. -/
def slowCurvRadForm (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) 4 :=
  let θ := slowRadForm a lam ha ha' hlam hlam1
  let η := slowSphTensor a lam ha ha' hlam hlam1
  let T := tensor0SFieldProduct (∞ : WithTop ℕ∞) (tensor0SFieldProduct (∞ : WithTop ℕ∞) θ θ) η
  let e0312 := slowPerm4 0 3 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let e1302 := slowPerm4 1 3 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let e0213 := slowPerm4 0 2 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let e1203 := slowPerm4 1 2 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e0312 T -
    Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e1302 T -
    Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e0213 T +
    Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e1203 T

lemma slowCurvSphForm_apply (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (p : Cyl) (v : Fin 4 → TangentSpace CylModel p) :
    slowCurvSphForm a lam ha ha' hlam hlam1 p v =
      slowSphTensor a lam ha ha' hlam hlam1 p ![v 1, v 2] *
          slowSphTensor a lam ha ha' hlam hlam1 p ![v 0, v 3] -
        slowSphTensor a lam ha ha' hlam hlam1 p ![v 0, v 2] *
          slowSphTensor a lam ha ha' hlam hlam1 p ![v 1, v 3] := by
  unfold slowCurvSphForm
  dsimp only [ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [sub_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply, tensor0SField_product_apply]
  congr 1

lemma slowCurvRadForm_apply (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (p : Cyl) (v : Fin 4 → TangentSpace CylModel p) :
    slowCurvRadForm a lam ha ha' hlam hlam1 p v =
      slowRadForm a lam ha ha' hlam hlam1 p ![v 0] *
          slowRadForm a lam ha ha' hlam hlam1 p ![v 3] *
          slowSphTensor a lam ha ha' hlam hlam1 p ![v 1, v 2] -
        slowRadForm a lam ha ha' hlam hlam1 p ![v 1] *
          slowRadForm a lam ha ha' hlam hlam1 p ![v 3] *
          slowSphTensor a lam ha ha' hlam hlam1 p ![v 0, v 2] -
        slowRadForm a lam ha ha' hlam hlam1 p ![v 0] *
          slowRadForm a lam ha ha' hlam hlam1 p ![v 2] *
          slowSphTensor a lam ha ha' hlam hlam1 p ![v 1, v 3] +
        slowRadForm a lam ha ha' hlam hlam1 p ![v 1] *
          slowRadForm a lam ha ha' hlam hlam1 p ![v 2] *
          slowSphTensor a lam ha ha' hlam hlam1 p ![v 0, v 3] := by
  unfold slowCurvRadForm
  dsimp only [ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply]
  rw [add_apply, sub_apply, sub_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply, tensor0SField_product_apply,
    tensor0SField_product_apply, tensor0SField_product_apply,
    tensor0SField_product_apply, tensor0SField_product_apply,
    tensor0SField_product_apply, tensor0SField_product_apply]
  congr 1

/-- Spherical sectional curvature `K_S` of `g_*`. -/
def slowKS (a lam x : ℝ) : ℝ :=
  1 / (2 * slowReferenceU a lam x) -
    (a * x) ^ 2 / ((slowReferenceU a lam x) ^ 2 * slowReferenceV a lam x)

/-- Radial sectional curvature `K_r` of `g_*`. -/
def slowKr (a lam x : ℝ) : ℝ :=
  -(a * (1 - 2 * a) * lam) /
      ((slowReferenceU a lam x) ^ 2 * slowReferenceV a lam x) +
    a * x * deriv (slowReferenceV a lam) x /
      (2 * slowReferenceU a lam x * (slowReferenceV a lam x) ^ 2)

/-- Exact Riemann curvature tensor decomposition `Rm_* = K_S • P_S + K_r • P_r` on `Cyl`. -/
theorem metricRm04_slowReference_eq (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
    let hKS : ContMDiff CylModel 𝓘(ℝ, ℝ) ∞ (fun q : Cyl => slowKS a lam q.2) :=
      (contMDiff_iff_contDiff.mpr (slowWeightFam_KS.contDiff ha ha' hlam hlam1)).comp
        contMDiff_snd
    let hKr : ContMDiff CylModel 𝓘(ℝ, ℝ) ∞ (fun q : Cyl => slowKr a lam q.2) :=
      (contMDiff_iff_contDiff.mpr (slowWeightFam_Kr.contDiff ha ha' hlam hlam1)).comp
        contMDiff_snd
    metricRm04 (I := CylModel) G =
      tensor0SFieldSmulByFun (∞ : WithTop ℕ∞) _ hKS
          (slowCurvSphForm a lam ha ha' hlam hlam1) +
        tensor0SFieldSmulByFun (∞ : WithTop ℕ∞) _ hKr
          (slowCurvRadForm a lam ha ha' hlam hlam1) := by
  intro G hKS hKr
  refine DFunLike.ext _ _ fun p => ?_
  apply Tensor0SBundle.tensor0SSpace_ext 4 p
  intro v
  let f := slowSphericalCoeff a lam ha ha' hlam hlam1
  let s := slowArclengthDiffeo a lam ha ha' hlam hlam1
  have hf := contDiff_slowSphericalCoeff a lam ha ha' hlam hlam1
  have hfpos := slowSphericalCoeff_pos a lam ha ha' hlam hlam1
  let Gbase := warpedCylinderBaseMetric f hf hfpos
  have hv_eq : v = vec4 (v 0) (v 1) (v 2) (v 3) := by
    funext i; fin_cases i <;> rfl
  rw [metricRm04_apply, show G = Diffeomorph.pullbackMetricCross Gbase
      (slowBaseDiffeo a lam ha ha' hlam hlam1) from
    slowReferenceDoublyWarpedMetric_eq_pullbackBase a lam ha ha' hlam hlam1]
  rw [metricRm04At_cross]
  have hvec : (fun q : Fin 4 => mfderiv CylModel WarpedCylinderBaseModel
      (slowBaseDiffeo a lam ha ha' hlam hlam1 : Cyl → WarpedCylinderBase) p (v q)) =
      vec4 (mfderiv CylModel WarpedCylinderBaseModel _ p (v 0))
        (mfderiv CylModel WarpedCylinderBaseModel _ p (v 1))
        (mfderiv CylModel WarpedCylinderBaseModel _ p (v 2))
        (mfderiv CylModel WarpedCylinderBaseModel _ p (v 3)) := by
    funext i; fin_cases i <;> rfl
  rw [hvec]
  change metricRm04StandardAt Gbase ((slowBaseDiffeo a lam ha ha' hlam hlam1) p) _ _ _ _ = _
  rw [metricRm04At_warpedCylinderBaseMetric f hf hfpos]
  simp only [mfderiv_slowBaseDiffeo]
  have hpt1 : ((slowBaseDiffeo a lam ha ha' hlam hlam1) p).1 = s p.2 := rfl
  have hpt2 : ((slowBaseDiffeo a lam ha ha' hlam hlam1) p).2 = p.1 := rfl
  have hUpos : 0 < slowReferenceU a lam p.2 := slowReferenceU_pos ha ha' hlam
  have hVpos : 0 < slowReferenceV a lam p.2 :=
    lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)
  have hf_sq : f (s p.2) ^ 2 = slowReferenceU a lam p.2 := by
    simp only [f, slowSphericalCoeff, s, Diffeomorph.symm_apply_apply]
    exact Real.sq_sqrt hUpos.le
  have hW : ContDiff ℝ ∞ (fun y => slowReferenceU a lam (s.symm y)) :=
    (contDiff_slowReferenceU a lam).comp
      (contDiff_slowArclengthDiffeo_symm a lam ha ha' hlam hlam1)
  have hWpos : ∀ y, 0 < slowReferenceU a lam (s.symm y) := fun _ => slowReferenceU_pos ha ha' hlam
  have hdf : deriv f (s p.2) =
      deriv (slowReferenceU a lam) p.2 /
        (2 * Real.sqrt (slowReferenceU a lam p.2) * Real.sqrt (slowReferenceV a lam p.2)) := by
    have hdU := deriv_sphericalCoeff_at (slowReferenceV a lam) (slowReferenceU a lam)
      (contDiff_slowReferenceV ha ha' hlam) (contDiff_slowReferenceU a lam)
      zero_lt_one (fun _ => one_le_slowReferenceV ha ha' hlam hlam1) p.2
    have hsqrt := doubly_deriv_sqrt_comp_pointwise (fun y => slowReferenceU a lam (s.symm y))
      hW hWpos (s p.2)
    change deriv f (s p.2) = _ at hsqrt
    rw [hsqrt]
    have hWpt : slowReferenceU a lam (s.symm (s p.2)) = slowReferenceU a lam p.2 := by
      simp [s]
    rw [hWpt]
    change _ = _
    have hdu' : deriv (fun y => slowReferenceU a lam (s.symm y)) (s p.2) =
        deriv (slowReferenceU a lam) p.2 / Real.sqrt (slowReferenceV a lam p.2) := hdU
    rw [hdu']
    have hsqU_pos : 0 < Real.sqrt (slowReferenceU a lam p.2) := Real.sqrt_pos.mpr hUpos
    have hsqV_pos : 0 < Real.sqrt (slowReferenceV a lam p.2) := Real.sqrt_pos.mpr hVpos
    field_simp [hsqU_pos.ne', hsqV_pos.ne']
  have hKS_val : (1 / 2 - (deriv f (s p.2)) ^ 2) / (f (s p.2)) ^ 2 = slowKS a lam p.2 := by
    rw [hf_sq, hdf, deriv_slowReferenceU]
    have hsqU : Real.sqrt (slowReferenceU a lam p.2) ^ 2 = slowReferenceU a lam p.2 :=
      Real.sq_sqrt hUpos.le
    have hsqV : Real.sqrt (slowReferenceV a lam p.2) ^ 2 = slowReferenceV a lam p.2 :=
      Real.sq_sqrt hVpos.le
    unfold slowKS
    field_simp [hUpos.ne', hVpos.ne']
    rw [hsqU, hsqV]
    ring
  have hKr_val : -deriv (deriv f) (s p.2) / f (s p.2) = slowKr a lam p.2 := by
    have hrad := radial_ricci_formula_of_sqrt (fun y => slowReferenceU a lam (s.symm y))
      hW hWpos (s p.2)
    have hW1 := deriv_sphericalCoeff_at (slowReferenceV a lam) (slowReferenceU a lam)
      (contDiff_slowReferenceV ha ha' hlam) (contDiff_slowReferenceU a lam)
      zero_lt_one (fun _ => one_le_slowReferenceV ha ha' hlam hlam1) p.2
    have hW2 := deriv_deriv_sphericalCoeff_at (slowReferenceV a lam) (slowReferenceU a lam)
      (contDiff_slowReferenceV ha ha' hlam) (contDiff_slowReferenceU a lam)
      zero_lt_one (fun _ => one_le_slowReferenceV ha ha' hlam hlam1) p.2
    have hWpt : slowReferenceU a lam (s.symm (s p.2)) = slowReferenceU a lam p.2 := by
      simp [s]
    change -2 * deriv (deriv f) (s p.2) / f (s p.2) = _ at hrad
    rw [hWpt] at hrad
    rw [show deriv (fun y => slowReferenceU a lam (s.symm y)) (s p.2) =
        deriv (slowReferenceU a lam) p.2 / Real.sqrt (slowReferenceV a lam p.2) from hW1,
      show deriv (deriv (fun y => slowReferenceU a lam (s.symm y))) (s p.2) =
        deriv (deriv (slowReferenceU a lam)) p.2 / slowReferenceV a lam p.2 -
          deriv (slowReferenceU a lam) p.2 * deriv (slowReferenceV a lam) p.2 /
            (2 * (slowReferenceV a lam p.2) ^ 2) from hW2] at hrad
    rw [deriv_slowReferenceU, deriv_deriv_slowReferenceU] at hrad
    have hsqV : Real.sqrt (slowReferenceV a lam p.2) ^ 2 = slowReferenceV a lam p.2 :=
      Real.sq_sqrt hVpos.le
    have hKr_dbl : 2 * (-deriv (deriv f) (s p.2) / f (s p.2)) = 2 * slowKr a lam p.2 := by
      have hU_eq : slowReferenceU a lam p.2 = (1 - 2 * a) * lam + a * p.2 ^ 2 := rfl
      have h1 : 2 * (-deriv (deriv f) (s p.2) / f (s p.2)) =
          -2 * deriv (deriv f) (s p.2) / f (s p.2) := by ring
      rw [h1, hrad]
      unfold slowKr
      field_simp [hUpos.ne', hVpos.ne']
      rw [hsqV, hU_eq]
      ring
    linarith
  rw [hpt1, hpt2, hKS_val, hKr_val, hf_sq]
  have hsphere_eq : ∀ u w : EuclideanSpace ℝ (Fin 2),
      sphereGS p.1 u w = cylinderSphereMetric.inner p.1 u w := fun u w =>
    sphereGS_eq_cylinderSphereMetric p.1 u w
  change _ = slowKS a lam p.2 * slowCurvSphForm a lam ha ha' hlam hlam1 p v +
      slowKr a lam p.2 * slowCurvRadForm a lam ha ha' hlam hlam1 p v
  rw [slowCurvSphForm_apply, slowCurvRadForm_apply]
  simp only [slowRadForm_apply, slowSphTensor_apply]
  simp_rw [hsphere_eq]

/-- Exact Ricci tensor formula `2 Ric(g_*) = 4 K_r • (θ ⊗ θ) + (2 K_r + 2 K_S) • η` on `Cyl`. -/
theorem metricRicciAt_slowReference_eq (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (p : Cyl) (v w : TangentSpace CylModel p) :
    2 * metricRicciAt (I := CylModel)
        (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) p (vec2 v w) =
      (4 * slowKr a lam p.2) *
          (slowRadForm a lam ha ha' hlam hlam1 p ![v] *
            slowRadForm a lam ha ha' hlam hlam1 p ![w]) +
        (2 * slowKr a lam p.2 + 2 * slowKS a lam p.2) *
          slowSphTensor a lam ha ha' hlam hlam1 p ![v, w] := by
  let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
  let B3 := slowCylFrame a lam ha ha' hlam hlam1 p
  have hON3 := slowCylFrame_orthonormal a lam ha ha' hlam hlam1 p
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  let B : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) → TangentSpace CylModel p :=
    fun i => B3 (finCongr hdim i)
  have hON : ∀ i j, G.inner p (B i) (B j) = if i = j then (1 : ℝ) else 0 := fun i j => by
    simpa [B] using hON3 (finCongr hdim i) (finCongr hdim j)
  rw [metricRicciAt_eq_sum_metricRm04_of_orthonormal G p B hON]
  have hsum3 : (∑ i, metricRm04StandardAt G p (B i) v w (B i)) =
      ∑ i : Fin 3, metricRm04StandardAt G p (B3 i) v w (B3 i) :=
    Fintype.sum_equiv (finCongr hdim) _ _ fun _ => rfl
  rw [hsum3, Fin.sum_univ_three]
  have hRm : ∀ i : Fin 3,
      metricRm04StandardAt G p (B3 i) v w (B3 i) =
        slowKS a lam p.2 * slowCurvSphForm a lam ha ha' hlam hlam1 p ![B3 i, v, w, B3 i] +
          slowKr a lam p.2 * slowCurvRadForm a lam ha ha' hlam hlam1 p ![B3 i, v, w, B3 i] := by
    intro i
    have he := congrArg (fun T : Tensor0SSpace 4 CylModel p => T ![B3 i, v, w, B3 i])
      (DFunLike.congr_fun (metricRm04_slowReference_eq a lam ha ha' hlam hlam1) p)
    have hvec : vec4 (B3 i) v w (B3 i) = ![B3 i, v, w, B3 i] := by
      funext k; fin_cases k <;> rfl
    change metricRm04At G p (vec4 (B3 i) v w (B3 i)) = _
    rw [hvec, ← metricRm04_apply G p]
    exact he
  rw [hRm 0, hRm 1, hRm 2,
    slowCurvSphForm_apply, slowCurvSphForm_apply, slowCurvSphForm_apply,
    slowCurvRadForm_apply, slowCurvRadForm_apply, slowCurvRadForm_apply]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hUpos : 0 < slowReferenceU a lam p.2 := slowReferenceU_pos ha ha' hlam
  have hVpos : 0 < slowReferenceV a lam p.2 :=
    lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)
  have hsqU : Real.sqrt (slowReferenceU a lam p.2) * Real.sqrt (slowReferenceU a lam p.2) =
      slowReferenceU a lam p.2 := Real.mul_self_sqrt hUpos.le
  have hθ0 : slowRadForm a lam ha ha' hlam hlam1 p ![B3 0] = 1 := by
    dsimp only [B3]
    erw [slowRadForm_apply, slowCylFrame_zero]
    dsimp only
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr hVpos).ne'
  have hθ1 : slowRadForm a lam ha ha' hlam hlam1 p ![B3 1] = 0 := by
    dsimp only [B3]
    erw [slowRadForm_apply, slowCylFrame_succ a lam ha ha' hlam hlam1 p 0]; simp
  have hθ2 : slowRadForm a lam ha ha' hlam hlam1 p ![B3 2] = 0 := by
    dsimp only [B3]
    erw [slowRadForm_apply, slowCylFrame_succ a lam ha ha' hlam hlam1 p 1]; simp
  have hη_eq : ∀ x y : TangentSpace CylModel p,
      slowSphTensor a lam ha ha' hlam hlam1 p ![x, y] =
        slowReferenceU a lam p.2 * cylinderSphereMetric.inner p.1 x.1 y.1 := fun x y => by
    erw [slowSphTensor_apply, sphereGS_eq_cylinderSphereMetric]
  have hη0_l : ∀ u, slowSphTensor a lam ha ha' hlam hlam1 p ![B3 0, u] = 0 := fun u => by
    dsimp only [B3]
    rw [hη_eq]; erw [slowCylFrame_zero]
    dsimp only; erw [smInner_zero_left, mul_zero]
  have hη0_r : ∀ u, slowSphTensor a lam ha ha' hlam hlam1 p ![u, B3 0] = 0 := fun u => by
    dsimp only [B3]
    rw [hη_eq]; erw [slowCylFrame_zero]
    dsimp only; erw [smInner_zero_right, mul_zero]
  have hη11 : slowSphTensor a lam ha ha' hlam hlam1 p ![B3 1, B3 1] = 1 := by
    dsimp only [B3]
    rw [hη_eq]; erw [slowCylFrame_succ a lam ha ha' hlam hlam1 p 0]
    dsimp only
    rw [smInner_smul_left, smInner_smul_right, slowSphereFrame_orthonormal p.1 0 0]
    simp only [↓reduceIte, mul_one]
    field_simp [hUpos.ne']; rw [Real.sq_sqrt hUpos.le]
  have hη22 : slowSphTensor a lam ha ha' hlam hlam1 p ![B3 2, B3 2] = 1 := by
    dsimp only [B3]
    rw [hη_eq]; erw [slowCylFrame_succ a lam ha ha' hlam hlam1 p 1]
    dsimp only
    rw [smInner_smul_left, smInner_smul_right, slowSphereFrame_orthonormal p.1 1 1]
    simp only [↓reduceIte, mul_one]
    field_simp [hUpos.ne']; rw [Real.sq_sqrt hUpos.le]
  have hparseval : ∀ u z : TangentSpace CylModel p,
      slowSphTensor a lam ha ha' hlam hlam1 p ![u, B3 1] *
          slowSphTensor a lam ha ha' hlam hlam1 p ![B3 1, z] +
        slowSphTensor a lam ha ha' hlam hlam1 p ![u, B3 2] *
          slowSphTensor a lam ha ha' hlam hlam1 p ![B3 2, z] =
        slowSphTensor a lam ha ha' hlam hlam1 p ![u, z] := by
    intro u z
    let b2 := slowSphereFrame p.1
    have hu1 : u.1 = b2.repr u.1 0 • b2 0 + b2.repr u.1 1 • b2 1 := by
      conv_lhs => rw [← b2.sum_repr u.1]; rw [Fin.sum_univ_two]
    have hz1 : z.1 = b2.repr z.1 0 • b2 0 + b2.repr z.1 1 • b2 1 := by
      conv_lhs => rw [← b2.sum_repr z.1]; rw [Fin.sum_univ_two]
    dsimp only [B3]
    simp only [hη_eq]
    erw [slowCylFrame_succ a lam ha ha' hlam hlam1 p 0,
      slowCylFrame_succ a lam ha ha' hlam hlam1 p 1]
    change (slowReferenceU a lam p.2 * cylinderSphereMetric.inner p.1 u.1
        ((Real.sqrt (slowReferenceU a lam p.2))⁻¹ • slowSphereFrame p.1 0)) *
      (slowReferenceU a lam p.2 * cylinderSphereMetric.inner p.1
        ((Real.sqrt (slowReferenceU a lam p.2))⁻¹ • slowSphereFrame p.1 0) z.1) +
      (slowReferenceU a lam p.2 * cylinderSphereMetric.inner p.1 u.1
        ((Real.sqrt (slowReferenceU a lam p.2))⁻¹ • slowSphereFrame p.1 1)) *
      (slowReferenceU a lam p.2 * cylinderSphereMetric.inner p.1
        ((Real.sqrt (slowReferenceU a lam p.2))⁻¹ • slowSphereFrame p.1 1) z.1) =
      slowReferenceU a lam p.2 * cylinderSphereMetric.inner p.1 u.1 z.1
    conv_lhs => rw [hu1, hz1]
    conv_rhs => rw [hu1, hz1]
    simp only [smInner_add_left, smInner_add_right, smInner_smul_left, smInner_smul_right]
    erw [slowSphereFrame_orthonormal p.1 0 0, slowSphereFrame_orthonormal p.1 0 1,
      slowSphereFrame_orthonormal p.1 1 0, slowSphereFrame_orthonormal p.1 1 1]
    simp only [↓reduceIte, Fin.reduceEq]
    field_simp [hUpos.ne']
    rw [Real.sq_sqrt hUpos.le]
    ring
  rw [hθ0, hθ1, hθ2, hη11, hη22]
  simp only [hη0_l, hη0_r, mul_zero, zero_mul, sub_zero, mul_one, one_mul, add_zero, zero_add]
  have hp_swap : slowSphTensor a lam ha ha' hlam hlam1 p ![v, B3 1] *
        slowSphTensor a lam ha ha' hlam hlam1 p ![B3 1, w] +
      slowSphTensor a lam ha ha' hlam hlam1 p ![v, B3 2] *
        slowSphTensor a lam ha ha' hlam hlam1 p ![B3 2, w] =
      slowSphTensor a lam ha ha' hlam hlam1 p ![v, w] := hparseval v w
  have hc1 : slowSphTensor a lam ha ha' hlam hlam1 p ![B3 1, w] *
        slowSphTensor a lam ha ha' hlam hlam1 p ![v, B3 1] =
      slowSphTensor a lam ha ha' hlam hlam1 p ![v, B3 1] *
        slowSphTensor a lam ha ha' hlam hlam1 p ![B3 1, w] := mul_comm _ _
  have hc2 : slowSphTensor a lam ha ha' hlam hlam1 p ![B3 2, w] *
        slowSphTensor a lam ha ha' hlam hlam1 p ![v, B3 2] =
      slowSphTensor a lam ha ha' hlam hlam1 p ![v, B3 2] *
        slowSphTensor a lam ha ha' hlam hlam1 p ![B3 2, w] := mul_comm _ _
  rw [hc1, hc2]
  calc 2 * (slowKr a lam p.2 * slowSphTensor a lam ha ha' hlam hlam1 p ![v, w] +
        (slowKS a lam p.2 * (slowSphTensor a lam ha ha' hlam hlam1 p ![v, w] -
          slowSphTensor a lam ha ha' hlam hlam1 p ![v, B3 1] *
            slowSphTensor a lam ha ha' hlam hlam1 p ![B3 1, w]) +
          slowKr a lam p.2 * (slowRadForm a lam ha ha' hlam hlam1 p ![v] *
            slowRadForm a lam ha ha' hlam hlam1 p ![w])) +
        (slowKS a lam p.2 * (slowSphTensor a lam ha ha' hlam hlam1 p ![v, w] -
          slowSphTensor a lam ha ha' hlam hlam1 p ![v, B3 2] *
            slowSphTensor a lam ha ha' hlam hlam1 p ![B3 2, w]) +
          slowKr a lam p.2 * (slowRadForm a lam ha ha' hlam hlam1 p ![v] *
            slowRadForm a lam ha ha' hlam hlam1 p ![w])))
      = 4 * slowKr a lam p.2 * (slowRadForm a lam ha ha' hlam hlam1 p ![v] *
          slowRadForm a lam ha ha' hlam hlam1 p ![w]) +
        2 * slowKr a lam p.2 * slowSphTensor a lam ha ha' hlam hlam1 p ![v, w] +
        2 * slowKS a lam p.2 * (2 * slowSphTensor a lam ha ha' hlam hlam1 p ![v, w] -
          (slowSphTensor a lam ha ha' hlam hlam1 p ![v, B3 1] *
              slowSphTensor a lam ha ha' hlam hlam1 p ![B3 1, w] +
            slowSphTensor a lam ha ha' hlam hlam1 p ![v, B3 2] *
              slowSphTensor a lam ha ha' hlam hlam1 p ![B3 2, w])) := by ring
    _ = _ := by rw [hp_swap]; ring

/-- Radial coefficient `G_xx / V = V' U' / (V^2 U)` of the Ricci-flow error tensor. -/
def slowGxxDivV (a lam x : ℝ) : ℝ :=
  deriv (slowReferenceV a lam) x * deriv (slowReferenceU a lam) x /
    ((slowReferenceV a lam x) ^ 2 * slowReferenceU a lam x)

/-- Spherical coefficient `G_S / U` of the Ricci-flow error tensor. -/
def slowGSDivU (a lam x : ℝ) : ℝ :=
  (2 * a * (1 - (slowReferenceV a lam x)⁻¹) +
    deriv (slowReferenceU a lam) x * deriv (slowReferenceV a lam) x /
      (2 * (slowReferenceV a lam x) ^ 2)) /
    slowReferenceU a lam x

/-- The exact Ricci-flow error `(0, 2)`-tensor field `G_* = ∂_t g_* + 2 Ric(g_*)`. -/
def ricciFlowErrorField (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) 2 :=
  let θ := slowRadForm a lam ha ha' hlam hlam1
  let η := slowSphTensor a lam ha ha' hlam hlam1
  let h1 : ContMDiff CylModel 𝓘(ℝ, ℝ) ∞ (fun q : Cyl => slowGxxDivV a lam q.2) :=
    (contMDiff_iff_contDiff.mpr (slowWeightFam_GxxDivV.contDiff ha ha' hlam hlam1)).comp
      contMDiff_snd
  let h2 : ContMDiff CylModel 𝓘(ℝ, ℝ) ∞ (fun q : Cyl => slowGSDivU a lam q.2) :=
    (contMDiff_iff_contDiff.mpr (slowWeightFam_GSDivU.contDiff ha ha' hlam hlam1)).comp
      contMDiff_snd
  tensor0SFieldSmulByFun (∞ : WithTop ℕ∞) _ h1 (tensor0SFieldProduct (∞ : WithTop ℕ∞) θ θ) +
    tensor0SFieldSmulByFun (∞ : WithTop ℕ∞) _ h2 η

theorem ricciFlowErrorField_eq_derivWithin {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (gstar : ℝ → SmoothRiemannianMetric CylModel Cyl)
    (hg : ∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ (p : Cyl) (v w : TangentSpace CylModel p),
      (gstar t).inner p v w = slowReferenceCoeff a (1 - t) p v w)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) (p : Cyl) (v w : TangentSpace CylModel p) :
    derivWithin (fun s => (gstar s).inner p v w) (Set.Ico 0 1) t +
        2 * metricRicciAt (I := CylModel) (gstar t) p (vec2 v w) =
      ricciFlowErrorField a (1 - t) ha ha' (sub_pos.mpr ht.2) (by linarith [ht.1]) p ![v, w] := by
  have hlam : 0 < 1 - t := sub_pos.mpr ht.2
  have hlam1 : 1 - t ≤ 1 := by linarith [ht.1]
  have hgt_eq : gstar t = slowReferenceDoublyWarpedMetric a (1 - t) ha ha' hlam hlam1 := by
    apply SmoothRiemannianMetric.ext_inner
    intro q u₁ u₂
    rw [hg t ht q u₁ u₂, slowReferenceDoublyWarpedMetric_inner]
  have hdt : HasDerivWithinAt (fun s => (gstar s).inner p v w)
      ((4 * a * (1 - 2 * a) * (1 - t) / (slowReferenceU a (1 - t) p.2) ^ 2) * (v.2 * w.2) +
        (-(1 - 2 * a)) * sphereGS p.1 v.1 w.1) (Set.Ico 0 1) t := by
    have hdV := (hasDerivAt_slowReferenceV_time ha ha' ht.2 p.2).hasDerivWithinAt
      (s := Set.Ico 0 1)
    have hdU := (hasDerivAt_slowReferenceU_time a p.2 t).hasDerivWithinAt (s := Set.Ico 0 1)
    have hcomb := (hdV.mul_const (v.2 * w.2)).add (hdU.mul_const (sphereGS p.1 v.1 w.1))
    refine hcomb.congr (fun s hs => ?_) ?_
    · simp only [Pi.add_apply]
      rw [hg s hs p v w, slowReferenceCoeff_apply]
    · simp only [Pi.add_apply]
      rw [hg t ht p v w, slowReferenceCoeff_apply]
  have hu : UniqueDiffWithinAt ℝ (Set.Ico 0 1) t :=
    uniqueDiffOn_Ico 0 1 t ht
  rw [hdt.derivWithin hu, hgt_eq, metricRicciAt_slowReference_eq]
  have hVpos : 0 < slowReferenceV a (1 - t) p.2 :=
    lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)
  have hUpos : 0 < slowReferenceU a (1 - t) p.2 := slowReferenceU_pos ha ha' hlam
  have hsqV : Real.sqrt (slowReferenceV a (1 - t) p.2) *
      Real.sqrt (slowReferenceV a (1 - t) p.2) = slowReferenceV a (1 - t) p.2 :=
    Real.mul_self_sqrt hVpos.le
  have hU_eq : slowReferenceU a (1 - t) p.2 = (1 - 2 * a) * (1 - t) + a * p.2 ^ 2 := rfl
  unfold ricciFlowErrorField
  dsimp only [ContMDiffSection.coe_add, Pi.add_apply]
  change _ = slowGxxDivV a (1 - t) p.2 *
      (tensor0SFieldProduct (∞ : WithTop ℕ∞) (slowRadForm a (1 - t) ha ha' hlam hlam1)
        (slowRadForm a (1 - t) ha ha' hlam hlam1) p ![v, w]) +
      slowGSDivU a (1 - t) p.2 *
        slowSphTensor a (1 - t) ha ha' hlam hlam1 p ![v, w]
  rw [tensor0SField_product_apply,
    show (![v, w] ∘ Fin.castAdd 1) = ![v] from by funext i; fin_cases i; rfl,
    show (![v, w] ∘ Fin.natAdd 1) = ![w] from by funext i; fin_cases i; rfl]
  simp only [slowRadForm_apply, slowSphTensor_apply]
  unfold slowGxxDivV slowGSDivU slowKr slowKS
  rw [deriv_slowReferenceU]
  have hrad_id : (4 * a * (1 - 2 * a) * (1 - t) / (slowReferenceU a (1 - t) p.2) ^ 2) +
      4 * (-(a * (1 - 2 * a) * (1 - t)) /
          ((slowReferenceU a (1 - t) p.2) ^ 2 * slowReferenceV a (1 - t) p.2) +
        a * p.2 * deriv (slowReferenceV a (1 - t)) p.2 /
          (2 * slowReferenceU a (1 - t) p.2 * (slowReferenceV a (1 - t) p.2) ^ 2)) *
        slowReferenceV a (1 - t) p.2 =
      deriv (slowReferenceV a (1 - t)) p.2 * (2 * a * p.2) /
        (slowReferenceV a (1 - t) p.2 * slowReferenceU a (1 - t) p.2) := by
    field_simp [hUpos.ne', hVpos.ne']
    ring
  have hsph_id : -(1 - 2 * a) +
      (2 * (-(a * (1 - 2 * a) * (1 - t)) /
          ((slowReferenceU a (1 - t) p.2) ^ 2 * slowReferenceV a (1 - t) p.2) +
        a * p.2 * deriv (slowReferenceV a (1 - t)) p.2 /
          (2 * slowReferenceU a (1 - t) p.2 * (slowReferenceV a (1 - t) p.2) ^ 2)) +
      2 * (1 / (2 * slowReferenceU a (1 - t) p.2) -
        (a * p.2) ^ 2 /
          ((slowReferenceU a (1 - t) p.2) ^ 2 * slowReferenceV a (1 - t) p.2))) *
        slowReferenceU a (1 - t) p.2 =
      2 * a * (1 - (slowReferenceV a (1 - t) p.2)⁻¹) +
        2 * a * p.2 * deriv (slowReferenceV a (1 - t)) p.2 /
          (2 * (slowReferenceV a (1 - t) p.2) ^ 2) := by
    field_simp [hUpos.ne', hVpos.ne']
    rw [hU_eq]
    ring
  calc (4 * a * (1 - 2 * a) * (1 - t) / (slowReferenceU a (1 - t) p.2) ^ 2) * (v.2 * w.2) +
        -(1 - 2 * a) * sphereGS p.1 v.1 w.1 +
        ((4 * (-(a * (1 - 2 * a) * (1 - t)) /
            ((slowReferenceU a (1 - t) p.2) ^ 2 * slowReferenceV a (1 - t) p.2) +
          a * p.2 * deriv (slowReferenceV a (1 - t)) p.2 /
            (2 * slowReferenceU a (1 - t) p.2 * (slowReferenceV a (1 - t) p.2) ^ 2))) *
            (Real.sqrt (slowReferenceV a (1 - t) p.2) * v.2 *
              (Real.sqrt (slowReferenceV a (1 - t) p.2) * w.2)) +
          (2 * (-(a * (1 - 2 * a) * (1 - t)) /
              ((slowReferenceU a (1 - t) p.2) ^ 2 * slowReferenceV a (1 - t) p.2) +
            a * p.2 * deriv (slowReferenceV a (1 - t)) p.2 /
              (2 * slowReferenceU a (1 - t) p.2 * (slowReferenceV a (1 - t) p.2) ^ 2)) +
          2 * (1 / (2 * slowReferenceU a (1 - t) p.2) -
            (a * p.2) ^ 2 /
              ((slowReferenceU a (1 - t) p.2) ^ 2 * slowReferenceV a (1 - t) p.2))) *
            (slowReferenceU a (1 - t) p.2 * sphereGS p.1 v.1 w.1))
      = ((4 * a * (1 - 2 * a) * (1 - t) / (slowReferenceU a (1 - t) p.2) ^ 2) +
          4 * (-(a * (1 - 2 * a) * (1 - t)) /
              ((slowReferenceU a (1 - t) p.2) ^ 2 * slowReferenceV a (1 - t) p.2) +
            a * p.2 * deriv (slowReferenceV a (1 - t)) p.2 /
              (2 * slowReferenceU a (1 - t) p.2 * (slowReferenceV a (1 - t) p.2) ^ 2)) *
            slowReferenceV a (1 - t) p.2) * (v.2 * w.2) +
          (-(1 - 2 * a) +
            (2 * (-(a * (1 - 2 * a) * (1 - t)) /
                ((slowReferenceU a (1 - t) p.2) ^ 2 * slowReferenceV a (1 - t) p.2) +
              a * p.2 * deriv (slowReferenceV a (1 - t)) p.2 /
                (2 * slowReferenceU a (1 - t) p.2 * (slowReferenceV a (1 - t) p.2) ^ 2)) +
            2 * (1 / (2 * slowReferenceU a (1 - t) p.2) -
              (a * p.2) ^ 2 /
                ((slowReferenceU a (1 - t) p.2) ^ 2 * slowReferenceV a (1 - t) p.2))) *
              slowReferenceU a (1 - t) p.2) * sphereGS p.1 v.1 w.1 := by
        rw [show Real.sqrt (slowReferenceV a (1 - t) p.2) * v.2 *
            (Real.sqrt (slowReferenceV a (1 - t) p.2) * w.2) =
            (Real.sqrt (slowReferenceV a (1 - t) p.2) *
              Real.sqrt (slowReferenceV a (1 - t) p.2)) * (v.2 * w.2) by ring, hsqV]
        ring
    _ = (deriv (slowReferenceV a (1 - t)) p.2 * (2 * a * p.2) /
          (slowReferenceV a (1 - t) p.2 * slowReferenceU a (1 - t) p.2)) * (v.2 * w.2) +
          (2 * a * (1 - (slowReferenceV a (1 - t) p.2)⁻¹) +
            2 * a * p.2 * deriv (slowReferenceV a (1 - t)) p.2 /
              (2 * (slowReferenceV a (1 - t) p.2) ^ 2)) * sphereGS p.1 v.1 w.1 := by
        rw [hrad_id, hsph_id]
    _ = _ := by
        rw [show Real.sqrt (slowReferenceV a (1 - t) p.2) * v.2 *
            (Real.sqrt (slowReferenceV a (1 - t) p.2) * w.2) =
            (Real.sqrt (slowReferenceV a (1 - t) p.2) *
              Real.sqrt (slowReferenceV a (1 - t) p.2)) * (v.2 * w.2) by ring, hsqV]
        field_simp [hUpos.ne', hVpos.ne']

end TensorAlgebra

/-! ## 5. Higher-order covariant jets, invariant eigenvalue bound, and audit -/

section HigherOrderAndAudit

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.CheegerGromovCompactness

lemma slow_covStep_neg {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    covStep (I := I) g s (-A) = -covStep (I := I) g s A := by
  have h1 : (-A) = (-1 : ℝ) • A := (neg_one_smul ℝ A).symm
  rw [h1, covStep_smul, neg_one_smul]

lemma slow_covStep_add {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    covStep (I := I) g s (A + B) = covStep (I := I) g s A + covStep (I := I) g s B := by
  have h1 : A + B = A - (-B) := (sub_neg_eq_add A B).symm
  rw [h1, covStep_sub, slow_covStep_neg, sub_neg_eq_add]

lemma normSq0S_smul_cyl (g : SmoothRiemannianMetric CylModel Cyl) (p : Cyl) (s : ℕ)
    (c : ℝ) (T : Tensor0SSpace s CylModel p) :
    normSq0S (I := CylModel) g p s (c • T) = c ^ 2 * normSq0S (I := CylModel) g p s T := by
  simp only [normSq0S_eq_inner, inner0S_smul_left, inner0S_smul_right]
  ring

lemma sqrt_normSq0S_smul_cyl (g : SmoothRiemannianMetric CylModel Cyl) (p : Cyl) (s : ℕ)
    (c : ℝ) (T : Tensor0SSpace s CylModel p) :
    Real.sqrt (normSq0S (I := CylModel) g p s (c • T)) =
      |c| * Real.sqrt (normSq0S (I := CylModel) g p s T) := by
  rw [normSq0S_smul_cyl, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma normSq0S_slowRadForm (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (p : Cyl) :
    normSq0S (I := CylModel) (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) p 1
        (slowRadForm a lam ha ha' hlam hlam1 p) = 1 := by
  let B := slowCylFrame a lam ha ha' hlam hlam1 p
  have hVpos : 0 < slowReferenceV a lam p.2 :=
    lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)
  rw [normSq0S_eq_sum_slowCylFrame]
  have hterm : ∀ idx : Fin 1 → Fin 3,
      (slowRadForm a lam ha ha' hlam hlam1 p (fun r => B (idx r))) ^ 2 =
      if idx 0 = 0 then (1 : ℝ) else 0 := by
    intro idx
    have heq : (fun r : Fin 1 => B (idx r)) = ![B (idx 0)] := by
      funext r; fin_cases r; rfl
    rw [heq, slowRadForm_apply]
    refine Fin.cases ?_ ?_ (idx 0)
    · rw [slowCylFrame_zero]
      simp only [↓reduceIte]
      rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hVpos).ne', one_pow]
    · intro i
      rw [slowCylFrame_succ]
      simp
  calc (∑ idx : Fin 1 → Fin 3,
        (slowRadForm a lam ha ha' hlam hlam1 p (fun r => B (idx r))) ^ 2)
      = ∑ k : Fin 3, if k = 0 then (1 : ℝ) else 0 :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _
          (fun k : Fin 3 => if k = 0 then (1 : ℝ) else 0) (fun idx => hterm idx)
    _ = 1 := by simp

lemma slowSphTensor_slowCylFrame (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (p : Cyl)
    (k0 k1 : Fin 3) :
    slowSphTensor a lam ha ha' hlam hlam1 p
        ![slowCylFrame a lam ha ha' hlam hlam1 p k0,
          slowCylFrame a lam ha ha' hlam hlam1 p k1] =
      if (k0 = 1 ∧ k1 = 1) ∨ (k0 = 2 ∧ k1 = 2) then (1 : ℝ) else 0 := by
  let B := slowCylFrame a lam ha ha' hlam hlam1 p
  have hUpos : 0 < slowReferenceU a lam p.2 := slowReferenceU_pos ha ha' hlam
  have hB0 : B 0 = ((0 : TangentSpace (𝓡 2) p.1),
      (Real.sqrt (slowReferenceV a lam p.2))⁻¹) :=
    slowCylFrame_zero a lam ha ha' hlam hlam1 p
  have hB1 : B 1 = ((Real.sqrt (slowReferenceU a lam p.2))⁻¹ • slowSphereFrame p.1 0,
      (0 : ℝ)) :=
    slowCylFrame_succ a lam ha ha' hlam hlam1 p 0
  have hB2 : B 2 = ((Real.sqrt (slowReferenceU a lam p.2))⁻¹ • slowSphereFrame p.1 1,
      (0 : ℝ)) :=
    slowCylFrame_succ a lam ha ha' hlam hlam1 p 1
  change slowSphTensor a lam ha ha' hlam hlam1 p ![B k0, B k1] = _
  rw [slowSphTensor_apply]
  fin_cases k0 <;> fin_cases k1 <;> dsimp
  · rw [hB0]; erw [sphereGS_eq_cylinderSphereMetric]
    dsimp only; rw [smInner_zero_left]; simp
  · rw [hB0, hB1]; erw [sphereGS_eq_cylinderSphereMetric]
    dsimp only; rw [smInner_zero_left]; simp
  · rw [hB0, hB2]; erw [sphereGS_eq_cylinderSphereMetric]
    dsimp only; rw [smInner_zero_left]; simp
  · rw [hB1, hB0]; erw [sphereGS_eq_cylinderSphereMetric]
    dsimp only; rw [smInner_zero_right]; simp
  · rw [hB1]; erw [sphereGS_eq_cylinderSphereMetric]
    dsimp only
    rw [smInner_smul_left, smInner_smul_right, slowSphereFrame_orthonormal p.1 0 0]
    simp only [↓reduceIte, mul_one, ← mul_inv, Real.mul_self_sqrt hUpos.le]
    exact mul_inv_cancel₀ hUpos.ne'
  · rw [hB1, hB2]; erw [sphereGS_eq_cylinderSphereMetric]
    dsimp only
    rw [smInner_smul_left, smInner_smul_right, slowSphereFrame_orthonormal p.1 0 1]
    simp
  · rw [hB2, hB0]; erw [sphereGS_eq_cylinderSphereMetric]
    dsimp only; rw [smInner_zero_right]; simp
  · rw [hB2, hB1]; erw [sphereGS_eq_cylinderSphereMetric]
    dsimp only
    rw [smInner_smul_left, smInner_smul_right, slowSphereFrame_orthonormal p.1 1 0]
    simp
  · rw [hB2]; erw [sphereGS_eq_cylinderSphereMetric]
    dsimp only
    rw [smInner_smul_left, smInner_smul_right, slowSphereFrame_orthonormal p.1 1 1]
    simp only [↓reduceIte, mul_one, ← mul_inv, Real.mul_self_sqrt hUpos.le]
    exact mul_inv_cancel₀ hUpos.ne'

lemma normSq0S_slowSphTensor (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (p : Cyl) :
    normSq0S (I := CylModel) (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) p 2
        (slowSphTensor a lam ha ha' hlam hlam1 p) = 2 := by
  let B := slowCylFrame a lam ha ha' hlam hlam1 p
  rw [normSq0S_eq_sum_slowCylFrame]
  have hidx : ∀ idx : Fin 2 → Fin 3,
      (slowSphTensor a lam ha ha' hlam hlam1 p (fun r => B (idx r))) ^ 2 =
      if (idx 0 = 1 ∧ idx 1 = 1) ∨ (idx 0 = 2 ∧ idx 1 = 2) then (1 : ℝ) else 0 := by
    intro idx
    have heq : (fun r : Fin 2 => B (idx r)) = ![B (idx 0), B (idx 1)] := by
      funext r; fin_cases r <;> rfl
    rw [heq, slowSphTensor_slowCylFrame]
    split_ifs <;> norm_num
  have he := Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _
    (fun q : Fin 3 × Fin 3 =>
      if (q.1 = 1 ∧ q.2 = 1) ∨ (q.1 = 2 ∧ q.2 = 2) then (1 : ℝ) else 0)
    (fun idx => by simpa [finTwoArrowEquiv] using hidx idx)
  rw [he, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  norm_num

/-- Uniform weighted `(0, s)`-tensor norm bound over all `0 < a ≤ 1/10`, `0 < lam ≤ 1`, and
`p : Cyl`. -/
def HasSlowTensorBound (s : ℕ) (w : ℝ) (M0 : ℝ → ℝ → ℝ)
    (T : ∀ (a lam : ℝ), 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 →
      Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) s) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (a lam : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (p : Cyl),
      Real.sqrt (normSq0S (I := CylModel)
        (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) p s
        (T a lam ha ha' hlam hlam1 p)) ≤
        C * M0 a lam * (slowReferenceU a lam p.2) ^ (-w / 2)

/-- Inductive algebra of smooth `(0, s)`-tensor families closed under tensor operations,
height-dependent smooth scalar multiplications (`HasSlowWeightFam`), and covariant
differentiation `covStep`. -/
inductive IsSlowTensorFam :
    (s : ℕ) → ℝ → (ℝ → ℝ → ℝ) →
    (∀ (a lam : ℝ), 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 →
      Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) s) → Prop
  | zero (s : ℕ) (w : ℝ) (M0 : ℝ → ℝ → ℝ)
      (hM : ∀ a lam, 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 → 0 ≤ M0 a lam) :
      IsSlowTensorFam s w M0 (fun _ _ _ _ _ _ => 0)
  | radForm :
      IsSlowTensorFam 1 0 (fun _ _ => 1) slowRadForm
  | sphTensor :
      IsSlowTensorFam 2 0 (fun _ _ => 1) slowSphTensor
  | neg {s w M0 T} :
      IsSlowTensorFam s w M0 T →
      IsSlowTensorFam s w M0 (fun a lam ha ha' hlam hlam1 => -T a lam ha ha' hlam hlam1)
  | add {s w M0 T₁ T₂} :
      IsSlowTensorFam s w M0 T₁ → IsSlowTensorFam s w M0 T₂ →
      IsSlowTensorFam s w M0 (fun a lam ha ha' hlam hlam1 =>
        T₁ a lam ha ha' hlam hlam1 + T₂ a lam ha ha' hlam hlam1)
  | sub {s w M0 T₁ T₂} :
      IsSlowTensorFam s w M0 T₁ → IsSlowTensorFam s w M0 T₂ →
      IsSlowTensorFam s w M0 (fun a lam ha ha' hlam hlam1 =>
        T₁ a lam ha ha' hlam hlam1 - T₂ a lam ha ha' hlam hlam1)
  | domDomCongr {s s' w M0} (e : Fin s ≃ Fin s') {T} :
      IsSlowTensorFam s w M0 T →
      IsSlowTensorFam s' w M0 (fun a lam ha ha' hlam hlam1 =>
        Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e (T a lam ha ha' hlam hlam1))
  | product {s₁ s₂ w₁ w₂ M₁ M₂ T₁ T₂} :
      IsSlowTensorFam s₁ w₁ M₁ T₁ → IsSlowTensorFam s₂ w₂ M₂ T₂ →
      IsSlowTensorFam (s₁ + s₂) (w₁ + w₂) (fun a lam => M₁ a lam * M₂ a lam)
        (fun a lam ha ha' hlam hlam1 =>
          tensor0SFieldProduct (∞ : WithTop ℕ∞)
            (T₁ a lam ha ha' hlam hlam1) (T₂ a lam ha ha' hlam hlam1))
  | smulByHeight {s w₁ w₂ M₁ M₂} {φ : ℝ → ℝ → ℝ → ℝ}
      (hφ : HasSlowWeightFam w₁ M₁ φ)
      (hM1 : ∀ a lam, 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 → 0 ≤ M₁ a lam) {T} :
      IsSlowTensorFam s w₂ M₂ T →
      IsSlowTensorFam s (w₁ + w₂) (fun a lam => M₁ a lam * M₂ a lam)
        (fun a lam ha ha' hlam hlam1 =>
          tensor0SFieldSmulByFun (∞ : WithTop ℕ∞) (fun q : Cyl => φ a lam q.2)
            ((contMDiff_iff_contDiff.mpr (hφ.contDiff ha ha' hlam hlam1)).comp contMDiff_snd)
            (T a lam ha ha' hlam hlam1))
  | mono_M0 {s w M0 M1 T}
      (hM : ∀ a lam, 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 → M0 a lam ≤ M1 a lam) :
      IsSlowTensorFam s w M0 T → IsSlowTensorFam s w M1 T
  | castWeight {s w w' M0 T} (hw : w = w') :
      IsSlowTensorFam s w M0 T → IsSlowTensorFam s w' M0 T
  | castFam {s w M0 T T'}
      (hT : ∀ a lam ha ha' hlam hlam1, T a lam ha ha' hlam hlam1 = T' a lam ha ha' hlam hlam1) :
      IsSlowTensorFam s w M0 T → IsSlowTensorFam s w M0 T'

lemma IsSlowTensorFam.nonneg_M0 {s : ℕ} {w : ℝ} {M0 : ℝ → ℝ → ℝ}
    {T : ∀ (a lam : ℝ), 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 →
      Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) s}
    (hT : IsSlowTensorFam s w M0 T) :
    ∀ a lam, 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 → 0 ≤ M0 a lam := by
  induction hT with
  | zero _ _ _ hM => exact hM
  | radForm => intro _ _ _ _ _ _; norm_num
  | sphTensor => intro _ _ _ _ _ _; norm_num
  | neg _ ih => exact ih
  | add _ _ ih1 _ => exact ih1
  | sub _ _ ih1 _ => exact ih1
  | domDomCongr _ _ ih => exact ih
  | product _ _ ih1 ih2 =>
    intro a lam ha ha' hlam hlam1
    exact mul_nonneg (ih1 a lam ha ha' hlam hlam1) (ih2 a lam ha ha' hlam hlam1)
  | smulByHeight _ hM1 _ ih =>
    intro a lam ha ha' hlam hlam1
    exact mul_nonneg (hM1 a lam ha ha' hlam hlam1) (ih a lam ha ha' hlam hlam1)
  | mono_M0 hM _ ih =>
    intro a lam ha ha' hlam hlam1
    exact le_trans (ih a lam ha ha' hlam hlam1) (hM a lam ha ha' hlam hlam1)
  | castWeight _ _ ih => exact ih
  | castFam _ _ ih => exact ih

lemma IsSlowTensorFam.bound {s : ℕ} {w : ℝ} {M0 : ℝ → ℝ → ℝ}
    {T : ∀ (a lam : ℝ), 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 →
      Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) s}
    (hT : IsSlowTensorFam s w M0 T) : HasSlowTensorBound s w M0 T := by
  induction hT with
  | zero s w M0 _ =>
    refine ⟨0, le_rfl, fun a lam ha ha' hlam hlam1 p => ?_⟩
    change Real.sqrt (normSq0S (I := CylModel) _ p s 0) ≤ _
    have h0 : (0 : Tensor0SSpace s CylModel p) = (0 : ℝ) • 0 := by simp
    rw [h0, normSq0S_smul_cyl]
    simp
  | radForm =>
    refine ⟨1, zero_le_one, fun a lam ha ha' hlam hlam1 p => ?_⟩
    rw [normSq0S_slowRadForm, Real.sqrt_one]
    simp
  | sphTensor =>
    refine ⟨2, by norm_num, fun a lam ha ha' hlam hlam1 p => ?_⟩
    rw [normSq0S_slowSphTensor]
    simp only [mul_one, neg_zero, zero_div, Real.rpow_zero]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  | neg _ ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C, hC, fun a lam ha ha' hlam hlam1 p => ?_⟩
    change Real.sqrt (normSq0S (I := CylModel) _ p _ (-_)) ≤ _
    rw [normSq0S_neg]
    exact h a lam ha ha' hlam hlam1 p
  | add _ _ ih1 ih2 =>
    obtain ⟨C₁, hC₁, h₁⟩ := ih1
    obtain ⟨C₂, hC₂, h₂⟩ := ih2
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun a lam ha ha' hlam hlam1 p => ?_⟩
    change Real.sqrt (normSq0S (I := CylModel) _ p _ (_ + _)) ≤ _
    calc Real.sqrt (normSq0S (I := CylModel) _ p _ (_ + _))
        ≤ Real.sqrt (normSq0S (I := CylModel) _ p _ _) +
            Real.sqrt (normSq0S (I := CylModel) _ p _ _) := sqrt_normSq0S_add_le _ p _ _ _
      _ ≤ C₁ * _ * _ + C₂ * _ * _ :=
          add_le_add (h₁ a lam ha ha' hlam hlam1 p) (h₂ a lam ha ha' hlam hlam1 p)
      _ = (C₁ + C₂) * _ * _ := by ring
  | sub _ _ ih1 ih2 =>
    obtain ⟨C₁, hC₁, h₁⟩ := ih1
    obtain ⟨C₂, hC₂, h₂⟩ := ih2
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun a lam ha ha' hlam hlam1 p => ?_⟩
    change Real.sqrt (normSq0S (I := CylModel) _ p _ (_ - _)) ≤ _
    calc Real.sqrt (normSq0S (I := CylModel) _ p _ (_ - _))
        ≤ Real.sqrt (normSq0S (I := CylModel) _ p _ _) +
            Real.sqrt (normSq0S (I := CylModel) _ p _ _) := sqrt_normSq0S_sub_le _ p _ _ _
      _ ≤ C₁ * _ * _ + C₂ * _ * _ :=
          add_le_add (h₁ a lam ha ha' hlam hlam1 p) (h₂ a lam ha ha' hlam hlam1 p)
      _ = (C₁ + C₂) * _ * _ := by ring
  | domDomCongr e _ ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C, hC, fun a lam ha ha' hlam hlam1 p => ?_⟩
    dsimp only
    rw [Tensor0SField.domDomCongr_apply,
      Tensor0SBundle.normSq0S_domDomCongr (I := CylModel) _ p
        (slowCylFrame a lam ha ha' hlam hlam1 p)
        (Tensor0SBundle.metricInverseInBasis_of_orthonormal _ _
          (slowCylFrame_orthonormal a lam ha ha' hlam hlam1 p)) e _]
    exact h a lam ha ha' hlam hlam1 p
  | @product s₁ s₂ w₁ w₂ M₁ M₂ T₁ T₂ hT1 hT2 ih1 ih2 =>
    obtain ⟨C₁, hC₁, h₁⟩ := ih1
    obtain ⟨C₂, hC₂, h₂⟩ := ih2
    refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun a lam ha ha' hlam hlam1 p => ?_⟩
    have hUpos : 0 < slowReferenceU a lam p.2 := slowReferenceU_pos ha ha' hlam
    have hM1 := hT1.nonneg_M0 a lam ha ha' hlam hlam1
    have hM2 := hT2.nonneg_M0 a lam ha ha' hlam hlam1
    dsimp only
    rw [Tensor0SBundle.normSq0S_product (I := CylModel) _ p
        (slowCylFrame a lam ha ha' hlam hlam1 p)
        (Tensor0SBundle.metricInverseInBasis_of_orthonormal _ _
          (slowCylFrame_orthonormal a lam ha ha' hlam hlam1 p)) _ _,
      Real.sqrt_mul (normSq0S_nonneg _ p _ _)]
    calc Real.sqrt (normSq0S (I := CylModel) _ p s₁ (T₁ a lam ha ha' hlam hlam1 p)) *
          Real.sqrt (normSq0S (I := CylModel) _ p s₂ (T₂ a lam ha ha' hlam hlam1 p))
        ≤ (C₁ * M₁ a lam * (slowReferenceU a lam p.2) ^ (-w₁ / 2)) *
            (C₂ * M₂ a lam * (slowReferenceU a lam p.2) ^ (-w₂ / 2)) :=
          mul_le_mul (h₁ a lam ha ha' hlam hlam1 p) (h₂ a lam ha ha' hlam hlam1 p)
            (Real.sqrt_nonneg _) (by positivity)
      _ = (C₁ * C₂) * (M₁ a lam * M₂ a lam) *
            ((slowReferenceU a lam p.2) ^ (-w₁ / 2) *
              (slowReferenceU a lam p.2) ^ (-w₂ / 2)) := by ring
      _ = (C₁ * C₂) * (M₁ a lam * M₂ a lam) *
            (slowReferenceU a lam p.2) ^ (-(w₁ + w₂) / 2) := by
          rw [← Real.rpow_add hUpos]; congr 2; ring
  | @smulByHeight s w₁ w₂ M₁ M₂ φ hφ hM1 T hT ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := hφ.2 0
    obtain ⟨C₂, hC₂, h₂⟩ := ih
    refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun a lam ha ha' hlam hlam1 p => ?_⟩
    have hUpos : 0 < slowReferenceU a lam p.2 := slowReferenceU_pos ha ha' hlam
    have hb₁ := h₁ a lam p.2 ha ha' hlam hlam1
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one] at hb₁
    have hM1p : 0 ≤ M₁ a lam := hM1 a lam ha ha' hlam hlam1
    have hM2 := hT.nonneg_M0 a lam ha ha' hlam hlam1
    dsimp only
    rw [tensor0SField_smulByFun_apply, sqrt_normSq0S_smul_cyl]
    calc |φ a lam p.2| * Real.sqrt (normSq0S (I := CylModel) _ p s (T a lam ha ha' hlam hlam1 p))
        ≤ (C₁ * M₁ a lam * (slowReferenceU a lam p.2) ^ (-w₁ / 2)) *
            (C₂ * M₂ a lam * (slowReferenceU a lam p.2) ^ (-w₂ / 2)) :=
          mul_le_mul hb₁ (h₂ a lam ha ha' hlam hlam1 p) (Real.sqrt_nonneg _) (by positivity)
      _ = (C₁ * C₂) * (M₁ a lam * M₂ a lam) *
            ((slowReferenceU a lam p.2) ^ (-w₁ / 2) *
              (slowReferenceU a lam p.2) ^ (-w₂ / 2)) := by ring
      _ = (C₁ * C₂) * (M₁ a lam * M₂ a lam) *
            (slowReferenceU a lam p.2) ^ (-(w₁ + w₂) / 2) := by
          rw [← Real.rpow_add hUpos]; congr 2; ring
  | mono_M0 hM _ ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C, hC, fun a lam ha ha' hlam hlam1 p => ?_⟩
    refine le_trans (h a lam ha ha' hlam hlam1 p) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM a lam ha ha' hlam hlam1) hC)
      (Real.rpow_pos_of_pos (slowReferenceU_pos ha ha' hlam) _).le
  | castWeight hw _ ih =>
    subst hw; exact ih
  | castFam hT _ ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C, hC, fun a lam ha ha' hlam hlam1 p => ?_⟩
    rw [← hT a lam ha ha' hlam hlam1]
    exact h a lam ha ha' hlam hlam1 p

lemma slow_covStep_domDomCongr_frontExtend {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {s s' : ℕ} (e : Fin s ≃ Fin s')
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    _root_.DifferentialGeometry.CheegerGromovCompactness.covStep (I := I) g s'
        (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e A) =
      Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (frontExtendEquiv e)
        (_root_.DifferentialGeometry.CheegerGromovCompactness.covStep (I := I) g s A) := by
  refine DFunLike.ext _ _ fun x => ?_
  rw [covStep_apply, Tensor0SField.domDomCongr_apply, covStep_apply,
    totalNabla0SFun_domDomCongr]

lemma IsSlowTensorFam.covStep {s : ℕ} {w : ℝ} {M0 : ℝ → ℝ → ℝ}
    {T : ∀ (a lam : ℝ), 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 →
      Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) s}
    (hT : IsSlowTensorFam s w M0 T) :
    IsSlowTensorFam (s + 1) (w + 1) M0 (fun a lam ha ha' hlam hlam1 =>
      _root_.DifferentialGeometry.CheegerGromovCompactness.covStep (I := CylModel)
        (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) s
        (T a lam ha ha' hlam hlam1)) := by
  induction hT with
  | zero s w M0 hM =>
    refine IsSlowTensorFam.castFam (fun _ _ _ _ _ _ => (covStep_zero _ _).symm) ?_
    exact IsSlowTensorFam.zero (s + 1) (w + 1) M0 hM
  | radForm =>
    have hH : HasSlowWeightFam 1 (fun _ _ => (1 : ℝ))
        (fun a lam x => deriv (slowReferenceU a lam) x /
          (2 * slowReferenceU a lam x * Real.sqrt (slowReferenceV a lam x))) :=
      slowWeightFam_connectionH
    refine IsSlowTensorFam.castFam (fun a lam ha ha' hlam hlam1 =>
        (covStep_slowRadForm a lam ha ha' hlam hlam1).symm) ?_
    exact IsSlowTensorFam.castWeight (by ring)
      (IsSlowTensorFam.mono_M0 (fun _ _ _ _ _ _ => by norm_num)
        (IsSlowTensorFam.smulByHeight hH (fun _ _ _ _ _ _ => zero_le_one)
          IsSlowTensorFam.sphTensor))
  | sphTensor =>
    have hdθ : IsSlowTensorFam 2 (0 + 1) (fun _ _ => 1)
        (fun a lam ha ha' hlam hlam1 =>
          _root_.DifferentialGeometry.CheegerGromovCompactness.covStep (I := CylModel)
            (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) 1
            (slowRadForm a lam ha ha' hlam hlam1)) := by
      have hH : HasSlowWeightFam 1 (fun _ _ => (1 : ℝ))
          (fun a lam x => deriv (slowReferenceU a lam) x /
            (2 * slowReferenceU a lam x * Real.sqrt (slowReferenceV a lam x))) :=
        slowWeightFam_connectionH
      refine IsSlowTensorFam.castFam (fun a lam ha ha' hlam hlam1 =>
          (covStep_slowRadForm a lam ha ha' hlam hlam1).symm) ?_
      exact IsSlowTensorFam.castWeight (by ring)
        (IsSlowTensorFam.mono_M0 (fun _ _ _ _ _ _ => by norm_num)
          (IsSlowTensorFam.smulByHeight hH (fun _ _ _ _ _ _ => zero_le_one)
            IsSlowTensorFam.sphTensor))
    refine IsSlowTensorFam.castFam (fun a lam ha ha' hlam hlam1 =>
        (covStep_slowSphTensor a lam ha ha' hlam hlam1).symm) ?_
    refine IsSlowTensorFam.neg (IsSlowTensorFam.add ?_ ?_)
    · exact IsSlowTensorFam.castWeight (by ring)
        (IsSlowTensorFam.mono_M0 (fun _ _ _ _ _ _ => by norm_num)
          (IsSlowTensorFam.domDomCongr (leibnizLeftEquiv 1 1)
            (IsSlowTensorFam.product hdθ IsSlowTensorFam.radForm)))
    · exact IsSlowTensorFam.castWeight (by ring)
        (IsSlowTensorFam.mono_M0 (fun _ _ _ _ _ _ => by norm_num)
          (IsSlowTensorFam.domDomCongr (leibnizRightEquiv 1 1)
            (IsSlowTensorFam.product IsSlowTensorFam.radForm hdθ)))
  | neg _ ih =>
    refine IsSlowTensorFam.castFam
      (fun a lam ha ha' hlam hlam1 => (slow_covStep_neg _ _ _).symm)
      (IsSlowTensorFam.neg ih)
  | add _ _ ih1 ih2 =>
    refine IsSlowTensorFam.castFam
      (fun a lam ha ha' hlam hlam1 => (slow_covStep_add _ _ _ _).symm)
      (IsSlowTensorFam.add ih1 ih2)
  | sub _ _ ih1 ih2 =>
    refine IsSlowTensorFam.castFam
      (fun a lam ha ha' hlam hlam1 => (covStep_sub _ _ _ _).symm)
      (IsSlowTensorFam.sub ih1 ih2)
  | @domDomCongr s _ w M0 e T _ ih =>
    refine IsSlowTensorFam.castFam (fun a lam ha ha' hlam hlam1 =>
      (slow_covStep_domDomCongr_frontExtend _ e _).symm)
      (IsSlowTensorFam.domDomCongr (frontExtendEquiv e) ih)
  | @product s₁ s₂ w₁ w₂ M₁ M₂ T₁ T₂ hT1 hT2 ih1 ih2 =>
    refine IsSlowTensorFam.castFam (fun a lam ha ha' hlam hlam1 =>
        (slow_covStep_product _ _ _).symm) ?_
    refine IsSlowTensorFam.add ?_ ?_
    · exact IsSlowTensorFam.castWeight (by ring)
        (IsSlowTensorFam.domDomCongr (leibnizLeftEquiv s₁ s₂)
          (IsSlowTensorFam.product ih1 hT2))
    · exact IsSlowTensorFam.castWeight (by ring)
        (IsSlowTensorFam.domDomCongr (leibnizRightEquiv s₁ s₂)
          (IsSlowTensorFam.product hT1 ih2))
  | @smulByHeight s w₁ w₂ M₁ M₂ φ hφ hM1 T hT ih =>
    have hcoeff0 : HasSlowWeightFam (0 + (w₁ + 1)) M₁
        (fun a lam x => (Real.sqrt (slowReferenceV a lam x))⁻¹ * deriv (φ a lam) x) :=
      (slowWeightFam_V_inv_sqrt.mul hφ.deriv).mono_M0 (M1 := M₁)
        (fun a lam ha ha' hlam hlam1 => by
          have hsq : Real.sqrt a ≤ 1 := (Real.sqrt_le_one).mpr (by linarith)
          calc 1 * (Real.sqrt a * M₁ a lam) = Real.sqrt a * M₁ a lam := one_mul _
            _ ≤ 1 * M₁ a lam := mul_le_mul_of_nonneg_right hsq (hM1 a lam ha ha' hlam hlam1)
            _ = M₁ a lam := one_mul _)
    have hcoeff : HasSlowWeightFam (w₁ + 1) M₁
        (fun a lam x => (Real.sqrt (slowReferenceV a lam x))⁻¹ * deriv (φ a lam) x) := by
      simpa only [zero_add] using hcoeff0
    refine IsSlowTensorFam.castFam (fun a lam ha ha' hlam hlam1 =>
        (covStep_smulByFun _ _ _ _ _).symm) ?_
    refine IsSlowTensorFam.add ?_ ?_
    · have hdu : IsSlowTensorFam 1 (w₁ + 1) M₁
          (fun a lam ha ha' hlam hlam1 =>
            duSec (I := CylModel) (fun q : Cyl => φ a lam q.2)
              ((contMDiff_iff_contDiff.mpr (hφ.contDiff ha ha' hlam hlam1)).comp
                contMDiff_snd)) := by
        refine IsSlowTensorFam.castFam (fun a lam ha ha' hlam hlam1 =>
            (duSec_comp_height a lam ha ha' hlam hlam1
              (hφ.contDiff ha ha' hlam hlam1)).symm) ?_
        exact IsSlowTensorFam.castWeight (by ring)
          (IsSlowTensorFam.mono_M0 (fun _ _ _ _ _ _ => by rw [mul_one])
            (IsSlowTensorFam.smulByHeight hcoeff hM1 IsSlowTensorFam.radForm))
      exact IsSlowTensorFam.castWeight (by ring)
        (IsSlowTensorFam.domDomCongr (finCongr (Nat.add_comm 1 s))
          (IsSlowTensorFam.product hdu hT))
    · exact IsSlowTensorFam.castWeight (by ring) (IsSlowTensorFam.smulByHeight hφ hM1 ih)
  | mono_M0 hM _ ih => exact IsSlowTensorFam.mono_M0 hM ih
  | castWeight hw _ ih => subst hw; exact ih
  | castFam hT _ ih =>
    refine IsSlowTensorFam.castFam (fun a lam ha ha' hlam hlam1 => ?_) ih
    rw [hT a lam ha ha' hlam hlam1]

lemma IsSlowTensorFam.iterCov {s : ℕ} {w : ℝ} {M0 : ℝ → ℝ → ℝ}
    {T : ∀ (a lam : ℝ), 0 < a → a ≤ 1 / 10 → 0 < lam → lam ≤ 1 →
      Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) s}
    (hT : IsSlowTensorFam s w M0 T) :
    ∀ m : ℕ, IsSlowTensorFam (s + m) (w + (m : ℝ)) M0 (fun a lam ha ha' hlam hlam1 =>
      iterCov (I := CylModel)
        (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) s
        (T a lam ha ha' hlam hlam1) m)
  | 0 => hT.castWeight (by simp only [Nat.cast_zero, add_zero])
  | m + 1 => by
    have ih := hT.iterCov m
    refine .castFam (fun a lam ha ha' hlam hlam1 => ?_) (ih.covStep.castWeight (by push_cast; ring))
    rw [iterCov_succ]

lemma isSlowTensorFam_slowCurvSphForm :
    IsSlowTensorFam 4 0 (fun _ _ => 1) slowCurvSphForm := by
  unfold slowCurvSphForm
  let eA := slowPerm4 1 2 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let eB := slowPerm4 0 2 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine IsSlowTensorFam.sub ?_ ?_
  · exact IsSlowTensorFam.castWeight (by ring)
      (IsSlowTensorFam.mono_M0 (fun _ _ _ _ _ _ => by norm_num)
        (IsSlowTensorFam.domDomCongr eA
          (IsSlowTensorFam.product IsSlowTensorFam.sphTensor IsSlowTensorFam.sphTensor)))
  · exact IsSlowTensorFam.castWeight (by ring)
      (IsSlowTensorFam.mono_M0 (fun _ _ _ _ _ _ => by norm_num)
        (IsSlowTensorFam.domDomCongr eB
          (IsSlowTensorFam.product IsSlowTensorFam.sphTensor IsSlowTensorFam.sphTensor)))

lemma isSlowTensorFam_slowCurvRadForm :
    IsSlowTensorFam 4 0 (fun _ _ => 1) slowCurvRadForm := by
  unfold slowCurvRadForm
  have hrr : IsSlowTensorFam 2 0 (fun _ _ => 1)
      (fun a lam ha ha' hlam hlam1 =>
        tensor0SFieldProduct (∞ : WithTop ℕ∞)
          (slowRadForm a lam ha ha' hlam hlam1) (slowRadForm a lam ha ha' hlam hlam1)) :=
    IsSlowTensorFam.castWeight (w' := (0 : ℝ)) (by ring)
      (IsSlowTensorFam.mono_M0 (M1 := fun _ _ => (1 : ℝ)) (fun _ _ _ _ _ _ => by norm_num)
        (IsSlowTensorFam.product IsSlowTensorFam.radForm IsSlowTensorFam.radForm))
  have hT : IsSlowTensorFam 4 0 (fun _ _ => 1)
      (fun a lam ha ha' hlam hlam1 =>
        tensor0SFieldProduct (∞ : WithTop ℕ∞)
          (tensor0SFieldProduct (∞ : WithTop ℕ∞)
            (slowRadForm a lam ha ha' hlam hlam1) (slowRadForm a lam ha ha' hlam hlam1))
          (slowSphTensor a lam ha ha' hlam hlam1)) :=
    IsSlowTensorFam.castWeight (w' := (0 : ℝ)) (by ring)
      (IsSlowTensorFam.mono_M0 (M1 := fun _ _ => (1 : ℝ)) (fun _ _ _ _ _ _ => by norm_num)
        (IsSlowTensorFam.product hrr IsSlowTensorFam.sphTensor))
  let e0312 := slowPerm4 0 3 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let e1302 := slowPerm4 1 3 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let e0213 := slowPerm4 0 2 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let e1203 := slowPerm4 1 2 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact IsSlowTensorFam.add
    (IsSlowTensorFam.sub
      (IsSlowTensorFam.sub (IsSlowTensorFam.domDomCongr e0312 hT)
        (IsSlowTensorFam.domDomCongr e1302 hT))
      (IsSlowTensorFam.domDomCongr e0213 hT))
    (IsSlowTensorFam.domDomCongr e1203 hT)

lemma isSlowTensorFam_metricRm04 :
    IsSlowTensorFam 4 2 (fun _ _ => 1) (fun a lam ha ha' hlam hlam1 =>
      metricRm04 (I := CylModel) (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1)) := by
  refine IsSlowTensorFam.castFam (fun a lam ha ha' hlam hlam1 =>
      (metricRm04_slowReference_eq a lam ha ha' hlam hlam1).symm) ?_
  refine IsSlowTensorFam.add ?_ ?_
  · exact IsSlowTensorFam.castWeight (by ring)
      (IsSlowTensorFam.mono_M0 (fun _ _ _ _ _ _ => by norm_num)
        (IsSlowTensorFam.smulByHeight slowWeightFam_KS (fun _ _ _ _ _ _ => zero_le_one)
          isSlowTensorFam_slowCurvSphForm))
  · have hKr1 : HasSlowWeightFam 2 (fun _ _ => (1 : ℝ)) slowKr :=
      slowWeightFam_Kr.mono_M0 (M1 := fun _ _ => 1) fun _ _ _ ha' _ _ => by linarith
    exact IsSlowTensorFam.castWeight (by ring)
      (IsSlowTensorFam.mono_M0 (fun _ _ _ _ _ _ => by norm_num)
        (IsSlowTensorFam.smulByHeight hKr1 (fun _ _ _ _ _ _ => zero_le_one)
          isSlowTensorFam_slowCurvRadForm))

/-- Uniform curvature derivative bound `U^{1 + m / 2} |∇^m Rm_*|_{g_*} ≤ C_m`. -/
theorem curvatureDerivativeNorm_slowReference_le (m : ℕ) :
    ∃ Cm : ℝ, 0 < Cm ∧
      ∀ (a lam : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
        (p : Cyl),
        (slowReferenceU a lam p.2) ^ (1 + (m : ℝ) / 2) *
          curvatureDerivativeNorm (I := CylModel)
            (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) m p ≤ Cm := by
  obtain ⟨C, hC, hbound⟩ := (isSlowTensorFam_metricRm04.iterCov m).bound
  refine ⟨C + 1, by linarith, fun a lam ha ha' hlam hlam1 p => ?_⟩
  let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
  have hUpos : 0 < slowReferenceU a lam p.2 := slowReferenceU_pos ha ha' hlam
  have hcurv : curvatureDerivativeNorm (I := CylModel) G m p =
      Real.sqrt (normSq0S (I := CylModel) G p (4 + m)
        (iterCov (I := CylModel) G 4 (metricRm04 (I := CylModel) G) m p)) := by
    rw [curvatureDerivativeNorm_eq_curvDerivNorm]
    change Real.sqrt (normSq0S (I := CylModel) G p (m + 4) (curvCovDeriv (I := CylModel) G m p)) = _
    rw [curvCovDeriv_normSq_eq]
  have hb := hbound a lam ha ha' hlam hlam1 p
  rw [← hcurv] at hb
  have hpow : (slowReferenceU a lam p.2) ^ (1 + (m : ℝ) / 2) *
      (slowReferenceU a lam p.2) ^ (-(2 + (m : ℝ)) / 2) = 1 := by
    rw [← Real.rpow_add hUpos]
    have hexp : 1 + (m : ℝ) / 2 + -(2 + (m : ℝ)) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  calc (slowReferenceU a lam p.2) ^ (1 + (m : ℝ) / 2) *
        curvatureDerivativeNorm (I := CylModel) G m p
      ≤ (slowReferenceU a lam p.2) ^ (1 + (m : ℝ) / 2) *
          (C * 1 * (slowReferenceU a lam p.2) ^ (-(2 + (m : ℝ)) / 2)) :=
        mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos hUpos _).le
    _ = C * ((slowReferenceU a lam p.2) ^ (1 + (m : ℝ) / 2) *
          (slowReferenceU a lam p.2) ^ (-(2 + (m : ℝ)) / 2)) := by ring
    _ = C := by rw [hpow, mul_one]
    _ ≤ C + 1 := by linarith

lemma isSlowTensorFam_ricciFlowErrorField :
    IsSlowTensorFam 2 2 (fun a lam => a ^ 2 * (1 + |Real.log lam|)) ricciFlowErrorField := by
  unfold ricciFlowErrorField
  refine .add ?_ ?_
  · have h1 : HasSlowWeightFam 2 (fun a lam => a ^ 2 * (1 + |Real.log lam|)) slowGxxDivV :=
      slowWeightFam_GxxDivV.mono_M0 (M1 := fun a lam => a ^ 2 * (1 + |Real.log lam|))
        fun a lam _ _ _ _ =>
          le_mul_of_one_le_right (sq_nonneg a) (by linarith [abs_nonneg (Real.log lam)])
    have hθθ : IsSlowTensorFam 2 0 (fun _ _ => 1)
        (fun a lam ha ha' hlam hlam1 =>
          tensor0SFieldProduct (∞ : WithTop ℕ∞)
            (slowRadForm a lam ha ha' hlam hlam1) (slowRadForm a lam ha ha' hlam hlam1)) :=
      (IsSlowTensorFam.product .radForm .radForm).mono_M0 (fun _ _ _ _ _ _ => by norm_num)
        |>.castWeight (by ring)
    exact (IsSlowTensorFam.smulByHeight h1
        (fun a lam _ _ _ _ => mul_nonneg (sq_nonneg a) (by positivity)) hθθ).mono_M0
      (fun _ _ _ _ _ _ => by rw [mul_one]) |>.castWeight (by ring)
  · exact (IsSlowTensorFam.smulByHeight slowWeightFam_GSDivU
        (fun a lam _ _ _ _ => mul_nonneg (sq_nonneg a) (by positivity)) .sphTensor).mono_M0
      (fun _ _ _ _ _ _ => by rw [mul_one]) |>.castWeight (by ring)

/-- Uniform Ricci-flow error jet bound
`U^{1 + m / 2} |∇^m (∂_t g_* + 2 Ric(g_*))|_{g_*} ≤ C_m a² (1 + |log λ|)`. -/
theorem ricciFlowErrorField_iterCov_le (m : ℕ) :
    ∃ Cm : ℝ, 0 < Cm ∧
      ∀ (a lam : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
        (p : Cyl),
        (slowReferenceU a lam p.2) ^ (1 + (m : ℝ) / 2) *
          Real.sqrt (normSq0S (I := CylModel)
            (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) p (2 + m)
            (iterCov (I := CylModel)
              (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) 2
              (ricciFlowErrorField a lam ha ha' hlam hlam1) m p)) ≤
          Cm * a ^ 2 * (1 + |Real.log lam|) := by
  obtain ⟨C, hC, hbound⟩ := (isSlowTensorFam_ricciFlowErrorField.iterCov m).bound
  refine ⟨C + 1, by linarith, fun a lam ha ha' hlam hlam1 p => ?_⟩
  let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
  have hUpos : 0 < slowReferenceU a lam p.2 := slowReferenceU_pos ha ha' hlam
  have hb := hbound a lam ha ha' hlam hlam1 p
  have hpow : (slowReferenceU a lam p.2) ^ (1 + (m : ℝ) / 2) *
      (slowReferenceU a lam p.2) ^ (-(2 + (m : ℝ)) / 2) = 1 := by
    rw [← Real.rpow_add hUpos]
    have hexp : 1 + (m : ℝ) / 2 + -(2 + (m : ℝ)) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hlog : 0 ≤ a ^ 2 * (1 + |Real.log lam|) := by positivity
  calc (slowReferenceU a lam p.2) ^ (1 + (m : ℝ) / 2) *
        Real.sqrt (normSq0S (I := CylModel) G p (2 + m)
          (iterCov (I := CylModel) G 2 (ricciFlowErrorField a lam ha ha' hlam hlam1) m p))
      ≤ (slowReferenceU a lam p.2) ^ (1 + (m : ℝ) / 2) *
          (C * (a ^ 2 * (1 + |Real.log lam|)) *
            (slowReferenceU a lam p.2) ^ (-(2 + (m : ℝ)) / 2)) :=
        mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos hUpos _).le
    _ = C * (a ^ 2 * (1 + |Real.log lam|)) *
          ((slowReferenceU a lam p.2) ^ (1 + (m : ℝ) / 2) *
            (slowReferenceU a lam p.2) ^ (-(2 + (m : ℝ)) / 2)) := by ring
    _ = C * a ^ 2 * (1 + |Real.log lam|) := by rw [hpow]; ring
    _ ≤ (C + 1) * a ^ 2 * (1 + |Real.log lam|) := by nlinarith

lemma exists_ricciFlowErrorTensorWithin {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (gstar : ℝ → SmoothRiemannianMetric CylModel Cyl)
    (hg : ∀ s : ℝ, s ∈ Set.Ico 0 1 → ∀ (p : Cyl) (v w : TangentSpace CylModel p),
      (gstar s).inner p v w = slowReferenceCoeff a (1 - s) p v w)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    ∃ E_t : Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) 2,
      ∀ (p : Cyl) (v w : TangentSpace CylModel p),
        E_t p ![v, w] = ricciFlowErrorWithinCoeff gstar t p v w := by
  refine ⟨ricciFlowErrorField a (1 - t) ha ha' (sub_pos.mpr ht.2) (by linarith [ht.1]),
    fun p v w => ?_⟩
  rw [ricciFlowErrorWithinCoeff, ← ricciFlowErrorField_eq_derivWithin ha ha' gstar hg ht p v w,
    metricRicciAt_apply_eq_ricciTensor]

lemma iterCov_ricciFlowErrorTensorWithin_bound (m : ℕ) :
    ∃ Cm : ℝ, 0 < Cm ∧
      ∀ (a : ℝ) (_ha : 0 < a) (_ha' : a ≤ 1 / 10)
        (gstar : ℝ → SmoothRiemannianMetric CylModel Cyl)
        (_hg : ∀ s : ℝ, s ∈ Set.Ico 0 1 → ∀ (p : Cyl) (v w : TangentSpace CylModel p),
          (gstar s).inner p v w = slowReferenceCoeff a (1 - s) p v w)
        {t : ℝ} (_ht : t ∈ Set.Ico 0 1)
        (E_t : Tensor0SField (𝕜 := ℝ) (I := CylModel) (M := Cyl) (n := (∞ : WithTop ℕ∞)) 2)
        (_hE : ∀ (p : Cyl) (v w : TangentSpace CylModel p),
          E_t p ![v, w] = ricciFlowErrorWithinCoeff gstar t p v w) (p : Cyl),
        (slowReferenceU a (1 - t) p.2) ^ (1 + (m : ℝ) / 2) *
          Real.sqrt (normSq0S (I := CylModel) (gstar t) p (2 + m)
            (iterCov (I := CylModel) (gstar t) 2 E_t m p)) ≤
          Cm * a ^ 2 * (1 + |Real.log (1 - t)|) := by
  obtain ⟨Cm, hCm, hb⟩ := ricciFlowErrorField_iterCov_le m
  refine ⟨Cm, hCm, fun a ha ha' gstar hg {t} ht E_t hE p => ?_⟩
  have hlam : 0 < 1 - t := sub_pos.mpr ht.2
  have hlam1 : 1 - t ≤ 1 := by linarith [ht.1]
  have hg_eq : gstar t = slowReferenceDoublyWarpedMetric a (1 - t) ha ha' hlam hlam1 :=
    gstar_eq_slowReferenceDoublyWarpedMetric ha ha' gstar hg ht
  have hE_eq : E_t = ricciFlowErrorField a (1 - t) ha ha' hlam hlam1 := by
    refine DFunLike.ext _ _ fun q => ?_
    apply Tensor0SBundle.tensor0SSpace_ext 2 q
    intro v
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv, hE q (v 0) (v 1), ricciFlowErrorWithinCoeff, ← metricRicciAt_apply_eq_ricciTensor]
    change derivWithin (fun s => (gstar s).inner q (v 0) (v 1)) (Set.Ico 0 1) t +
        2 * metricRicciAt (I := CylModel) (gstar t) q (vec2 (v 0) (v 1)) = _
    exact ricciFlowErrorField_eq_derivWithin ha ha' gstar hg ht q (v 0) (v 1)
  rw [hg_eq, hE_eq]
  exact hb a (1 - t) ha ha' hlam hlam1 p

/-! ### Invariant curvature operator pairing and `λ_max(Rm_*)` bound -/

lemma curvatureOperatorPairingInv_eq_sum_orthonormal {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis Idx ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    curvatureOperatorPairingInv (I := I) g x h =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        metricRm04 (I := I) g x ![b i, b j, b k, b l] * h (b i) (b l) * h (b j) (b k) := by
  let H := bilinToTensor02 (I := I) x h
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap (1 : Fin 4) 3)
  have hinv := metricInverseInBasis_identity_of_orthonormal (I := I) g b hb
  unfold curvatureOperatorPairingInv
  rw [inner0S_eq_coord (I := I) g x 4 b (identityInvMetric (Idx := Idx)) hinv,
    coordInner0S_identity_eq_sum (I := I) (x := x) 4 (metricRm04 (I := I) g x)
      ((Tensor0SSpace.product H H).domDomCongr σ) b]
  rw [sum_fin_succ_fun 3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_fin_succ_fun 2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_fin_succ_fun 1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_fin_one_fun]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hvec : (fun r : Fin 4 =>
      b ((Fin.cons (α := fun _ => Idx) i
        (Fin.cons (α := fun _ => Idx) j
          (Fin.cons (α := fun _ => Idx) k (fun _ : Fin 1 => l)))) r)) =
      ![b i, b j, b k, b l] := by
    funext r; fin_cases r <;> rfl
  change component0S (I := I) b (metricRm04 (I := I) g x) _ *
      component0S (I := I) b ((Tensor0SSpace.product H H).domDomCongr σ) _ = _
  rw [component0S_apply, component0S_apply, hvec,
    Tensor0SSpace.domDomCongr_apply, Tensor0SSpace.product_apply]
  have h1 : (fun i_1 : Fin 4 => ![b i, b j, b k, b l] (σ i_1)) ∘ Fin.castAdd 2 = ![b i, b l] := by
    funext r; fin_cases r <;> rfl
  have h2 : (fun i_1 : Fin 4 => ![b i, b j, b k, b l] (σ i_1)) ∘ Fin.natAdd 2 = ![b j, b k] := by
    funext r; fin_cases r <;> rfl
  rw [h1, h2, bilinToTensor02_apply, bilinToTensor02_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma sym02TensorNormSq_eq_sum_orthonormal {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis Idx ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    sym02TensorNormSq (I := I) g x h = ∑ i : Idx, ∑ j : Idx, (h (b i) (b j)) ^ 2 := by
  have hinv := metricInverseInBasis_identity_of_orthonormal (I := I) g b hb
  unfold sym02TensorNormSq
  rw [normSq0S_identity_eq_sum_sq (I := I) g x 2 b hinv, sum_fin_two_fun]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [component0S_apply]
  have hvec : (fun a : Fin 2 => b (if a = 0 then i else j)) = ![b i, b j] := by
    funext a; fin_cases a <;> rfl
  rw [hvec, bilinToTensor02_apply]
  simp

lemma slowKS_nonneg {a lam : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) (x : ℝ) : 0 ≤ slowKS a lam x := by
  have hUpos : 0 < slowReferenceU a lam x := slowReferenceU_pos ha ha' hlam
  have hV1 : 1 ≤ slowReferenceV a lam x := one_le_slowReferenceV ha ha' hlam hlam1
  have hax : (a * x) ^ 2 ≤ (1 / 10 : ℝ) * slowReferenceU a lam x := by
    have h1 := slowReferenceU_ge_a_sq ha ha' hlam.le x
    nlinarith
  have hdiv : (a * x) ^ 2 / ((slowReferenceU a lam x) ^ 2 * slowReferenceV a lam x) ≤
      ((1 / 10 : ℝ) * slowReferenceU a lam x) / ((slowReferenceU a lam x) ^ 2 * 1) := by
    apply div_le_div₀ (by positivity) hax (by positivity)
    exact mul_le_mul_of_nonneg_left hV1 (sq_nonneg _)
  have h2 : ((1 / 10 : ℝ) * slowReferenceU a lam x) / ((slowReferenceU a lam x) ^ 2 * 1) ≤
      1 / (2 * slowReferenceU a lam x) := by
    field_simp [hUpos.ne']
    norm_num
  unfold slowKS
  linarith

/-- Exact formula for the Lichnerowicz curvature pairing `⟨Rm_*(h), h⟩` in the warped
orthonormal frame `slowCylFrame` (`paper/generic-type-i.tex`, lines 5238--5244). -/
lemma curvatureOperatorPairingInv_slowReference_eq (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (p : Cyl) (h : TangentSpace CylModel p →L[ℝ] TangentSpace CylModel p →L[ℝ] ℝ)
    (hsymm : ∀ v w, h v w = h w v) :
    let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
    let B := slowCylFrame a lam ha ha' hlam hlam1 p
    curvatureOperatorPairingInv (I := CylModel) G p h =
      slowKS a lam p.2 * (2 * h (B 1) (B 1) * h (B 2) (B 2) - 2 * h (B 1) (B 2) ^ 2) +
        slowKr a lam p.2 *
          (2 * h (B 0) (B 0) * (h (B 1) (B 1) + h (B 2) (B 2)) -
            2 * h (B 0) (B 1) ^ 2 - 2 * h (B 0) (B 2) ^ 2) := by
  dsimp only
  let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
  let B := slowCylFrame a lam ha ha' hlam hlam1 p
  have hON := slowCylFrame_orthonormal a lam ha ha' hlam hlam1 p
  rw [curvatureOperatorPairingInv_eq_sum_orthonormal (I := CylModel) G p B hON h]
  have hRm := metricRm04_slowReference_eq a lam ha ha' hlam hlam1
  have hθ0 : slowRadForm a lam ha ha' hlam hlam1 p ![B 0] = 1 := by
    rw [slowRadForm_apply, slowCylFrame_zero]
    have hVpos : 0 < slowReferenceV a lam p.2 :=
      lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr hVpos).ne'
  have hθ1 : slowRadForm a lam ha ha' hlam hlam1 p ![B 1] = 0 := by
    rw [slowRadForm_apply, show B 1 = ((Real.sqrt (slowReferenceU a lam p.2))⁻¹ •
      slowSphereFrame p.1 0, (0 : ℝ)) from slowCylFrame_succ a lam ha ha' hlam hlam1 p 0]
    simp
  have hθ2 : slowRadForm a lam ha ha' hlam hlam1 p ![B 2] = 0 := by
    rw [slowRadForm_apply, show B 2 = ((Real.sqrt (slowReferenceU a lam p.2))⁻¹ •
      slowSphereFrame p.1 1, (0 : ℝ)) from slowCylFrame_succ a lam ha ha' hlam hlam1 p 1]
    simp
  have hη : ∀ i j : Fin 3,
      slowSphTensor a lam ha ha' hlam hlam1 p ![B i, B j] =
        if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0 := fun i j =>
    slowSphTensor_slowCylFrame a lam ha ha' hlam hlam1 p i j
  have hRm_eval : ∀ i j k l : Fin 3,
      metricRm04 (I := CylModel) G p ![B i, B j, B k, B l] =
        slowKS a lam p.2 *
          (slowSphTensor a lam ha ha' hlam hlam1 p ![B j, B k] *
              slowSphTensor a lam ha ha' hlam hlam1 p ![B i, B l] -
            slowSphTensor a lam ha ha' hlam hlam1 p ![B i, B k] *
              slowSphTensor a lam ha ha' hlam hlam1 p ![B j, B l]) +
          slowKr a lam p.2 *
            (slowRadForm a lam ha ha' hlam hlam1 p ![B i] *
                slowRadForm a lam ha ha' hlam hlam1 p ![B l] *
                slowSphTensor a lam ha ha' hlam hlam1 p ![B j, B k] -
              slowRadForm a lam ha ha' hlam hlam1 p ![B j] *
                slowRadForm a lam ha ha' hlam hlam1 p ![B l] *
                slowSphTensor a lam ha ha' hlam hlam1 p ![B i, B k] -
              slowRadForm a lam ha ha' hlam hlam1 p ![B i] *
                slowRadForm a lam ha ha' hlam hlam1 p ![B k] *
                slowSphTensor a lam ha ha' hlam hlam1 p ![B j, B l] +
              slowRadForm a lam ha ha' hlam hlam1 p ![B j] *
                slowRadForm a lam ha ha' hlam hlam1 p ![B k] *
                slowSphTensor a lam ha ha' hlam hlam1 p ![B i, B l]) := by
    intro i j k l
    have h2 := DFunLike.congr_fun (DFunLike.congr_fun hRm p) ![B i, B j, B k, B l]
    dsimp only [ContMDiffSection.coe_add, Pi.add_apply] at h2
    erw [h2, add_apply, tensor0SField_smulByFun_apply, tensor0SField_smulByFun_apply,
      Tensor0SSpace.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul, smul_eq_mul,
      slowCurvSphForm_apply, slowCurvRadForm_apply]
    rfl
  let h00 := h (B 0) (B 0)
  let h11 := h (B 1) (B 1)
  let h22 := h (B 2) (B 2)
  let h01 := h (B 0) (B 1)
  let h02 := h (B 0) (B 2)
  let h12 := h (B 1) (B 2)
  have hs10 : h (B 1) (B 0) = h01 := hsymm (B 1) (B 0)
  have hs20 : h (B 2) (B 0) = h02 := hsymm (B 2) (B 0)
  have hs21 : h (B 2) (B 1) = h12 := hsymm (B 2) (B 1)
  let t (i j : Fin 3) : ℝ := ∑ k : Fin 3, ∑ l : Fin 3,
    metricRm04 (I := CylModel) G p ![B i, B j, B k, B l] * h (B i) (B l) * h (B j) (B k)
  have ht00 : t 0 0 = 0 := by
    dsimp only [t]
    simp_rw [hRm_eval, hη]
    simp only [Fin.sum_univ_three, hθ0, hθ1, hθ2, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      false_and, or_self]
    ring
  have ht11 : t 1 1 = 0 := by
    dsimp only [t]
    simp_rw [hRm_eval, hη]
    simp only [Fin.sum_univ_three, hθ0, hθ1, hθ2, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      true_and, false_and, true_or, false_or]
    ring
  have ht22 : t 2 2 = 0 := by
    dsimp only [t]
    simp_rw [hRm_eval, hη]
    simp only [Fin.sum_univ_three, hθ0, hθ1, hθ2, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      true_and, false_and, false_or]
    ring
  have ht01 : t 0 1 = slowKr a lam p.2 * (h00 * h11 - h01 ^ 2) := by
    dsimp only [t]
    simp_rw [hRm_eval, hη]
    simp only [Fin.sum_univ_three, hθ0, hθ1, hθ2, hs10, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      true_and, false_and, true_or, false_or]
    ring
  have ht10 : t 1 0 = slowKr a lam p.2 * (h00 * h11 - h01 ^ 2) := by
    dsimp only [t]
    simp_rw [hRm_eval, hη]
    simp only [Fin.sum_univ_three, hθ0, hθ1, hθ2, hs10, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      true_and, false_and, true_or, false_or]
    ring
  have ht02 : t 0 2 = slowKr a lam p.2 * (h00 * h22 - h02 ^ 2) := by
    dsimp only [t]
    simp_rw [hRm_eval, hη]
    simp only [Fin.sum_univ_three, hθ0, hθ1, hθ2, hs20, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      true_and, false_and, false_or]
    ring
  have ht20 : t 2 0 = slowKr a lam p.2 * (h00 * h22 - h02 ^ 2) := by
    dsimp only [t]
    simp_rw [hRm_eval, hη]
    simp only [Fin.sum_univ_three, hθ0, hθ1, hθ2, hs20, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      true_and, false_and, false_or]
    ring
  have ht12 : t 1 2 = slowKS a lam p.2 * (h11 * h22 - h12 ^ 2) := by
    dsimp only [t]
    simp_rw [hRm_eval, hη]
    simp only [Fin.sum_univ_three, hθ0, hθ1, hθ2, hs21, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      true_and, false_and, true_or, false_or]
    ring
  have ht21 : t 2 1 = slowKS a lam p.2 * (h11 * h22 - h12 ^ 2) := by
    dsimp only [t]
    simp_rw [hRm_eval, hη]
    simp only [Fin.sum_univ_three, hθ0, hθ1, hθ2, hs21, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      true_and, false_and, true_or, false_or]
    ring
  change ∑ i : Fin 3, ∑ j : Fin 3, t i j = _
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, ht00, ht11, ht22, ht01, ht10, ht02, ht20, ht12, ht21]
  ring

/-- Regression check (`paper/generic-type-i.tex`, line 5238): on the spherical trace tensor
`h = diag(0, 1, 1)` in the orthonormal frame (realized intrinsically by `U · g_S`), the
curvature pairing equals `+2 K_S` (not `-2 K_S`), its squared norm is `2`, and its Rayleigh
quotient equals `+K_S`. -/
theorem curvatureOperatorPairingInv_slowReference_sphericalTrace (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (p : Cyl) :
    let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
    let B := slowCylFrame a lam ha ha' hlam hlam1 p
    let h_sph : TangentSpace CylModel p →L[ℝ] TangentSpace CylModel p →L[ℝ] ℝ :=
      (slowReferenceU a lam p.2) •
        ((sphereGS p.1).bilinearComp
          (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) p.1) ℝ)
          (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) p.1) ℝ))
    (∀ v w, h_sph v w = h_sph w v) ∧
    h_sph (B 0) (B 0) = 0 ∧ h_sph (B 1) (B 1) = 1 ∧ h_sph (B 2) (B 2) = 1 ∧
    h_sph (B 0) (B 1) = 0 ∧ h_sph (B 0) (B 2) = 0 ∧ h_sph (B 1) (B 2) = 0 ∧
    sym02TensorNormSq (I := CylModel) G p h_sph = 2 ∧
    curvatureOperatorPairingInv (I := CylModel) G p h_sph = 2 * slowKS a lam p.2 := by
  dsimp only
  let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
  let B := slowCylFrame a lam ha ha' hlam hlam1 p
  let h_sph : TangentSpace CylModel p →L[ℝ] TangentSpace CylModel p →L[ℝ] ℝ :=
    (slowReferenceU a lam p.2) •
      ((sphereGS p.1).bilinearComp
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) p.1) ℝ)
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) p.1) ℝ))
  have hsymm : ∀ v w, h_sph v w = h_sph w v := fun v w => by
    have h1 : h_sph v w = slowReferenceU a lam p.2 * sphereGS p.1
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) p.1) ℝ v)
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) p.1) ℝ w) := rfl
    have h2 : h_sph w v = slowReferenceU a lam p.2 * sphereGS p.1
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) p.1) ℝ w)
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) p.1) ℝ v) := rfl
    rw [h1, h2, sphereGS_apply, sphereGS_apply,
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).symm]
  have heval : ∀ i j : Fin 3,
      h_sph (B i) (B j) = if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0 := by
    intro i j
    have h1 := slowSphTensor_slowCylFrame a lam ha ha' hlam hlam1 p i j
    rw [slowSphTensor_apply] at h1
    exact h1
  have h00 : h_sph (B 0) (B 0) = 0 := by simpa using heval 0 0
  have h11 : h_sph (B 1) (B 1) = 1 := by simpa using heval 1 1
  have h22 : h_sph (B 2) (B 2) = 1 := by simpa using heval 2 2
  have h01 : h_sph (B 0) (B 1) = 0 := by simpa using heval 0 1
  have h02 : h_sph (B 0) (B 2) = 0 := by simpa using heval 0 2
  have h12 : h_sph (B 1) (B 2) = 0 := by simpa using heval 1 2
  have hnorm : sym02TensorNormSq (I := CylModel) G p h_sph = 2 := by
    rw [sym02TensorNormSq_eq_sum_orthonormal (I := CylModel) G p B
      (slowCylFrame_orthonormal a lam ha ha' hlam hlam1 p) h_sph]
    simp only [Fin.sum_univ_three, heval, Fin.isValue, Fin.reduceEq, true_and, false_and,
      true_or, false_or, or_self, ↓reduceIte]
    norm_num
  have hpair : curvatureOperatorPairingInv (I := CylModel) G p h_sph = 2 * slowKS a lam p.2 := by
    rw [curvatureOperatorPairingInv_slowReference_eq a lam ha ha' hlam hlam1 p h_sph hsymm]
    rw [h00, h11, h22, h01, h02, h12]
    ring
  exact ⟨hsymm, h00, h11, h22, h01, h02, h12, hnorm, hpair⟩

lemma curvatureOperatorPairingInv_slowReference_le (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (p : Cyl) (h : TangentSpace CylModel p →L[ℝ] TangentSpace CylModel p →L[ℝ] ℝ)
    (hsymm : ∀ v w, h v w = h w v) :
    2 * curvatureOperatorPairingInv (I := CylModel)
        (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) p h ≤
      (2 * slowKS a lam p.2 + 4 * |slowKr a lam p.2|) *
        sym02TensorNormSq (I := CylModel)
          (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) p h := by
  let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
  let B := slowCylFrame a lam ha ha' hlam hlam1 p
  have hON := slowCylFrame_orthonormal a lam ha ha' hlam hlam1 p
  rw [curvatureOperatorPairingInv_slowReference_eq a lam ha ha' hlam hlam1 p h hsymm,
    sym02TensorNormSq_eq_sum_orthonormal (I := CylModel) G p B hON h]
  let h00 := h (B 0) (B 0)
  let h11 := h (B 1) (B 1)
  let h22 := h (B 2) (B 2)
  let h01 := h (B 0) (B 1)
  let h02 := h (B 0) (B 2)
  let h12 := h (B 1) (B 2)
  have hs10 : h (B 1) (B 0) = h01 := hsymm (B 1) (B 0)
  have hs20 : h (B 2) (B 0) = h02 := hsymm (B 2) (B 0)
  have hs21 : h (B 2) (B 1) = h12 := hsymm (B 2) (B 1)
  have hnorm_eq :
      (∑ i : Fin 3, ∑ j : Fin 3, (h (B i) (B j)) ^ 2) =
        h00 ^ 2 + h11 ^ 2 + h22 ^ 2 + 2 * h01 ^ 2 + 2 * h02 ^ 2 + 2 * h12 ^ 2 := by
    simp only [Fin.sum_univ_three, hs10, hs20, hs21]
    ring
  rw [hnorm_eq]
  have hKS0 : 0 ≤ slowKS a lam p.2 := slowKS_nonneg ha ha' hlam hlam1 p.2
  have hcross : 0 ≤ 2 * |slowKr a lam p.2| * (h00 ^ 2 + (h11 + h22) ^ 2) -
      4 * slowKr a lam p.2 * h00 * (h11 + h22) := by
    have habs : 4 * slowKr a lam p.2 * h00 * (h11 + h22) ≤
        4 * |slowKr a lam p.2| * |h00| * |h11 + h22| := by
      calc 4 * slowKr a lam p.2 * h00 * (h11 + h22)
          ≤ |4 * slowKr a lam p.2 * h00 * (h11 + h22)| := le_abs_self _
        _ = 4 * |slowKr a lam p.2| * |h00| * |h11 + h22| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hsq : 0 ≤ 2 * |slowKr a lam p.2| * (|h00| - |h11 + h22|) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hexp : 2 * |slowKr a lam p.2| * (|h00| - |h11 + h22|) ^ 2 =
        2 * |slowKr a lam p.2| * (h00 ^ 2 + (h11 + h22) ^ 2) -
          4 * |slowKr a lam p.2| * |h00| * |h11 + h22| := by
      rw [← sq_abs h00, ← sq_abs (h11 + h22)]; ring
    linarith [habs, hsq, hexp]
  have hdiff :
      (2 * slowKS a lam p.2 + 4 * |slowKr a lam p.2|) *
          (h00 ^ 2 + h11 ^ 2 + h22 ^ 2 + 2 * h01 ^ 2 + 2 * h02 ^ 2 + 2 * h12 ^ 2) -
        2 * (slowKS a lam p.2 * (2 * h11 * h22 - 2 * h12 ^ 2) +
          slowKr a lam p.2 * (2 * h00 * (h11 + h22) - 2 * h01 ^ 2 - 2 * h02 ^ 2)) =
      2 * slowKS a lam p.2 *
          (h00 ^ 2 + (h11 - h22) ^ 2 + 2 * h01 ^ 2 + 2 * h02 ^ 2 + 4 * h12 ^ 2) +
        (2 * |slowKr a lam p.2| * h00 ^ 2 + 2 * |slowKr a lam p.2| * (h11 - h22) ^ 2 +
          (2 * |slowKr a lam p.2| * (h00 ^ 2 + (h11 + h22) ^ 2) -
            4 * slowKr a lam p.2 * h00 * (h11 + h22))) +
        8 * |slowKr a lam p.2| * h12 ^ 2 +
        4 * (2 * |slowKr a lam p.2| + slowKr a lam p.2) * (h01 ^ 2 + h02 ^ 2) := by
    ring
  have hKr_term : 0 ≤ 2 * |slowKr a lam p.2| + slowKr a lam p.2 := by
    linarith [neg_abs_le (slowKr a lam p.2), abs_nonneg (slowKr a lam p.2)]
  have hnn : 0 ≤
      (2 * slowKS a lam p.2 + 4 * |slowKr a lam p.2|) *
          (h00 ^ 2 + h11 ^ 2 + h22 ^ 2 + 2 * h01 ^ 2 + 2 * h02 ^ 2 + 2 * h12 ^ 2) -
        2 * (slowKS a lam p.2 * (2 * h11 * h22 - 2 * h12 ^ 2) +
          slowKr a lam p.2 * (2 * h00 * (h11 + h22) - 2 * h01 ^ 2 - 2 * h02 ^ 2)) := by
    rw [hdiff]
    have t1 : 0 ≤ 2 * slowKS a lam p.2 *
        (h00 ^ 2 + (h11 - h22) ^ 2 + 2 * h01 ^ 2 + 2 * h02 ^ 2 + 4 * h12 ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) hKS0) (by positivity)
    have t2 : 0 ≤ 2 * |slowKr a lam p.2| * h00 ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have t3 : 0 ≤ 2 * |slowKr a lam p.2| * (h11 - h22) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have t4 : 0 ≤ 8 * |slowKr a lam p.2| * h12 ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have t5 : 0 ≤ 4 * (2 * |slowKr a lam p.2| + slowKr a lam p.2) * (h01 ^ 2 + h02 ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) hKr_term) (by positivity)
    linarith
  linarith

/-- Manuscript curvature eigenvalue bound `2 λ_max(Rm_*) ≤ (1 + C a) / (1 - t)`. -/
theorem two_mul_lambdaMaxRmInv_slowReference_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a lam : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
        (p : Cyl),
        2 * lambdaMaxRmInv (I := CylModel)
            (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) p ≤
          (1 + C * a) / lam := by
  obtain ⟨CKr, hCKr, hKr_bd⟩ := slowWeightFam_Kr.2 0
  refine ⟨3 + 5 * CKr, by positivity, fun a lam ha ha' hlam hlam1 p => ?_⟩
  let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
  let B : ℝ := 2 * slowKS a lam p.2 + 4 * |slowKr a lam p.2|
  have hB_le : B ≤ (1 + (3 + 5 * CKr) * a) / lam := by
    have hUpos : 0 < slowReferenceU a lam p.2 := slowReferenceU_pos ha ha' hlam
    have hUge : (1 - 2 * a) * lam ≤ slowReferenceU a lam p.2 := slowReferenceU_ge ha ha' p.2
    have hUge0 : 0 < (1 - 2 * a) * lam := by nlinarith
    have h12a : (4 / 5 : ℝ) ≤ 1 - 2 * a := by linarith
    have hKS_le : 2 * slowKS a lam p.2 ≤ 1 / slowReferenceU a lam p.2 := by
      unfold slowKS
      have hV1 : 1 ≤ slowReferenceV a lam p.2 := one_le_slowReferenceV ha ha' hlam hlam1
      have hsq : 0 ≤ (a * p.2) ^ 2 / ((slowReferenceU a lam p.2) ^ 2 * slowReferenceV a lam p.2) :=
        by positivity
      calc 2 * (1 / (2 * slowReferenceU a lam p.2) -
            (a * p.2) ^ 2 / ((slowReferenceU a lam p.2) ^ 2 * slowReferenceV a lam p.2))
          ≤ 2 * (1 / (2 * slowReferenceU a lam p.2)) := by linarith
        _ = 1 / slowReferenceU a lam p.2 := by field_simp [hUpos.ne']
    have hinvU : 1 / slowReferenceU a lam p.2 ≤ 1 / ((1 - 2 * a) * lam) :=
      div_le_div_of_nonneg_left zero_le_one hUge0 hUge
    have h12a_inv : 1 / ((1 - 2 * a) * lam) ≤ (1 + 3 * a) / lam := by
      rw [div_le_div_iff₀ hUge0 hlam]
      have hquad : 1 - 2 * a + a * (1 - 6 * a) ≤ (1 - 2 * a) * (1 + 3 * a) := by
        nlinarith
      nlinarith [mul_nonneg ha.le (show 0 ≤ 1 - 6 * a by linarith)]
    have hKr0 := hKr_bd a lam p.2 ha ha' hlam hlam1
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one] at hKr0
    have hU_rpow : (slowReferenceU a lam p.2) ^ (-(2 : ℝ) / 2) = (slowReferenceU a lam p.2)⁻¹ := by
      rw [show (-(2 : ℝ) / 2) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    rw [hU_rpow] at hKr0
    have hKr_lam : 4 * |slowKr a lam p.2| ≤ 5 * CKr * a / lam := by
      have hUinv : (slowReferenceU a lam p.2)⁻¹ ≤ ((4 / 5 : ℝ) * lam)⁻¹ := by
        rw [inv_le_inv₀ hUpos (by positivity)]
        exact le_trans (mul_le_mul_of_nonneg_right h12a hlam.le) hUge
      calc 4 * |slowKr a lam p.2|
          ≤ 4 * (CKr * a * (slowReferenceU a lam p.2)⁻¹) :=
            mul_le_mul_of_nonneg_left hKr0 (by norm_num)
        _ ≤ 4 * (CKr * a * ((4 / 5 : ℝ) * lam)⁻¹) := by
            gcongr
        _ = 5 * CKr * a / lam := by field_simp [hlam.ne']
    calc B = 2 * slowKS a lam p.2 + 4 * |slowKr a lam p.2| := rfl
      _ ≤ (1 + 3 * a) / lam + 5 * CKr * a / lam :=
          add_le_add (le_trans hKS_le (le_trans hinvU h12a_inv)) hKr_lam
      _ = (1 + (3 + 5 * CKr) * a) / lam := by ring
  let S : Set ℝ := {q : ℝ | ∃ h : TangentSpace CylModel p →L[ℝ] TangentSpace CylModel p →L[ℝ] ℝ,
    (∀ v w, h v w = h w v) ∧ 0 < sym02TensorNormSq G p h ∧
      q = curvatureOperatorPairingInv G p h / sym02TensorNormSq G p h}
  have hS_ne : S.Nonempty := by
    let h0 : TangentSpace CylModel p →L[ℝ] TangentSpace CylModel p →L[ℝ] ℝ := G.inner p
    have hsymm0 : ∀ v w, h0 v w = h0 w v := G.symm p
    have hpos0 : 0 < sym02TensorNormSq G p h0 := by
      let B := slowCylFrame a lam ha ha' hlam hlam1 p
      rw [sym02TensorNormSq_eq_sum_orthonormal (I := CylModel) G p B
        (slowCylFrame_orthonormal a lam ha ha' hlam hlam1 p) h0]
      have h00 : h0 (B 0) (B 0) = 1 :=
        slowCylFrame_orthonormal a lam ha ha' hlam hlam1 p 0 0
      have h1 : (1 : ℝ) ≤ ∑ j : Fin 3, (h0 (B 0) (B j)) ^ 2 := by
        rw [← one_pow 2, ← h00]
        exact Finset.single_le_sum (f := fun j : Fin 3 => (h0 (B 0) (B j)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 3))
      have h2 : ∑ j : Fin 3, (h0 (B 0) (B j)) ^ 2 ≤
          ∑ i : Fin 3, ∑ j : Fin 3, (h0 (B i) (B j)) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin 3 => ∑ j : Fin 3, (h0 (B i) (B j)) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 3))
      exact lt_of_lt_of_le zero_lt_one (le_trans h1 h2)
    exact ⟨curvatureOperatorPairingInv G p h0 / sym02TensorNormSq G p h0, h0, hsymm0, hpos0, rfl⟩
  have hS_ub : ∀ q ∈ S, 2 * q ≤ B := by
    rintro q ⟨h, hsymm, hpos, rfl⟩
    have hle := curvatureOperatorPairingInv_slowReference_le a lam ha ha' hlam hlam1 p h hsymm
    rw [mul_div_assoc', div_le_iff₀ hpos]
    exact hle
  have hsSup : lambdaMaxRmInv (I := CylModel) G p ≤ B / 2 := by
    apply csSup_le hS_ne
    intro q hq
    linarith [hS_ub q hq]
  linarith

/-- Lower-bound regression (`paper/generic-type-i.tex`, line 5252): the spherical trace tensor
`h = diag(0, 1, 1)` witnesses `slowKS a lam p.2 ≤ lambdaMaxRmInv G p` (hence
`2 * slowKS ≤ 2 * lambdaMaxRmInv`, giving `1 / ((1 - 2a) λ)` at `x = 0`). -/
theorem slowKS_le_lambdaMaxRmInv_slowReference (a lam : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 10) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (p : Cyl) :
    slowKS a lam p.2 ≤
      lambdaMaxRmInv (I := CylModel)
        (slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1) p := by
  let G := slowReferenceDoublyWarpedMetric a lam ha ha' hlam hlam1
  let B := 2 * slowKS a lam p.2 + 4 * |slowKr a lam p.2|
  let S : Set ℝ := {q : ℝ | ∃ h : TangentSpace CylModel p →L[ℝ] TangentSpace CylModel p →L[ℝ] ℝ,
    (∀ v w, h v w = h w v) ∧ 0 < sym02TensorNormSq G p h ∧
      q = curvatureOperatorPairingInv G p h / sym02TensorNormSq G p h}
  have hS_bdd : BddAbove S := by
    refine ⟨B / 2, ?_⟩
    rintro q ⟨h, hsymm, hpos, rfl⟩
    have hle := curvatureOperatorPairingInv_slowReference_le a lam ha ha' hlam hlam1 p h hsymm
    rw [div_le_iff₀ hpos]
    linarith
  obtain ⟨hsymm, _, _, _, _, _, _, hnorm, hpair⟩ :=
    curvatureOperatorPairingInv_slowReference_sphericalTrace a lam ha ha' hlam hlam1 p
  have hmem : slowKS a lam p.2 ∈ S := by
    refine ⟨_, hsymm, by rw [hnorm]; norm_num, ?_⟩
    rw [hpair, hnorm]
    ring
  exact le_csSup hS_bdd hmem

/-! ### Encoding defects of `Defs/SlowBranch.lean` and `SlowReference.lean` -/

lemma slowCyl_chartModelBasis_sphere_pair :
    ∃ i₀ j₀ : Fin 3,
      let hdim : Module.finrank ℝ CylinderModelSpace = 3 := by
        rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
      let b : Fin 3 → CylinderModelSpace := fun i =>
        DifferentialGeometry.Tensor.Coordinates.chartModelBasis CylinderModelSpace
          (finCongr hdim.symm i)
      0 < sphereGS sphereBase (b i₀).1 (b i₀).1 * sphereGS sphereBase (b j₀).1 (b j₀).1 -
        (sphereGS sphereBase (b i₀).1 (b j₀).1) ^ 2 := by
  have hdim : Module.finrank ℝ CylinderModelSpace = 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  let b : Fin 3 → CylinderModelSpace := fun i =>
    DifferentialGeometry.Tensor.Coordinates.chartModelBasis CylinderModelSpace
      (finCongr hdim.symm i)
  have hspan_all : Submodule.span ℝ (Set.range fun i : Fin 3 => (b i).1) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    let B0 := DifferentialGeometry.Tensor.Coordinates.chartModelBasis CylinderModelSpace
    have hsum0 := B0.sum_repr ((u, (0 : ℝ)) : CylinderModelSpace)
    have hfst : ∑ i : Fin 3, (B0.repr (u, (0 : ℝ)) (finCongr hdim.symm i)) • (b i).1 = u := by
      have hfst0 := congrArg Prod.fst hsum0
      have hsum_eq :
          (∑ k : Fin (Module.finrank ℝ CylinderModelSpace),
            (B0.repr (u, (0 : ℝ)) k • B0 k).1) =
            ∑ i : Fin 3, (B0.repr (u, (0 : ℝ)) (finCongr hdim.symm i)) • (b i).1 := by
        refine Fintype.sum_equiv (finCongr hdim) _ _ fun k => ?_
        have hk : finCongr hdim.symm (finCongr hdim k) = k := by simp
        dsimp only [b]
        rw [hk, Prod.smul_fst]
      have hp : (∑ k, B0.repr (u, (0 : ℝ)) k • B0 k).1 =
          ∑ k, (B0.repr (u, (0 : ℝ)) k • B0 k).1 := Prod.fst_sum
      rw [← hsum_eq, ← hp, hfst0]
    rw [← hfst]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hne0 : ∃ i₀ : Fin 3, (b i₀).1 ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h0 : Submodule.span ℝ (Set.range fun i : Fin 3 => (b i).1) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      exact hnone i
    rw [h0] at hspan_all
    have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    have hbot : Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) =
        Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
      congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) => Module.finrank ℝ S) hspan_all
    rw [finrank_bot, finrank_top, h2] at hbot
    omega
  obtain ⟨i₀, hi₀⟩ := hne0
  have hnot_col : ∃ j₀ : Fin 3, (b j₀).1 ∉ ℝ ∙ (b i₀).1 := by
    by_contra hcol
    push Not at hcol
    have hle : Submodule.span ℝ (Set.range fun i : Fin 3 => (b i).1) ≤ ℝ ∙ (b i₀).1 := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hcol j
    rw [hspan_all, top_le_iff] at hle
    have hfr := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) => Module.finrank ℝ S) hle
    rw [finrank_top, finrank_euclideanSpace_fin] at hfr
    have h1 : Module.finrank ℝ (ℝ ∙ (b i₀).1) = 1 := finrank_span_singleton hi₀
    have hcontra : (2 : ℕ) = 1 := hfr.symm.trans h1
    omega
  obtain ⟨j₀, hj₀⟩ := hnot_col
  refine ⟨i₀, j₀, ?_⟩
  let u0 : TangentSpace (𝓡 2) sphereBase := (b i₀).1
  let u1 : TangentSpace (𝓡 2) sphereBase := (b j₀).1
  let s00 := sphereGS sphereBase u0 u0
  let s01 := sphereGS sphereBase u0 u1
  let s11 := sphereGS sphereBase u1 u1
  have hs00 : 0 < s00 := sphereGS_pos sphereBase u0 hi₀
  let w : TangentSpace (𝓡 2) sphereBase := u1 - (s01 / s00) • u0
  have hw0 : w ≠ 0 := by
    intro hw
    have hu : (b j₀).1 = (s01 / s00) • (b i₀).1 := sub_eq_zero.mp hw
    exact hj₀ (hu ▸ Submodule.smul_mem (ℝ ∙ (b i₀).1) (s01 / s00)
      (Submodule.mem_span_singleton_self (b i₀).1))
  have hpos := sphereGS_pos sphereBase w hw0
  have hexp : sphereGS sphereBase w w =
      s11 - 2 * (s01 / s00) * s01 + (s01 / s00) ^ 2 * s00 := by
    have hsymm := sphereGS_symm sphereBase u1 u0
    dsimp only [w, s00, s01, s11]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hsymm]
    ring
  rw [hexp] at hpos
  have hmul := mul_pos hs00 hpos
  have hid : s00 * (s11 - 2 * (s01 / s00) * s01 + (s01 / s00) ^ 2 * s00) = s00 * s11 - s01 ^ 2 := by
    field_simp [hs00.ne']
    ring
  linarith [hmul, hid]

private lemma slowReference_chart_pairing_blowup (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 10) :
    ∃ i₀ j₀ : Fin (Module.finrank ℝ CylinderModelSpace),
      ∃ c₀ > 0, ∃ C₁ : ℝ, ∀ x : ℝ, 1 ≤ x ^ 2 →
        metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) (sphereBase, x)
          ![DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel)
              (sphereBase, x) i₀,
            DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel)
              (sphereBase, x) j₀,
            DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel)
              (sphereBase, x) j₀,
            DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel)
              (sphereBase, x) i₀] ≥
          c₀ * (slowReferenceU a 1 x) - C₁ := by
  have hdim : Module.finrank ℝ CylinderModelSpace = 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  obtain ⟨i₀', j₀', hdet_pos⟩ := slowCyl_chartModelBasis_sphere_pair
  let i₀ := finCongr hdim.symm i₀'
  let j₀ := finCongr hdim.symm j₀'
  let cb0 := DifferentialGeometry.Tensor.Coordinates.chartModelBasis CylinderModelSpace i₀
  let cb1 := DifferentialGeometry.Tensor.Coordinates.chartModelBasis CylinderModelSpace j₀
  let c₀ : ℝ := (1 / 4 : ℝ) *
    (sphereGS sphereBase cb0.1 cb0.1 * sphereGS sphereBase cb1.1 cb1.1 -
      (sphereGS sphereBase cb0.1 cb1.1) ^ 2)
  have hc₀ : 0 < c₀ := by
    simpa [c₀, cb0, cb1, i₀, j₀] using mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hdet_pos
  let Kr0_bnd : ℝ := 4 * a * (|cb0.2 * cb1.2| * (|sphereGS sphereBase cb0.1 cb1.1| +
      sphereGS sphereBase cb0.1 cb0.1 + sphereGS sphereBase cb1.1 cb1.1) +
    cb0.2 ^ 2 * sphereGS sphereBase cb1.1 cb1.1 + cb1.2 ^ 2 * sphereGS sphereBase cb0.1 cb0.1)
  refine ⟨i₀, j₀, c₀, hc₀, Kr0_bnd, fun x hx1 => ?_⟩
  have ht0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hG0 : slowReferenceMetric a ha ha' 0 =
      slowReferenceDoublyWarpedMetric a 1 ha ha' zero_lt_one le_rfl := by
    have h := slowReferenceDoublyWarpedMetric_eq_slowReferenceMetric ha ha' ht0
    simpa [sub_zero] using h.symm
  rw [hG0]
  have hcb : ∀ i : Fin (Module.finrank ℝ CylinderModelSpace),
      DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel)
          (sphereBase, x) i =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis CylinderModelSpace i :
          TangentSpace CylModel (sphereBase, x)) := fun i => by
    rw [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply,
      DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_symm_apply]
  change metricRm04 (I := CylModel)
      (slowReferenceDoublyWarpedMetric a 1 ha ha' zero_lt_one le_rfl) (sphereBase, x)
      ![DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel)
          (sphereBase, x) i₀,
        DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel)
          (sphereBase, x) j₀,
        DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel)
          (sphereBase, x) j₀,
        DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel)
          (sphereBase, x) i₀] ≥ _
  rw [hcb i₀, hcb j₀]
  let v0 : TangentSpace CylModel (sphereBase, x) := cb0
  let v1 : TangentSpace CylModel (sphereBase, x) := cb1
  have hRm := DFunLike.congr_fun
    (DFunLike.congr_fun (metricRm04_slowReference_eq a 1 ha ha' zero_lt_one le_rfl)
      (sphereBase, x))
    ![v0, v1, v1, v0]
  dsimp only [ContMDiffSection.coe_add, Pi.add_apply] at hRm
  change ((metricRm04 (I := CylModel)
      (slowReferenceDoublyWarpedMetric a 1 ha ha' zero_lt_one le_rfl) (sphereBase, x))
      ![v0, v1, v1, v0]) ≥ _
  erw [hRm, add_apply, tensor0SField_smulByFun_apply, tensor0SField_smulByFun_apply,
    Tensor0SSpace.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul, smul_eq_mul,
    slowCurvSphForm_apply, slowCurvRadForm_apply]
  simp only [slowSphTensor_apply, slowRadForm_apply, slowReferenceV_one, Real.sqrt_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp only [v0, v1]
  have hUpos : 0 < slowReferenceU a 1 x := slowReferenceU_pos ha ha' zero_lt_one
  have hU1 : 1 - 2 * a ≤ slowReferenceU a 1 x := by
    have := slowReferenceU_ge (lam := 1) ha ha' x; simpa using this
  have hKS_U2 : slowKS a 1 x * slowReferenceU a 1 x ^ 2 ≥ (1 / 4 : ℝ) * slowReferenceU a 1 x := by
    unfold slowKS
    rw [slowReferenceV_one, mul_one]
    have hax : (a * x) ^ 2 ≤ (1 / 10 : ℝ) * slowReferenceU a 1 x := by
      have := slowReferenceU_ge_a_sq ha ha' zero_le_one x
      nlinarith
    have hid : (1 / (2 * slowReferenceU a 1 x) - (a * x) ^ 2 / (slowReferenceU a 1 x) ^ 2) *
        slowReferenceU a 1 x ^ 2 =
        slowReferenceU a 1 x / 2 - (a * x) ^ 2 := by
      field_simp [hUpos.ne']
    rw [hid]
    linarith
  have hKr_U : |slowKr a 1 x * slowReferenceU a 1 x| ≤ a * (1 / (1 - 2 * a)) := by
    unfold slowKr
    have hdv : deriv (slowReferenceV a 1) x = 0 := by
      rw [show slowReferenceV a 1 = fun _ => (1 : ℝ) from funext (slowReferenceV_one a)]
      simp
    rw [hdv, slowReferenceV_one]
    simp only [mul_one, mul_zero, zero_div, add_zero, one_pow]
    have hid : -(a * (1 - 2 * a)) / slowReferenceU a 1 x ^ 2 * slowReferenceU a 1 x =
        -(a * (1 - 2 * a) / slowReferenceU a 1 x) := by
      field_simp [hUpos.ne']
    rw [hid, abs_neg, abs_div, abs_of_pos (by nlinarith : 0 < a * (1 - 2 * a)),
      abs_of_pos hUpos]
    have hnum : a * (1 - 2 * a) ≤ a := by nlinarith
    rw [← div_eq_mul_one_div]
    exact div_le_div₀ ha.le hnum (by linarith) hU1
  have hs01_sym : sphereGS sphereBase cb1.1 cb0.1 = sphereGS sphereBase cb0.1 cb1.1 :=
    sphereGS_symm sphereBase cb1.1 cb0.1
  have hsph_eq :
      slowKS a 1 x *
          (slowReferenceU a 1 x * sphereGS sphereBase cb1.1 cb1.1 *
              (slowReferenceU a 1 x * sphereGS sphereBase cb0.1 cb0.1) -
            slowReferenceU a 1 x * sphereGS sphereBase cb0.1 cb1.1 *
              (slowReferenceU a 1 x * sphereGS sphereBase cb1.1 cb0.1)) =
        (slowKS a 1 x * slowReferenceU a 1 x ^ 2) *
          (sphereGS sphereBase cb0.1 cb0.1 * sphereGS sphereBase cb1.1 cb1.1 -
            (sphereGS sphereBase cb0.1 cb1.1) ^ 2) := by
    rw [hs01_sym]; ring
  have hrad_eq :
      slowKr a 1 x *
          (cb0.2 * cb0.2 * (slowReferenceU a 1 x * sphereGS sphereBase cb1.1 cb1.1) -
            cb1.2 * cb0.2 * (slowReferenceU a 1 x * sphereGS sphereBase cb0.1 cb1.1) -
            cb0.2 * cb1.2 * (slowReferenceU a 1 x * sphereGS sphereBase cb1.1 cb0.1) +
            cb1.2 * cb1.2 * (slowReferenceU a 1 x * sphereGS sphereBase cb0.1 cb0.1)) =
        (slowKr a 1 x * slowReferenceU a 1 x) *
          (cb0.2 ^ 2 * sphereGS sphereBase cb1.1 cb1.1 +
            cb1.2 ^ 2 * sphereGS sphereBase cb0.1 cb0.1 -
            2 * cb0.2 * cb1.2 * sphereGS sphereBase cb0.1 cb1.1) := by
    rw [hs01_sym]; ring
  have hsph_lb :
      (slowKS a 1 x * slowReferenceU a 1 x ^ 2) *
          (sphereGS sphereBase cb0.1 cb0.1 * sphereGS sphereBase cb1.1 cb1.1 -
            (sphereGS sphereBase cb0.1 cb1.1) ^ 2) ≥
        c₀ * slowReferenceU a 1 x := by
    have h4 : (1 / 4 : ℝ) * slowReferenceU a 1 x *
        (sphereGS sphereBase cb0.1 cb0.1 * sphereGS sphereBase cb1.1 cb1.1 -
          (sphereGS sphereBase cb0.1 cb1.1) ^ 2) = c₀ * slowReferenceU a 1 x := by
      dsimp only [c₀]; ring
    rw [← h4]
    exact mul_le_mul_of_nonneg_right hKS_U2 (by nlinarith [hc₀])
  have hrad_bd :
      |(slowKr a 1 x * slowReferenceU a 1 x) *
          (cb0.2 ^ 2 * sphereGS sphereBase cb1.1 cb1.1 +
            cb1.2 ^ 2 * sphereGS sphereBase cb0.1 cb0.1 -
            2 * cb0.2 * cb1.2 * sphereGS sphereBase cb0.1 cb1.1)| ≤ Kr0_bnd := by
    have hK_le : |slowKr a 1 x * slowReferenceU a 1 x| ≤ 2 * a := by
      refine le_trans hKr_U ?_
      have h1 : 1 / (1 - 2 * a) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      nlinarith
    have hs_pos0 : 0 ≤ sphereGS sphereBase cb0.1 cb0.1 := sphereGS_nonneg _ _
    have hs_pos1 : 0 ≤ sphereGS sphereBase cb1.1 cb1.1 := sphereGS_nonneg _ _
    have hfac : |cb0.2 ^ 2 * sphereGS sphereBase cb1.1 cb1.1 +
        cb1.2 ^ 2 * sphereGS sphereBase cb0.1 cb0.1 -
        2 * cb0.2 * cb1.2 * sphereGS sphereBase cb0.1 cb1.1| ≤
        2 * (|cb0.2 * cb1.2| * (|sphereGS sphereBase cb0.1 cb1.1| +
            sphereGS sphereBase cb0.1 cb0.1 + sphereGS sphereBase cb1.1 cb1.1) +
          cb0.2 ^ 2 * sphereGS sphereBase cb1.1 cb1.1 +
          cb1.2 ^ 2 * sphereGS sphereBase cb0.1 cb0.1) := by
      have h1 : |2 * cb0.2 * cb1.2 * sphereGS sphereBase cb0.1 cb1.1| ≤
          2 * |cb0.2 * cb1.2| * (|sphereGS sphereBase cb0.1 cb1.1| +
            sphereGS sphereBase cb0.1 cb0.1 + sphereGS sphereBase cb1.1 cb1.1) := by
        rw [show 2 * cb0.2 * cb1.2 * sphereGS sphereBase cb0.1 cb1.1 =
            2 * (cb0.2 * cb1.2) * sphereGS sphereBase cb0.1 cb1.1 by ring,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left
          (by linarith [abs_nonneg (sphereGS sphereBase cb0.1 cb1.1), hs_pos0, hs_pos1])
          (by positivity)
      have h2 : |cb0.2 ^ 2 * sphereGS sphereBase cb1.1 cb1.1 +
          cb1.2 ^ 2 * sphereGS sphereBase cb0.1 cb0.1| =
          cb0.2 ^ 2 * sphereGS sphereBase cb1.1 cb1.1 +
            cb1.2 ^ 2 * sphereGS sphereBase cb0.1 cb0.1 :=
        abs_of_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hs_pos1)
          (mul_nonneg (sq_nonneg _) hs_pos0))
      calc |cb0.2 ^ 2 * sphereGS sphereBase cb1.1 cb1.1 +
            cb1.2 ^ 2 * sphereGS sphereBase cb0.1 cb0.1 -
            2 * cb0.2 * cb1.2 * sphereGS sphereBase cb0.1 cb1.1|
          ≤ |cb0.2 ^ 2 * sphereGS sphereBase cb1.1 cb1.1 +
              cb1.2 ^ 2 * sphereGS sphereBase cb0.1 cb0.1| +
            |2 * cb0.2 * cb1.2 * sphereGS sphereBase cb0.1 cb1.1| := abs_sub _ _
        _ ≤ _ := by
          rw [h2]
          linarith [mul_nonneg (sq_nonneg cb0.2) hs_pos1, mul_nonneg (sq_nonneg cb1.2) hs_pos0]
    rw [abs_mul]
    calc |slowKr a 1 x * slowReferenceU a 1 x| * _
        ≤ (2 * a) * (2 * (|cb0.2 * cb1.2| * (|sphereGS sphereBase cb0.1 cb1.1| +
            sphereGS sphereBase cb0.1 cb0.1 + sphereGS sphereBase cb1.1 cb1.1) +
          cb0.2 ^ 2 * sphereGS sphereBase cb1.1 cb1.1 +
          cb1.2 ^ 2 * sphereGS sphereBase cb0.1 cb0.1)) :=
          mul_le_mul hK_le hfac (abs_nonneg _) (by positivity)
      _ = Kr0_bnd := by dsimp only [Kr0_bnd]; ring
  erw [hsph_eq, hrad_eq]
  simpa [sub_eq_add_neg] using add_le_add hsph_lb (abs_le.mp hrad_bd).1

lemma chartBasisVecFiber_self_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (x : M) (i : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x =
      DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i := by
  have hx := _root_.FiberBundle.mem_baseSet_trivializationAt'
    (E := TangentSpace I) (F := E) x
  exact (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply (I := I) x hx i).symm

lemma sym02ChartNormSq_eq_sym02TensorNormSq {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    sym02ChartNormSq (I := I) g x h = sym02TensorNormSq (I := I) g x h := by
  let cb := DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x
  let gInv : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => DifferentialGeometry.Geometry.Operator.chartInvGramMatrix (I := I) g x x i j
  have hmem := _root_.FiberBundle.mem_baseSet_trivializationAt'
    (E := TangentSpace I) (F := E) x
  have hmul1 :=
    DifferentialGeometry.Geometry.Operator.chartInvGramMatrix_mul_chartGramMatrix
      (I := I) g x hmem
  have hmul2 :=
    DifferentialGeometry.Geometry.Operator.chartGramMatrix_mul_chartInvGramMatrix
      (I := I) g x hmem
  have hinv : MetricInverseInBasis (I := I) g x cb gInv := by
    intro i j
    constructor
    · have h0 := congrArg (fun M => M i j) hmul1
      simp only [Matrix.mul_apply, Matrix.one_apply,
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
        chartBasisVecFiber_self_eq] at h0
      exact h0
    · have h0 := congrArg (fun M => M i j) hmul2
      simp only [Matrix.mul_apply, Matrix.one_apply,
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
        chartBasisVecFiber_self_eq] at h0
      exact h0
  unfold sym02ChartNormSq sym02TensorNormSq
  rw [normSq0S_two_eq_coord (I := I) g x cb gInv hinv]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hij : (fun a : Fin 2 => if a = 0 then cb i else cb j) = ![cb i, cb j] := by
    funext a; fin_cases a <;> rfl
  have hkl : (fun a : Fin 2 => if a = 0 then cb k else cb l) = ![cb k, cb l] := by
    funext a; fin_cases a <;> rfl
  rw [hij, hkl, bilinToTensor02_apply, bilinToTensor02_apply]
  rfl

private lemma slowReference_lambdaMaxRm_bddAbove (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (x : ℝ) :
    BddAbove
      {q : ℝ | ∃ h : TangentSpace CylModel (sphereBase, x) →L[ℝ]
          TangentSpace CylModel (sphereBase, x) →L[ℝ] ℝ,
        (∀ v w, h v w = h w v) ∧
          0 < sym02ChartNormSq (slowReferenceMetric a ha ha' 0) (sphereBase, x) h ∧
          q = curvatureOperatorPairing (slowReferenceMetric a ha ha' 0) (sphereBase, x) h /
            sym02ChartNormSq (slowReferenceMetric a ha ha' 0) (sphereBase, x) h} := by
  let p : Cyl := (sphereBase, x)
  have ht0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hG0 : slowReferenceMetric a ha ha' 0 =
      slowReferenceDoublyWarpedMetric a 1 ha ha' zero_lt_one le_rfl := by
    have h := slowReferenceDoublyWarpedMetric_eq_slowReferenceMetric ha ha' ht0
    simpa [sub_zero] using h.symm
  let B := slowCylFrame a 1 ha ha' zero_lt_one le_rfl p
  let cb := DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel) p
  have hON := slowCylFrame_orthonormal a 1 ha ha' zero_lt_one le_rfl p
  let cf : Fin (Module.finrank ℝ CylinderModelSpace) → Fin 3 → ℝ :=
    fun i r => B.repr (cb i) r
  let M_bnd : ℝ :=
    ∑ i, ∑ j, ∑ k, ∑ l,
      |metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p
          ![cb i, cb j, cb k, cb l]| *
        ((∑ r, ∑ s, |cf i r * cf k s|) * (∑ t, ∑ u, |cf j t * cf l u|))
  refine ⟨M_bnd, ?_⟩
  rintro q ⟨h, _, hpos_h, rfl⟩
  rw [div_le_iff₀ hpos_h]
  have hns_eq : sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h =
      ∑ r : Fin 3, ∑ s : Fin 3, (h (B r) (B s)) ^ 2 := by
    rw [sym02ChartNormSq_eq_sym02TensorNormSq, hG0]
    exact sym02TensorNormSq_eq_sum_orthonormal (I := CylModel)
      (slowReferenceDoublyWarpedMetric a 1 ha ha' zero_lt_one le_rfl) p B hON h
  have h_entry : ∀ r s : Fin 3,
      |h (B r) (B s)| ≤ Real.sqrt (sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h) := by
    intro r s
    have hsq : (h (B r) (B s)) ^ 2 ≤ sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h := by
      rw [hns_eq]
      refine le_trans (Finset.single_le_sum (f := fun s : Fin 3 => (h (B r) (B s)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ s)) ?_
      exact Finset.single_le_sum (f := fun r : Fin 3 => ∑ s : Fin 3, (h (B r) (B s)) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ r)
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have h_cb_bd : ∀ i k,
      |h (cb i) (cb k)| ≤
        (∑ r, ∑ s, |cf i r * cf k s|) *
          Real.sqrt (sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h) := by
    intro i k
    have hbi : cb i = ∑ r : Fin 3, cf i r • B r := (B.sum_repr (cb i)).symm
    have hbk : cb k = ∑ s : Fin 3, cf k s • B s := (B.sum_repr (cb k)).symm
    have hexp : h (cb i) (cb k) =
        ∑ r : Fin 3, ∑ s : Fin 3, (cf i r * cf k s) * h (B r) (B s) := by
      conv_lhs => rw [hbi, hbk]; lhs; rw [map_sum]
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [hexp]
    calc |∑ r : Fin 3, ∑ s : Fin 3, (cf i r * cf k s) * h (B r) (B s)|
        ≤ ∑ r : Fin 3, |∑ s : Fin 3, (cf i r * cf k s) * h (B r) (B s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin 3, ∑ s : Fin 3, |(cf i r * cf k s) * h (B r) (B s)| :=
          Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin 3, ∑ s : Fin 3,
            |cf i r * cf k s| *
              Real.sqrt (sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (h_entry r s) (abs_nonneg _)
      _ = (∑ r : Fin 3, ∑ s : Fin 3, |cf i r * cf k s|) *
            Real.sqrt (sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h) := by
          simp only [← Finset.sum_mul]
  unfold curvatureOperatorPairing GenericTypeI.cb
  have hterm : ∀ i j k l,
      metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p
          ![cb i, cb j, cb k, cb l] * h (cb i) (cb k) * h (cb j) (cb l) ≤
        |metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p
            ![cb i, cb j, cb k, cb l]| *
          ((∑ r, ∑ s, |cf i r * cf k s|) * (∑ t, ∑ u, |cf j t * cf l u|)) *
          sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h := by
    intro i j k l
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, abs_mul]
    calc |metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p
            ![cb i, cb j, cb k, cb l]| * |h (cb i) (cb k)| * |h (cb j) (cb l)|
        ≤ |metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p
              ![cb i, cb j, cb k, cb l]| *
            ((∑ r, ∑ s, |cf i r * cf k s|) *
              Real.sqrt (sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h)) *
            ((∑ t, ∑ u, |cf j t * cf l u|) *
              Real.sqrt (sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h)) := by
          gcongr
          · exact h_cb_bd i k
          · exact h_cb_bd j l
      _ = |metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p
              ![cb i, cb j, cb k, cb l]| *
            ((∑ r, ∑ s, |cf i r * cf k s|) * (∑ t, ∑ u, |cf j t * cf l u|)) *
            (Real.sqrt (sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h) *
              Real.sqrt (sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h)) := by
          ring
      _ = _ := by
          rw [Real.mul_self_sqrt hpos_h.le]
  calc (∑ i, ∑ j, ∑ k, ∑ l,
        metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p
          ![cb i, cb j, cb k, cb l] * h (cb i) (cb k) * h (cb j) (cb l))
      ≤ ∑ i, ∑ j, ∑ k, ∑ l,
          |metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p
              ![cb i, cb j, cb k, cb l]| *
            ((∑ r, ∑ s, |cf i r * cf k s|) * (∑ t, ∑ u, |cf j t * cf l u|)) *
            sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm i j k l
    _ = M_bnd * sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h := by
        simp only [M_bnd, Finset.sum_mul]

private lemma slowCyl_sum4_hTest {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → ℝ)
    (i₀ j₀ : Fin n) (h : Fin n → Fin n → ℝ)
    (hh : ∀ i j, h i j = (if i = i₀ ∧ j = j₀ then (1 : ℝ) else 0) +
      (if i = j₀ ∧ j = i₀ then (1 : ℝ) else 0))
    (h01 : F i₀ i₀ j₀ j₀ = 0) (h10 : F j₀ j₀ i₀ i₀ = 0) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      F i j k l * h i k * h j l) =
      F i₀ j₀ j₀ i₀ + F j₀ i₀ i₀ j₀ := by
  have sum4_delta : ∀ a1 a2 a3 a4 : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        F i j k l * (if i = a1 ∧ k = a3 then (1 : ℝ) else 0) *
          (if j = a2 ∧ l = a4 then (1 : ℝ) else 0)) = F a1 a2 a3 a4 := by
    intro a1 a2 a3 a4
    rw [Finset.sum_eq_single a1
      (fun i _ hi => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
        Finset.sum_eq_zero fun l _ => by simp [hi])
      (fun hm => absurd (Finset.mem_univ a1) hm)]
    rw [Finset.sum_eq_single a2
      (fun j _ hj => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by simp [hj])
      (fun hm => absurd (Finset.mem_univ a2) hm)]
    rw [Finset.sum_eq_single a3
      (fun k _ hk => Finset.sum_eq_zero fun l _ => by simp [hk])
      (fun hm => absurd (Finset.mem_univ a3) hm)]
    rw [Finset.sum_eq_single a4
      (fun l _ hl => by simp [hl])
      (fun hm => absurd (Finset.mem_univ a4) hm)]
    simp
  have hexp : ∀ i j k l,
      F i j k l * h i k * h j l =
        F i j k l * (if i = i₀ ∧ k = j₀ then (1 : ℝ) else 0) *
          (if j = i₀ ∧ l = j₀ then (1 : ℝ) else 0) +
        F i j k l * (if i = i₀ ∧ k = j₀ then (1 : ℝ) else 0) *
          (if j = j₀ ∧ l = i₀ then (1 : ℝ) else 0) +
        F i j k l * (if i = j₀ ∧ k = i₀ then (1 : ℝ) else 0) *
          (if j = i₀ ∧ l = j₀ then (1 : ℝ) else 0) +
        F i j k l * (if i = j₀ ∧ k = i₀ then (1 : ℝ) else 0) *
          (if j = j₀ ∧ l = i₀ then (1 : ℝ) else 0) := by
    intro i j k l
    rw [hh i k, hh j l]
    ring
  simp_rw [hexp, Finset.sum_add_distrib]
  rw [sum4_delta i₀ i₀ j₀ j₀, sum4_delta i₀ j₀ j₀ i₀,
    sum4_delta j₀ i₀ i₀ j₀, sum4_delta j₀ j₀ i₀ i₀, h01, h10]
  ring

private lemma slowReference_metricRm04_swap (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (p : Cyl) (u v : TangentSpace CylModel p) :
    metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p ![v, u, u, v] =
      metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p ![u, v, v, u] := by
  have ht0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hG0 : slowReferenceMetric a ha ha' 0 =
      slowReferenceDoublyWarpedMetric a 1 ha ha' zero_lt_one le_rfl := by
    have h := slowReferenceDoublyWarpedMetric_eq_slowReferenceMetric ha ha' ht0
    simpa [sub_zero] using h.symm
  have hRm1 := DFunLike.congr_fun
    (DFunLike.congr_fun (metricRm04_slowReference_eq a 1 ha ha' zero_lt_one le_rfl) p)
    ![v, u, u, v]
  have hRm2 := DFunLike.congr_fun
    (DFunLike.congr_fun (metricRm04_slowReference_eq a 1 ha ha' zero_lt_one le_rfl) p)
    ![u, v, v, u]
  rw [hG0]
  erw [hRm1, hRm2, add_apply, add_apply,
    tensor0SField_smulByFun_apply, tensor0SField_smulByFun_apply]
  simp only [Tensor0SSpace.smul_apply, smul_eq_mul, slowCurvSphForm_apply, slowCurvRadForm_apply]
  rw [show ![v, u, u, v] 0 = v from rfl, show ![v, u, u, v] 1 = u from rfl,
    show ![v, u, u, v] 2 = u from rfl, show ![v, u, u, v] 3 = v from rfl,
    show ![u, v, v, u] 0 = u from rfl, show ![u, v, v, u] 1 = v from rfl,
    show ![u, v, v, u] 2 = v from rfl, show ![u, v, v, u] 3 = u from rfl]
  have hs : slowSphTensor a 1 ha ha' zero_lt_one le_rfl p ![v, u] =
      slowSphTensor a 1 ha ha' zero_lt_one le_rfl p ![u, v] := by
    rw [slowSphTensor_apply, slowSphTensor_apply]
    erw [sphereGS_symm]
  rw [hs]
  ring

/-- Defect 1: the unnormalized chart pairing in `Defs/SlowBranch.lean`'s `lambdaMaxRm` blows up as
`|x| → ∞` even at `t = 0`, contradicting `2 * lambdaMaxRm ≤ (1 + C a) / (1 - t)`. -/
theorem not_lambdaMaxRm_bounded {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ p : Cyl,
        2 * lambdaMaxRm (slowReferenceMetric a ha ha' t) p ≤ (1 + C * a) / (1 - t) := by
  rintro ⟨C, _, hbd⟩
  obtain ⟨i₀, j₀, c₀, hc₀, C₁, hpair_lb⟩ := slowReference_chart_pairing_blowup a ha ha'
  have hne_ij : i₀ ≠ j₀ := by
    intro heq
    subst heq
    let x0 : ℝ := Real.sqrt (max 1 ((C₁ + 1) / (a * c₀)))
    have hx0_1 : 1 ≤ x0 ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact le_max_left _ _
    have hx0_U : (C₁ + 1) / c₀ ≤ slowReferenceU a 1 x0 := by
      have h1 : (C₁ + 1) / (a * c₀) ≤ x0 ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; exact le_max_right _ _
      have h2 : (C₁ + 1) / c₀ ≤ a * x0 ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left h1 ha.le
        have hid : a * ((C₁ + 1) / (a * c₀)) = (C₁ + 1) / c₀ := by
          field_simp [ha.ne']
        linarith
      linarith [slowReferenceU_ge_a_sq ha ha' zero_le_one x0]
    let p0 : Cyl := (sphereBase, x0)
    let v0 := DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis
      (I := CylModel) p0 i₀
    have ht0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
    have hG0 : slowReferenceMetric a ha ha' 0 =
        slowReferenceDoublyWarpedMetric a 1 ha ha' zero_lt_one le_rfl := by
      have h := slowReferenceDoublyWarpedMetric_eq_slowReferenceMetric ha ha' ht0
      simpa [sub_zero] using h.symm
    have hz : metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p0
        ![v0, v0, v0, v0] = 0 := by
      have hRm := DFunLike.congr_fun
        (DFunLike.congr_fun (metricRm04_slowReference_eq a 1 ha ha' zero_lt_one le_rfl) p0)
        ![v0, v0, v0, v0]
      rw [hG0]
      erw [hRm, add_apply, tensor0SField_smulByFun_apply, tensor0SField_smulByFun_apply,
        Tensor0SSpace.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul, smul_eq_mul,
        slowCurvSphForm_apply, slowCurvRadForm_apply]
      rw [show ![v0, v0, v0, v0] 0 = v0 from rfl, show ![v0, v0, v0, v0] 1 = v0 from rfl,
        show ![v0, v0, v0, v0] 2 = v0 from rfl, show ![v0, v0, v0, v0] 3 = v0 from rfl]
      ring
    have hlb := hpair_lb x0 hx0_1
    change c₀ * slowReferenceU a 1 x0 - C₁ ≤
      metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p0 ![v0, v0, v0, v0] at hlb
    have hpos : 0 < c₀ * slowReferenceU a 1 x0 - C₁ := by
      have hm := mul_le_mul_of_nonneg_left hx0_U hc₀.le
      have hid : c₀ * ((C₁ + 1) / c₀) = C₁ + 1 := by field_simp [hc₀.ne']
      linarith
    linarith
  let b := DifferentialGeometry.Tensor.Coordinates.chartModelBasis CylinderModelSpace
  let l : Fin (Module.finrank ℝ CylinderModelSpace) → CylinderModelSpace →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  let hTest (p : Cyl) : TangentSpace CylModel p →L[ℝ] TangentSpace CylModel p →L[ℝ] ℝ :=
    let e : TangentSpace CylModel p →L[ℝ] CylinderModelSpace :=
      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv
        (I := CylModel) p).toContinuousLinearMap
    ((l i₀).comp e).smulRight ((l j₀).comp e) +
      ((l j₀).comp e).smulRight ((l i₀).comp e)
  have hsymm : ∀ (p : Cyl) (v w : TangentSpace CylModel p), hTest p v w = hTest p w v :=
    fun p v w => by
      simp only [hTest, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_apply, smul_eq_mul]
      ring
  have hb_eval : ∀ (p : Cyl) i j,
      hTest p (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis
          (I := CylModel) p i)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis
          (I := CylModel) p j) =
      (if i = i₀ ∧ j = j₀ then (1 : ℝ) else 0) + (if i = j₀ ∧ j = i₀ then (1 : ℝ) else 0) := by
    intro p i j
    have hbi : ∀ k : Fin (Module.finrank ℝ CylinderModelSpace),
        DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := CylModel) p
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis
            (I := CylModel) p k) = b k := fun k => by
      rw [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    simp only [hTest, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_apply, smul_eq_mul,
      hbi, l, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    have hmul_ite : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        (if P then (1 : ℝ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 :=
      fun P Q _ _ => by by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
    rw [hmul_ite, hmul_ite]
  have ht0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hG0 : slowReferenceMetric a ha ha' 0 =
      slowReferenceDoublyWarpedMetric a 1 ha ha' zero_lt_one le_rfl := by
    have h := slowReferenceDoublyWarpedMetric_eq_slowReferenceMetric ha ha' ht0
    simpa [sub_zero] using h.symm
  have hnorm_ub : ∃ K > 0, ∀ x : ℝ,
      sym02ChartNormSq (slowReferenceMetric a ha ha' 0) (sphereBase, x)
        (hTest (sphereBase, x)) ≤ K := by
    let s0 : CylinderModelSpace := ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
    let s1 : CylinderModelSpace := (slowSphereFrame sphereBase 0, (0 : ℝ))
    let s2 : CylinderModelSpace := (slowSphereFrame sphereBase 1, (0 : ℝ))
    let hM : CylinderModelSpace →L[ℝ] CylinderModelSpace →L[ℝ] ℝ :=
      (l i₀).smulRight (l j₀) + (l j₀).smulRight (l i₀)
    let M0 : ℝ := |hM s0 s0| + |hM s0 s1| + |hM s0 s2| +
      |hM s1 s1| + |hM s1 s2| + |hM s2 s2| + 1
    have hM0_pos : 0 < M0 := by positivity
    refine ⟨9 * ((5 / 4 : ℝ) * M0) ^ 2, by positivity, fun x => ?_⟩
    let p : Cyl := (sphereBase, x)
    rw [sym02ChartNormSq_eq_sym02TensorNormSq, hG0, sym02TensorNormSq_eq_sum_orthonormal
      (I := CylModel) (slowReferenceDoublyWarpedMetric a 1 ha ha' zero_lt_one le_rfl) p
      (slowCylFrame a 1 ha ha' zero_lt_one le_rfl p)
      (slowCylFrame_orthonormal a 1 ha ha' zero_lt_one le_rfl p)]
    have hUpos : 0 < slowReferenceU a 1 x := slowReferenceU_pos ha ha' zero_lt_one
    have hU45 : (4 / 5 : ℝ) ≤ slowReferenceU a 1 x := by
      have := slowReferenceU_ge (lam := 1) ha ha' x
      nlinarith
    have hsqinv : (Real.sqrt (slowReferenceU a 1 x))⁻¹ ≤ 5 / 4 := by
      have h1 : 1 ≤ Real.sqrt (5 / 4 : ℝ) := by
        rw [Real.one_le_sqrt]; norm_num
      have h2 : (Real.sqrt (slowReferenceU a 1 x))⁻¹ ≤ Real.sqrt (5 / 4 : ℝ) := by
        rw [← Real.sqrt_inv]
        apply Real.sqrt_le_sqrt
        rw [inv_le_iff_one_le_mul₀ hUpos]
        nlinarith
      have h3 : Real.sqrt (5 / 4 : ℝ) ≤ 5 / 4 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 / 4 by norm_num)]
      linarith
    have hUinv : (slowReferenceU a 1 x)⁻¹ ≤ 5 / 4 := by
      rw [inv_le_iff_one_le_mul₀ hUpos]; linarith
    let B := slowCylFrame a 1 ha ha' zero_lt_one le_rfl p
    have he_apply : ∀ v w : TangentSpace CylModel p,
        hTest p v w =
          hM (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv
              (I := CylModel) p v)
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv
              (I := CylModel) p w) := by
      intro v w
      simp [hTest, hM]
    have hB0 : DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := CylModel) p
        (B 0) = s0 := by
      have h0 : B 0 =
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv
            (I := CylModel) p).symm s0 := by
        rw [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_symm_apply,
          show B = slowCylFrame a 1 ha ha' zero_lt_one le_rfl p from rfl,
          slowCylFrame_zero, slowReferenceV_one, Real.sqrt_one, inv_one]
        rfl
      rw [h0, ContinuousLinearEquiv.apply_symm_apply]
    have hB1 : DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := CylModel) p
        (B 1) = (Real.sqrt (slowReferenceU a 1 x))⁻¹ • s1 := by
      have h1s : B 1 =
          ((Real.sqrt (slowReferenceU a 1 x))⁻¹ • slowSphereFrame sphereBase 0, (0 : ℝ)) :=
        slowCylFrame_succ a 1 ha ha' zero_lt_one le_rfl p 0
      have h1 : B 1 =
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv
            (I := CylModel) p).symm ((Real.sqrt (slowReferenceU a 1 x))⁻¹ • s1) := by
        rw [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_symm_apply]
        have hsm : (Real.sqrt (slowReferenceU a 1 x))⁻¹ • s1 =
            ((Real.sqrt (slowReferenceU a 1 x))⁻¹ • slowSphereFrame sphereBase 0, (0 : ℝ)) :=
          Prod.ext rfl (smul_zero _)
        exact h1s.trans hsm.symm
      rw [h1, ContinuousLinearEquiv.apply_symm_apply]
    have hB2 : DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := CylModel) p
        (B 2) = (Real.sqrt (slowReferenceU a 1 x))⁻¹ • s2 := by
      have h2s : B 2 =
          ((Real.sqrt (slowReferenceU a 1 x))⁻¹ • slowSphereFrame sphereBase 1, (0 : ℝ)) :=
        slowCylFrame_succ a 1 ha ha' zero_lt_one le_rfl p 1
      have h2 : B 2 =
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv
            (I := CylModel) p).symm ((Real.sqrt (slowReferenceU a 1 x))⁻¹ • s2) := by
        rw [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_symm_apply]
        have hsm : (Real.sqrt (slowReferenceU a 1 x))⁻¹ • s2 =
            ((Real.sqrt (slowReferenceU a 1 x))⁻¹ • slowSphereFrame sphereBase 1, (0 : ℝ)) :=
          Prod.ext rfl (smul_zero _)
        exact h2s.trans hsm.symm
      rw [h2, ContinuousLinearEquiv.apply_symm_apply]
    have hsM : ∀ u v : CylinderModelSpace, hM u v = hM v u := fun u v => by
      simp only [hM, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      ring
    have ha00 := abs_nonneg (hM s0 s0)
    have ha01 := abs_nonneg (hM s0 s1)
    have ha02 := abs_nonneg (hM s0 s2)
    have ha11 := abs_nonneg (hM s1 s1)
    have ha12 := abs_nonneg (hM s1 s2)
    have ha22 := abs_nonneg (hM s2 s2)
    have hs00 : |hM s0 s0| ≤ M0 := by dsimp only [M0]; linarith
    have hs01 : |hM s0 s1| ≤ M0 := by dsimp only [M0]; linarith
    have hs02 : |hM s0 s2| ≤ M0 := by dsimp only [M0]; linarith
    have hs11 : |hM s1 s1| ≤ M0 := by dsimp only [M0]; linarith
    have hs12 : |hM s1 s2| ≤ M0 := by dsimp only [M0]; linarith
    have hs22 : |hM s2 s2| ≤ M0 := by dsimp only [M0]; linarith
    have hBa : ∀ r t : Fin 3, |hTest p (B r) (B t)| ≤ (5 / 4 : ℝ) * M0 := by
      intro r t
      rw [he_apply]
      fin_cases r <;> fin_cases t <;> dsimp only
      · erw [hB0]; linarith
      · erw [hB0, hB1]; rw [ContinuousLinearMap.map_smul, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hUpos))]
        exact mul_le_mul hsqinv hs01 (abs_nonneg _) (by positivity)
      · erw [hB0, hB2]; rw [ContinuousLinearMap.map_smul, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hUpos))]
        exact mul_le_mul hsqinv hs02 (abs_nonneg _) (by positivity)
      · erw [hB0, hB1]; rw [hsM, ContinuousLinearMap.map_smul, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hUpos))]
        exact mul_le_mul hsqinv hs01 (abs_nonneg _) (by positivity)
      · erw [hB1]
        rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt hUpos.le, abs_mul, abs_of_pos (inv_pos.mpr hUpos)]
        exact mul_le_mul hUinv hs11 (abs_nonneg _) (by positivity)
      · erw [hB1, hB2]
        rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt hUpos.le, abs_mul, abs_of_pos (inv_pos.mpr hUpos)]
        exact mul_le_mul hUinv hs12 (abs_nonneg _) (by positivity)
      · erw [hB0, hB2]; rw [hsM, ContinuousLinearMap.map_smul, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hUpos))]
        exact mul_le_mul hsqinv hs02 (abs_nonneg _) (by positivity)
      · erw [hB1, hB2]
        rw [hsM, map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt hUpos.le, abs_mul, abs_of_pos (inv_pos.mpr hUpos)]
        exact mul_le_mul hUinv hs12 (abs_nonneg _) (by positivity)
      · erw [hB2]
        rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt hUpos.le, abs_mul, abs_of_pos (inv_pos.mpr hUpos)]
        exact mul_le_mul hUinv hs22 (abs_nonneg _) (by positivity)
    have hsum_le : (∑ r : Fin 3, ∑ t : Fin 3, (hTest p (B r) (B t)) ^ 2) ≤
        9 * ((5 / 4 : ℝ) * M0) ^ 2 := by
      calc (∑ r : Fin 3, ∑ t : Fin 3, (hTest p (B r) (B t)) ^ 2)
          ≤ ∑ _r : Fin 3, ∑ _t : Fin 3, ((5 / 4 : ℝ) * M0) ^ 2 := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun t _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hBa r t) 2
        _ = 9 * ((5 / 4 : ℝ) * M0) ^ 2 := by simp; ring
    exact hsum_le
  obtain ⟨K, hK_pos, hK_ub⟩ := hnorm_ub
  let x : ℝ := Real.sqrt (max 1 ((K * (1 + C * a + 1) / 4 + C₁ + 1) / (a * c₀)))
  have hx1 : 1 ≤ x ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact le_max_left _ _
  have hUx_lb : (K * (1 + C * a + 1) / 4 + C₁ + 1) / c₀ ≤ slowReferenceU a 1 x := by
    have h1 : (K * (1 + C * a + 1) / 4 + C₁ + 1) / (a * c₀) ≤ x ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact le_max_right _ _
    have h2 : (K * (1 + C * a + 1) / 4 + C₁ + 1) / c₀ ≤ a * x ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h1 ha.le
      have hid : a * ((K * (1 + C * a + 1) / 4 + C₁ + 1) / (a * c₀)) =
          (K * (1 + C * a + 1) / 4 + C₁ + 1) / c₀ := by
        field_simp [ha.ne']
      linarith
    have h3 : a * x ^ 2 ≤ slowReferenceU a 1 x := by
      have := slowReferenceU_ge_a_sq ha ha' zero_le_one x
      linarith
    linarith
  let p : Cyl := (sphereBase, x)
  have hp_bd := hbd 0 ht0 p
  rw [sub_zero, div_one] at hp_bd
  have hnorm_pos : 0 < sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p (hTest p) := by
    rw [sym02ChartNormSq_eq_sym02TensorNormSq, hG0,
      sym02TensorNormSq_eq_sum_orthonormal (I := CylModel)
        (slowReferenceDoublyWarpedMetric a 1 ha ha' zero_lt_one le_rfl) p
        (slowCylFrame a 1 ha ha' zero_lt_one le_rfl p)
        (slowCylFrame_orthonormal a 1 ha ha' zero_lt_one le_rfl p)]
    let B := slowCylFrame a 1 ha ha' zero_lt_one le_rfl p
    have hnn_sum : 0 ≤ ∑ r : Fin 3, ∑ t : Fin 3, (hTest p (B r) (B t)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hnn_sum (fun hzero => ?_)
    have hall0 : ∀ r t : Fin 3, hTest p (B r) (B t) = 0 := by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        Finset.sum_nonneg fun t _ => sq_nonneg (hTest p (B r) (B t))).mp hzero.symm
      intro r t
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
        sq_nonneg (hTest p (B r) (B t))).mp (h1 r (Finset.mem_univ r)) t (Finset.mem_univ t)
      exact sq_eq_zero_iff.mp h2
    let cbi := DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis
      (I := CylModel) p i₀
    let cbj := DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis
      (I := CylModel) p j₀
    have hcbi : cbi = ∑ r : Fin 3, (B.repr cbi r) • B r := (B.sum_repr cbi).symm
    have hcbj : cbj = ∑ t : Fin 3, (B.repr cbj t) • B t := (B.sum_repr cbj).symm
    have h0 : hTest p cbi cbj = 0 := by
      rw [hcbi, hcbj]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        hall0, mul_zero, Finset.sum_const_zero]
    have hev := hb_eval p i₀ j₀
    have hev1 : (if i₀ = i₀ ∧ j₀ = j₀ then (1 : ℝ) else 0) +
        (if i₀ = j₀ ∧ j₀ = i₀ then (1 : ℝ) else 0) = 1 := by simp [hne_ij]
    rw [hev1] at hev
    change hTest p cbi cbj = 1 at hev
    linarith
  have hpair_ge : curvatureOperatorPairing (slowReferenceMetric a ha ha' 0) p (hTest p) ≥
      2 * (c₀ * slowReferenceU a 1 x - C₁) := by
    unfold curvatureOperatorPairing GenericTypeI.cb
    let cb := DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel) p
    have hzero_pair : ∀ u v : TangentSpace CylModel p,
        metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p ![u, u, v, v] = 0 := by
      intro u v
      have hRm := DFunLike.congr_fun
        (DFunLike.congr_fun (metricRm04_slowReference_eq a 1 ha ha' zero_lt_one le_rfl) p)
        ![u, u, v, v]
      rw [hG0]
      erw [hRm, add_apply, tensor0SField_smulByFun_apply, tensor0SField_smulByFun_apply,
        Tensor0SSpace.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul, smul_eq_mul,
        slowCurvSphForm_apply, slowCurvRadForm_apply]
      rw [show ![u, u, v, v] 0 = u from rfl, show ![u, u, v, v] 1 = u from rfl,
        show ![u, u, v, v] 2 = v from rfl, show ![u, u, v, v] 3 = v from rfl]
      ring
    have hsum := slowCyl_sum4_hTest
      (fun i j k l => metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p
        ![cb i, cb j, cb k, cb l])
      i₀ j₀ (fun i j => hTest p (cb i) (cb j))
      (fun i j => hb_eval p i j)
      (hzero_pair (cb i₀) (cb j₀))
      (hzero_pair (cb j₀) (cb i₀))
    rw [hsum, slowReference_metricRm04_swap a ha ha' p (cb i₀) (cb j₀)]
    have hlb : c₀ * slowReferenceU a 1 x - C₁ ≤
        metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p
          ![cb i₀, cb j₀, cb j₀, cb i₀] := hpair_lb x hx1
    linarith only [hlb]
  have hnorm_leK : sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p (hTest p) ≤ K := hK_ub x
  have hS_bdd := slowReference_lambdaMaxRm_bddAbove a ha ha' x
  have hmem_S :
      curvatureOperatorPairing (slowReferenceMetric a ha ha' 0) p (hTest p) /
          sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p (hTest p) ∈
        {q : ℝ | ∃ h : TangentSpace CylModel p →L[ℝ] TangentSpace CylModel p →L[ℝ] ℝ,
          (∀ v w, h v w = h w v) ∧
            0 < sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h ∧
            q = curvatureOperatorPairing (slowReferenceMetric a ha ha' 0) p h /
              sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p h} :=
    ⟨hTest p, fun v w => hsymm p v w, hnorm_pos, rfl⟩
  have hlam_ge : curvatureOperatorPairing (slowReferenceMetric a ha ha' 0) p (hTest p) /
      sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p (hTest p) ≤
      lambdaMaxRm (slowReferenceMetric a ha ha' 0) p :=
    le_csSup hS_bdd hmem_S
  have hquot_ge : (1 + C * a + 1) / 2 <
      curvatureOperatorPairing (slowReferenceMetric a ha ha' 0) p (hTest p) /
        sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p (hTest p) := by
    have hnum_gt : K * ((1 + C * a + 1) / 2) <
        curvatureOperatorPairing (slowReferenceMetric a ha ha' 0) p (hTest p) := by
      have hmul := mul_le_mul_of_nonneg_left hUx_lb hc₀.le
      have hid : c₀ * ((K * (1 + C * a + 1) / 4 + C₁ + 1) / c₀) =
          K * (1 + C * a + 1) / 4 + C₁ + 1 := by
        field_simp [hc₀.ne']
      linarith
    have h1 : (1 + C * a + 1) / 2 *
          sym02ChartNormSq (slowReferenceMetric a ha ha' 0) p (hTest p) ≤
        (1 + C * a + 1) / 2 * K := by
      by_cases hsign : 0 ≤ 1 + C * a + 1
      · exact mul_le_mul_of_nonneg_left hnorm_leK (by positivity)
      · have hc_ge : 0 ≤ c₀ * slowReferenceU a 1 x :=
          mul_nonneg hc₀.le (slowReferenceU_pos ha ha' zero_lt_one).le
        have hposK : 0 ≤ K * (1 + C * a + 1) / 4 := by nlinarith
        nlinarith
    rw [lt_div_iff₀ hnorm_pos]
    linarith
  linarith

/-- Defect 2: the unnormalized `C^m` chart norm `rmJetNorm` violates the weighted curvature bound
for every `m : ℕ` even at `t = 0`, because it includes the zeroth-order chart component
`rmJetTerm _ _ 0`, which grows like `U(x)` instead of `U(x)^{-1}`. -/
theorem not_rmJetNorm_weighted_bounded {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10) (m : ℕ) :
    ¬ ∃ Cm : ℝ, 0 < Cm ∧
      ∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ p : Cyl,
        ENNReal.ofReal ((slowReferenceU a (1 - t) p.2) ^ (1 + (m : ℝ) / 2)) *
          rmJetNorm (slowReferenceMetric a ha ha' t) p m ≤ ENNReal.ofReal Cm := by
  rintro ⟨Cm, hCm, hbd⟩
  obtain ⟨i₀, j₀, c₀, hc₀, C₁, hpair_lb⟩ := slowReference_chart_pairing_blowup a ha ha'
  have ht0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  let x : ℝ := Real.sqrt (max (1 / a) ((max Cm 0 + C₁ + 1) / (a * c₀)))
  have hx1 : 1 ≤ x ^ 2 := by
    have ha1 : 1 ≤ 1 / a := by
      rw [one_le_div ha]
      linarith
    rw [Real.sq_sqrt (by positivity)]
    exact le_trans ha1 (le_max_left _ _)
  have hx_U1 : 1 ≤ slowReferenceU a 1 x := by
    have h1 : 1 / a ≤ x ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact le_max_left _ _
    have h2 : 1 ≤ a * x ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h1 ha.le
      have hid : a * (1 / a) = 1 := by field_simp [ha.ne']
      linarith
    linarith [slowReferenceU_ge_a_sq ha ha' zero_le_one x]
  have hUx_lb : (max Cm 0 + C₁ + 1) / c₀ ≤ slowReferenceU a 1 x := by
    have h1 : (max Cm 0 + C₁ + 1) / (a * c₀) ≤ x ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact le_max_right _ _
    have h2 : (max Cm 0 + C₁ + 1) / c₀ ≤ a * x ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h1 ha.le
      have hid : a * ((max Cm 0 + C₁ + 1) / (a * c₀)) = (max Cm 0 + C₁ + 1) / c₀ := by
        field_simp [ha.ne']
      linarith
    linarith [slowReferenceU_ge_a_sq ha ha' zero_le_one x]
  let p : Cyl := (sphereBase, x)
  have hp_bd := hbd 0 ht0 p
  rw [sub_zero] at hp_bd
  have h0_le : rmJetTerm (slowReferenceMetric a ha ha' 0) p 0 ≤
      rmJetNorm (slowReferenceMetric a ha ha' 0) p m :=
    rmJetTerm_zero_le_rmJetNorm (slowReferenceMetric a ha ha' 0) p m
  let u₀ : CylinderModelSpace := extChartAt CylModel p p
  have hu₀ : u₀ ∈ Metric.ball (extChartAt CylModel p p) 1 := Metric.mem_ball_self zero_lt_one
  have hterm_le :
      ENNReal.ofReal ‖rmChartComponent (slowReferenceMetric a ha ha' 0) p i₀ j₀ j₀ i₀ u₀‖ ≤
        rmJetNorm (slowReferenceMetric a ha ha' 0) p m := by
    refine le_trans ?_ h0_le
    unfold rmJetTerm
    have hsup : ENNReal.ofReal
        ‖iteratedFDeriv ℝ 0 (rmChartComponent (slowReferenceMetric a ha ha' 0) p i₀ j₀ j₀ i₀) u₀‖ ≤
        ⨆ u : Metric.ball (extChartAt CylModel p p) 1,
          ENNReal.ofReal ‖iteratedFDeriv ℝ 0
            (rmChartComponent (slowReferenceMetric a ha ha' 0) p i₀ j₀ j₀ i₀) u‖ :=
      le_iSup (fun u : Metric.ball (extChartAt CylModel p p) 1 =>
        ENNReal.ofReal ‖iteratedFDeriv ℝ 0
          (rmChartComponent (slowReferenceMetric a ha ha' 0) p i₀ j₀ j₀ i₀) u‖) ⟨u₀, hu₀⟩
    rw [norm_iteratedFDeriv_zero] at hsup
    refine le_trans hsup ?_
    refine le_trans (Finset.single_le_sum (f := fun l =>
      ⨆ u : Metric.ball (extChartAt CylModel p p) 1, ENNReal.ofReal
        ‖iteratedFDeriv ℝ 0 (rmChartComponent (slowReferenceMetric a ha ha' 0) p i₀ j₀ j₀ l) u‖)
      (fun _ _ => zero_le) (Finset.mem_univ i₀)) ?_
    refine le_trans (Finset.single_le_sum (f := fun k => ∑ l,
      ⨆ u : Metric.ball (extChartAt CylModel p p) 1, ENNReal.ofReal
        ‖iteratedFDeriv ℝ 0 (rmChartComponent (slowReferenceMetric a ha ha' 0) p i₀ j₀ k l) u‖)
      (fun _ _ => zero_le) (Finset.mem_univ j₀)) ?_
    refine le_trans (Finset.single_le_sum (f := fun j => ∑ k, ∑ l,
      ⨆ u : Metric.ball (extChartAt CylModel p p) 1, ENNReal.ofReal
        ‖iteratedFDeriv ℝ 0 (rmChartComponent (slowReferenceMetric a ha ha' 0) p i₀ j k l) u‖)
      (fun _ _ => zero_le) (Finset.mem_univ j₀)) ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ∑ l,
      ⨆ u : Metric.ball (extChartAt CylModel p p) 1, ENNReal.ofReal
        ‖iteratedFDeriv ℝ 0 (rmChartComponent (slowReferenceMetric a ha ha' 0) p i j k l) u‖)
      (fun _ _ => zero_le) (Finset.mem_univ i₀)
  have hcomp_eq : rmChartComponent (slowReferenceMetric a ha ha' 0) p i₀ j₀ j₀ i₀ u₀ =
      metricRm04 (I := CylModel) (slowReferenceMetric a ha ha' 0) p
        ![DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis
            (I := CylModel) p i₀,
          DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis
            (I := CylModel) p j₀,
          DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis
            (I := CylModel) p j₀,
          DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis
            (I := CylModel) p i₀] := by
    unfold rmChartComponent
    dsimp only [u₀]
    rw [(extChartAt CylModel p).left_inv (mem_extChartAt_source p)]
    rfl
  have hval_ge : Cm + 1 ≤
      ‖rmChartComponent (slowReferenceMetric a ha ha' 0) p i₀ j₀ j₀ i₀ u₀‖ := by
    have hgt : max Cm 0 + C₁ + 1 ≤ c₀ * slowReferenceU a 1 x := by
      have hm := mul_le_mul_of_nonneg_left hUx_lb hc₀.le
      have hid : c₀ * ((max Cm 0 + C₁ + 1) / c₀) = max Cm 0 + C₁ + 1 := by
        field_simp [hc₀.ne']
      linarith
    rw [hcomp_eq, Real.norm_eq_abs]
    have h1 := le_trans (hpair_lb x hx1) (le_abs_self _)
    linarith [le_max_left Cm 0]
  have hUrpow : 1 ≤ (slowReferenceU a 1 x) ^ (1 + (m : ℝ) / 2) :=
    Real.one_le_rpow hx_U1 (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hprod_le :
      ENNReal.ofReal ((slowReferenceU a 1 x) ^ (1 + (m : ℝ) / 2) *
          ‖rmChartComponent (slowReferenceMetric a ha ha' 0) p i₀ j₀ j₀ i₀ u₀‖) ≤
        ENNReal.ofReal Cm := by
    rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos (slowReferenceU_pos ha ha' zero_lt_one) _).le]
    refine le_trans (mul_le_mul_of_nonneg_left hterm_le (zero_le : (0 : ℝ≥0∞) ≤ _)) hp_bd
  have hlt : Cm < (slowReferenceU a 1 x) ^ (1 + (m : ℝ) / 2) *
      ‖rmChartComponent (slowReferenceMetric a ha ha' 0) p i₀ j₀ j₀ i₀ u₀‖ := by
    have hmul : 1 * (Cm + 1) ≤ (slowReferenceU a 1 x) ^ (1 + (m : ℝ) / 2) *
        ‖rmChartComponent (slowReferenceMetric a ha ha' 0) p i₀ j₀ j₀ i₀ u₀‖ :=
      mul_le_mul hUrpow hval_ge (by positivity) (by positivity)
    linarith
  have hreal := ENNReal.ofReal_le_ofReal_iff hCm.le |>.mp hprod_le
  linarith

/-- At `t = 0`, the two-sided `deriv` of `slowReferenceMetric` vanishes identically at every point
because `slowReferenceMetric` equals `unitCylinderMetric` identically for `s < 0`. -/
theorem ricciFlowError_t0_deriv_zero {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (p : Cyl) (v w : TangentSpace CylModel p) :
    deriv (fun s : ℝ => (slowReferenceMetric a ha ha' s).inner p v w) 0 = 0 := by
  let f : ℝ → ℝ := fun s => (slowReferenceMetric a ha ha' s).inner p v w
  by_cases hd : DifferentiableAt ℝ f 0
  · have hleft : ∀ s : ℝ, s < 0 → f s = unitCylinderMetric.inner p v w := fun s hs => by
      have hnot : s ∉ Set.Ico (0 : ℝ) 1 := fun h => not_le_of_gt hs h.1
      dsimp only [f, slowReferenceMetric]
      rw [dite_eq_right (fun h => absurd h hnot)]
    have hcont : ContinuousAt f 0 := hd.continuousAt
    have hlim : Filter.Tendsto f (𝓝[Set.Iio (0 : ℝ)] 0) (𝓝 (f 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_c : Filter.Tendsto f (𝓝[Set.Iio (0 : ℝ)] 0)
        (𝓝 (unitCylinderMetric.inner p v w)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hleft s hs).symm
    have hf0 : f 0 = unitCylinderMetric.inner p v w :=
      tendsto_nhds_unique hlim hlim_c
    have hev : f =ᶠ[𝓝[Set.Iio (0 : ℝ)] 0] fun _ => unitCylinderMetric.inner p v w := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hleft s hs
    have hd1 : HasDerivWithinAt f (deriv f 0) (Set.Iio (0 : ℝ)) 0 :=
      hd.hasDerivAt.hasDerivWithinAt
    have hd2 : HasDerivWithinAt f 0 (Set.Iio (0 : ℝ)) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iio (0 : ℝ)) _).congr_of_eventuallyEq hev hf0
    have hu : UniqueDiffWithinAt ℝ (Set.Iio (0 : ℝ)) 0 := uniqueDiffWithinAt_Iio 0
    rw [← hd1.derivWithin hu, hd2.derivWithin hu]
  · exact deriv_zero_of_not_differentiableAt hd

/-- Explicit `t = 0` boundary defect: `ricciFlowErrorCoeff (slowReferenceMetric a ha ha') 0` drops
`∂_t g_*` and equals `2 Ric(g_*(0))`, leaving an `O(1)` spherical residual `(1 - 2a) g_S` instead
of `O(a²)`. -/
theorem ricciFlowError_t0_deriv_defect {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (v : TangentSpace (𝓡 2) sphereBase) :
    ricciFlowErrorCoeff (slowReferenceMetric a ha ha') 0 (sphereBase, 0) (v, 0) (v, 0) =
      (1 - 2 * a) * sphereGS sphereBase v v := by
  let w0 : TangentSpace CylModel (sphereBase, (0 : ℝ)) := (v, (0 : ℝ))
  change deriv (fun s => (slowReferenceMetric a ha ha' s).inner (sphereBase, 0) w0 w0) 0 +
      2 * ricciTensor (I := CylModel) (M := Cyl) (slowReferenceMetric a ha ha' 0)
        (sphereBase, 0) w0 w0 = _
  rw [ricciFlowError_t0_deriv_zero ha ha' (sphereBase, 0) w0 w0, zero_add]
  have ht0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hG0 : slowReferenceMetric a ha ha' 0 =
      slowReferenceDoublyWarpedMetric a 1 ha ha' zero_lt_one le_rfl := by
    have h := slowReferenceDoublyWarpedMetric_eq_slowReferenceMetric ha ha' ht0
    simpa [sub_zero] using h.symm
  rw [hG0, ← metricRicciAt_apply_eq_ricciTensor, metricRicciAt_slowReference_eq]
  simp only [slowRadForm_apply, slowSphTensor_apply]
  have hKS0 : slowKS a 1 0 = 1 / (2 * (1 - 2 * a)) := by
    unfold slowKS slowReferenceU
    simp
  have hKr0 : slowKr a 1 0 = -(a * (1 - 2 * a)) / (1 - 2 * a) ^ 2 := by
    unfold slowKr slowReferenceU
    simp [slowReferenceV_one]
  have hU0 : slowReferenceU a 1 0 = 1 - 2 * a := by
    unfold slowReferenceU; simp
  rw [hKS0, hKr0, hU0]
  have h12a : 1 - 2 * a ≠ 0 := by linarith
  have h12a' : 1 - a * 2 ≠ 0 := by linarith
  dsimp only [w0]
  field_simp [h12a, h12a']
  ring

/-- Defect 3: `ricciFlowErrorJetNorm` fails the manuscript's weighted `O(a² (1 + |log(1-t)|))`
bound for `slowReferenceMetric` at `t = 0` for every `m : ℕ`. -/
theorem not_ricciFlowErrorJetNorm_weighted_bounded {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (m : ℕ) :
    ¬ ∃ Cm : ℝ, 0 < Cm ∧
      ∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ p : Cyl,
        ENNReal.ofReal ((slowReferenceU a (1 - t) p.2) ^ (1 + (m : ℝ) / 2)) *
          ricciFlowErrorJetNorm (slowReferenceMetric a ha ha') t p m ≤
            ENNReal.ofReal (Cm * a ^ 2 * (1 + |Real.log (1 - t)|)) := by
  rintro ⟨Cm, hCm, hbd⟩
  have hdim : Module.finrank ℝ CylinderModelSpace = 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  obtain ⟨i₀', j₀', hdet⟩ := slowCyl_chartModelBasis_sphere_pair
  let i₀ := finCongr hdim.symm i₀'
  let b := DifferentialGeometry.Tensor.Coordinates.chartModelBasis CylinderModelSpace
  have hs0_pos : 0 < sphereGS sphereBase (b i₀).1 (b i₀).1 := by
    by_contra hle
    push Not at hle
    have h0 : sphereGS sphereBase (b i₀).1 (b i₀).1 = 0 :=
      le_antisymm hle (sphereGS_nonneg sphereBase (b i₀).1)
    have hdet' : 0 <
        sphereGS sphereBase (b i₀).1 (b i₀).1 *
            sphereGS sphereBase (b (finCongr hdim.symm j₀')).1 (b (finCongr hdim.symm j₀')).1 -
          (sphereGS sphereBase (b i₀).1 (b (finCongr hdim.symm j₀')).1) ^ 2 := by
      simpa [i₀, b] using hdet
    rw [h0, zero_mul] at hdet'
    have hsq : 0 ≤ (sphereGS sphereBase (b i₀).1 (b (finCongr hdim.symm j₀')).1) ^ 2 := sq_nonneg _
    linarith
  let S0 := sphereGS sphereBase (b i₀).1 (b i₀).1
  let B1 : ℝ := 4 * a * (1 - 2 * a) * (b i₀).2 ^ 2
  let x : ℝ := Real.sqrt (max (max (1 / a) (B1 / (a * ((1 / 4 : ℝ) * S0))))
    ((Cm * a ^ 2 + 1) / (a * ((1 / 4 : ℝ) * S0))))
  have hx_U : 1 ≤ slowReferenceU a 1 x := by
    have h1 : 1 / a ≤ x ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : 1 ≤ a * x ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h1 ha.le
      have hid : a * (1 / a) = 1 := by field_simp [ha.ne']
      linarith
    linarith [slowReferenceU_ge_a_sq ha ha' zero_le_one x]
  have hUx_B1 : B1 / ((1 / 4 : ℝ) * S0) ≤ slowReferenceU a 1 x := by
    have h1 : B1 / (a * ((1 / 4 : ℝ) * S0)) ≤ x ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : B1 / ((1 / 4 : ℝ) * S0) ≤ a * x ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h1 ha.le
      have hid : a * (B1 / (a * ((1 / 4 : ℝ) * S0))) = B1 / ((1 / 4 : ℝ) * S0) := by
        field_simp [ha.ne']
      linarith
    linarith [slowReferenceU_ge_a_sq ha ha' zero_le_one x]
  have hUx_lb : (Cm * a ^ 2 + 1) / ((1 / 4 : ℝ) * S0) ≤ slowReferenceU a 1 x := by
    have h1 : (Cm * a ^ 2 + 1) / (a * ((1 / 4 : ℝ) * S0)) ≤ x ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact le_max_right _ _
    have h2 : (Cm * a ^ 2 + 1) / ((1 / 4 : ℝ) * S0) ≤ a * x ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h1 ha.le
      have hid : a * ((Cm * a ^ 2 + 1) / (a * ((1 / 4 : ℝ) * S0))) =
          (Cm * a ^ 2 + 1) / ((1 / 4 : ℝ) * S0) := by
        field_simp [ha.ne']
      linarith
    linarith [slowReferenceU_ge_a_sq ha ha' zero_le_one x]
  let p : Cyl := (sphereBase, x)
  have ht0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hp_bd := hbd 0 ht0 p
  rw [sub_zero, Real.log_one, abs_zero, add_zero, mul_one] at hp_bd
  have hzero_le := ricciFlowErrorJetTerm_zero_le_jetNorm (slowReferenceMetric a ha ha') 0 p m
  let u₀ : CylinderModelSpace := extChartAt CylModel p p
  have hu₀ : u₀ ∈ Metric.ball (extChartAt CylModel p p) 1 := Metric.mem_ball_self zero_lt_one
  have hterm_le :
      ENNReal.ofReal ‖ricciFlowErrorComponent (slowReferenceMetric a ha ha') 0 p i₀ i₀ u₀‖ ≤
        ricciFlowErrorJetNorm (slowReferenceMetric a ha ha') 0 p m := by
    refine le_trans ?_ hzero_le
    have hsup :
        ENNReal.ofReal ‖ricciFlowErrorComponent (slowReferenceMetric a ha ha') 0 p i₀ i₀ u₀‖ ≤
          ⨆ u : Metric.ball (extChartAt CylModel p p) 1,
            ENNReal.ofReal ‖ricciFlowErrorComponent (slowReferenceMetric a ha ha') 0 p i₀ i₀ u‖ :=
      le_iSup (fun u : Metric.ball (extChartAt CylModel p p) 1 =>
        ENNReal.ofReal ‖ricciFlowErrorComponent (slowReferenceMetric a ha ha') 0 p i₀ i₀ u‖)
        ⟨u₀, hu₀⟩
    refine le_trans hsup ?_
    refine le_trans (Finset.single_le_sum (f := fun j =>
      ⨆ u : Metric.ball (extChartAt CylModel p p) 1,
        ENNReal.ofReal ‖ricciFlowErrorComponent (slowReferenceMetric a ha ha') 0 p i₀ j u‖)
      (fun _ _ => zero_le) (Finset.mem_univ i₀)) ?_
    exact Finset.single_le_sum (f := fun i => ∑ j,
      ⨆ u : Metric.ball (extChartAt CylModel p p) 1,
        ENNReal.ofReal ‖ricciFlowErrorComponent (slowReferenceMetric a ha ha') 0 p i j u‖)
      (fun _ _ => zero_le) (Finset.mem_univ i₀)
  have hcomp_val :
      ricciFlowErrorComponent (slowReferenceMetric a ha ha') 0 p i₀ i₀ u₀ =
        4 * slowKr a 1 x * (b i₀).2 ^ 2 +
          (2 * slowKr a 1 x + 2 * slowKS a 1 x) * slowReferenceU a 1 x * S0 := by
    unfold ricciFlowErrorComponent
    dsimp only [u₀]
    rw [(extChartAt CylModel p).left_inv (mem_extChartAt_source p)]
    let v0 : TangentSpace CylModel p := b i₀
    have hcb :
        DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel) p i₀ =
          v0 := by
      rw [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply,
        DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_symm_apply]
    change deriv (fun s => (slowReferenceMetric a ha ha' s).inner p _ _) 0 +
        2 * ricciTensor (I := CylModel) (M := Cyl) (slowReferenceMetric a ha ha' 0) p
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel) p i₀)
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := CylModel) p i₀) =
        _
    rw [ricciFlowError_t0_deriv_zero ha ha', zero_add, hcb]
    have hG0 : slowReferenceMetric a ha ha' 0 =
        slowReferenceDoublyWarpedMetric a 1 ha ha' zero_lt_one le_rfl := by
      have h := slowReferenceDoublyWarpedMetric_eq_slowReferenceMetric ha ha' ht0
      simpa [sub_zero] using h.symm
    rw [hG0, ← metricRicciAt_apply_eq_ricciTensor, metricRicciAt_slowReference_eq]
    simp only [slowRadForm_apply, slowSphTensor_apply, slowReferenceV_one, Real.sqrt_one, one_mul]
    dsimp only [p, v0, S0]
    ring
  have hKr_lb : -(B1 / slowReferenceU a 1 x) ≤ 4 * slowKr a 1 x * (b i₀).2 ^ 2 := by
    unfold slowKr
    have hdv : deriv (slowReferenceV a 1) x = 0 := by
      rw [show slowReferenceV a 1 = fun _ => (1 : ℝ) from funext (slowReferenceV_one a)]
      simp
    rw [hdv, slowReferenceV_one]
    simp only [mul_one, mul_zero, zero_div, add_zero, one_pow]
    have hUpos : 0 < slowReferenceU a 1 x := slowReferenceU_pos ha ha' zero_lt_one
    have hid : 4 * (-(a * (1 - 2 * a)) / slowReferenceU a 1 x ^ 2) * (b i₀).2 ^ 2 =
        -(B1 / slowReferenceU a 1 x ^ 2) := by
      dsimp only [B1]; ring
    rw [hid]
    have hdiv : B1 / slowReferenceU a 1 x ^ 2 ≤ B1 / slowReferenceU a 1 x := by
      rw [show slowReferenceU a 1 x ^ 2 = slowReferenceU a 1 x * slowReferenceU a 1 x by ring]
      exact div_le_div_of_nonneg_left
        (by dsimp only [B1]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha.le)
          (by linarith)) (sq_nonneg _))
        hUpos (by nlinarith)
    linarith
  have hS0_ne : S0 ≠ 0 := hs0_pos.ne'
  have hB1_bd : B1 / slowReferenceU a 1 x ≤ (1 / 4 : ℝ) * S0 := by
    rw [div_le_iff₀ (slowReferenceU_pos ha ha' zero_lt_one)]
    have hm := mul_le_mul_of_nonneg_left hUx_B1 (by positivity : 0 ≤ (1 / 4 : ℝ) * S0)
    have hid : (1 / 4 : ℝ) * S0 * (B1 / ((1 / 4 : ℝ) * S0)) = B1 := by
      field_simp [hS0_ne]
    linarith
  have hsph_lb : (1 / 2 : ℝ) * S0 ≤
      (2 * slowKr a 1 x + 2 * slowKS a 1 x) * slowReferenceU a 1 x * S0 := by
    have hKS_U : 1 - 2 * a ≤ 2 * slowKS a 1 x * slowReferenceU a 1 x := by
      unfold slowKS
      rw [slowReferenceV_one, mul_one]
      have hUpos : 0 < slowReferenceU a 1 x := slowReferenceU_pos ha ha' zero_lt_one
      have hax : (a * x) ^ 2 ≤ a * slowReferenceU a 1 x := by
        have := slowReferenceU_ge_a_sq ha ha' zero_le_one x
        nlinarith
      have hdiv : 2 * (a * x) ^ 2 / slowReferenceU a 1 x ≤ 2 * a := by
        rw [div_le_iff₀ hUpos]
        linarith
      have hid : 2 * (1 / (2 * slowReferenceU a 1 x) -
          (a * x) ^ 2 / slowReferenceU a 1 x ^ 2) * slowReferenceU a 1 x =
          1 - 2 * (a * x) ^ 2 / slowReferenceU a 1 x := by
        field_simp [hUpos.ne']
      rw [hid]
      linarith
    have hKr_U : -(2 * a * (1 - 2 * a)) ≤ 2 * slowKr a 1 x * slowReferenceU a 1 x := by
      unfold slowKr
      have hdv : deriv (slowReferenceV a 1) x = 0 := by
        rw [show slowReferenceV a 1 = fun _ => (1 : ℝ) from funext (slowReferenceV_one a)]
        simp
      rw [hdv, slowReferenceV_one]
      simp only [mul_one, mul_zero, zero_div, add_zero, one_pow]
      have hUpos : 0 < slowReferenceU a 1 x := slowReferenceU_pos ha ha' zero_lt_one
      have hid : 2 * (-(a * (1 - 2 * a)) / slowReferenceU a 1 x ^ 2) *
          slowReferenceU a 1 x = -(2 * a * (1 - 2 * a) / slowReferenceU a 1 x) := by
        field_simp [hUpos.ne']
      rw [hid]
      have hdiv1 : 2 * a * (1 - 2 * a) / slowReferenceU a 1 x ≤ 2 * a * (1 - 2 * a) :=
        div_le_self (by nlinarith) hx_U
      linarith
    have hcoeff : (1 / 2 : ℝ) ≤ (2 * slowKr a 1 x + 2 * slowKS a 1 x) * slowReferenceU a 1 x := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hs0_pos.le
    linarith
  have hval_ge : (1 / 4 : ℝ) * S0 ≤
      ‖ricciFlowErrorComponent (slowReferenceMetric a ha ha') 0 p i₀ i₀ u₀‖ := by
    rw [hcomp_val, Real.norm_eq_abs]
    linarith [le_abs_self (4 * slowKr a 1 x * (b i₀).2 ^ 2 +
      (2 * slowKr a 1 x + 2 * slowKS a 1 x) * slowReferenceU a 1 x * S0)]
  have hUrpow : slowReferenceU a 1 x ≤ (slowReferenceU a 1 x) ^ (1 + (m : ℝ) / 2) := by
    have h0 : (slowReferenceU a 1 x) ^ (1 : ℝ) = slowReferenceU a 1 x := Real.rpow_one _
    conv_lhs => rw [← h0]
    exact Real.rpow_le_rpow_of_exponent_le hx_U (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hprod_ge : Cm * a ^ 2 + 1 ≤
      (slowReferenceU a 1 x) ^ (1 + (m : ℝ) / 2) *
        ‖ricciFlowErrorComponent (slowReferenceMetric a ha ha') 0 p i₀ i₀ u₀‖ := by
    have h1 : slowReferenceU a 1 x * ((1 / 4 : ℝ) * S0) ≤
        (slowReferenceU a 1 x) ^ (1 + (m : ℝ) / 2) *
          ‖ricciFlowErrorComponent (slowReferenceMetric a ha ha') 0 p i₀ i₀ u₀‖ :=
      mul_le_mul hUrpow hval_ge (by positivity) (by positivity)
    have hm := mul_le_mul_of_nonneg_left hUx_lb (by positivity : 0 ≤ (1 / 4 : ℝ) * S0)
    have hid : (1 / 4 : ℝ) * S0 * ((Cm * a ^ 2 + 1) / ((1 / 4 : ℝ) * S0)) = Cm * a ^ 2 + 1 := by
      field_simp [hS0_ne]
    linarith
  have hprod_le :
      ENNReal.ofReal ((slowReferenceU a 1 x) ^ (1 + (m : ℝ) / 2) *
          ‖ricciFlowErrorComponent (slowReferenceMetric a ha ha') 0 p i₀ i₀ u₀‖) ≤
        ENNReal.ofReal (Cm * a ^ 2) := by
    rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos (slowReferenceU_pos ha ha' zero_lt_one) _).le]
    refine le_trans (mul_le_mul_of_nonneg_left hterm_le (zero_le : (0 : ℝ≥0∞) ≤ _)) hp_bd
  have hreal := ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ Cm * a ^ 2) |>.mp hprod_le
  linarith

/-- Unconditional full proof of `GenericTypeI.LemSlowReferenceStatement` (`lem:slow-reference`,
`paper/generic-type-i.tex`, lines 5185--5197) directly for the canonical statement in
`GenericTypeI/Statements/Section09.lean`. -/
theorem lem_slow_reference : LemSlowReferenceStatement := by
  obtain ⟨C_eig, hC_eig, heig⟩ := two_mul_lambdaMaxRmInv_slowReference_le
  refine ⟨⟨max C_eig 12, by positivity, ?_⟩, ?_, ?_⟩
  · intro a ha ha' gstar hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht p
      have hlam : 0 < 1 - t := sub_pos.mpr ht.2
      have hlam1 : 1 - t ≤ 1 := by linarith [ht.1]
      rw [gstar_eq_slowReferenceDoublyWarpedMetric ha ha' gstar hg ht]
      refine le_trans (heig a (1 - t) ha ha' hlam hlam1 p) ?_
      gcongr
      exact le_max_left _ _
    · intro t ht p
      have hlam : 0 < 1 - t := sub_pos.mpr ht.2
      have hlam1 : 1 - t ≤ 1 := by linarith [ht.1]
      rw [gstar_eq_slowReferenceDoublyWarpedMetric ha ha' gstar hg ht]
      exact slowReference_radial_ge_one a (1 - t) ha ha' hlam hlam1 p
    · intro t ht p
      have hlam : 0 < 1 - t := sub_pos.mpr ht.2
      have hlam1 : 1 - t ≤ 1 := by linarith [ht.1]
      rw [gstar_eq_slowReferenceDoublyWarpedMetric ha ha' gstar hg ht]
      exact slowReference_dx_normSq_le_one a (1 - t) ha ha' hlam hlam1 p
    · intro t ht p
      have hlam : 0 < 1 - t := sub_pos.mpr ht.2
      have hlam1 : 1 - t ≤ 1 := by linarith [ht.1]
      rw [gstar_eq_slowReferenceDoublyWarpedMetric ha ha' gstar hg ht]
      refine le_trans (hessianNorm_slowReference_le a (1 - t) ha ha' hlam hlam1 p) ?_
      gcongr
      exact le_max_right _ _
  · intro a ha ha' gstar hg t ht
    exact exists_ricciFlowErrorTensorWithin ha ha' gstar hg ht
  · intro m
    obtain ⟨C1, hC1, hb1⟩ := curvatureDerivativeNorm_slowReference_le m
    obtain ⟨C2, hC2, hb2⟩ := iterCov_ricciFlowErrorTensorWithin_bound m
    refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), ?_⟩
    intro a ha ha' gstar hg
    refine ⟨?_, ?_⟩
    · intro t ht p
      have hlam : 0 < 1 - t := sub_pos.mpr ht.2
      have hlam1 : 1 - t ≤ 1 := by linarith [ht.1]
      rw [gstar_eq_slowReferenceDoublyWarpedMetric ha ha' gstar hg ht]
      exact le_trans (hb1 a (1 - t) ha ha' hlam hlam1 p) (le_max_left _ _)
    · intro t ht E_t hE p
      refine le_trans (hb2 a ha ha' gstar hg ht E_t hE p) ?_
      have hfac : 0 ≤ a ^ 2 * (1 + |Real.log (1 - t)|) := by positivity
      calc C2 * a ^ 2 * (1 + |Real.log (1 - t)|)
          = C2 * (a ^ 2 * (1 + |Real.log (1 - t)|)) := by ring
        _ ≤ max C1 C2 * (a ^ 2 * (1 + |Real.log (1 - t)|)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hfac
        _ = max C1 C2 * a ^ 2 * (1 + |Real.log (1 - t)|) := by ring

end HigherOrderAndAudit

end GenericTypeI
