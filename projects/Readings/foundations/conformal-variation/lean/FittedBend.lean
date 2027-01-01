/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Poincare.CollarGain
import DifferentialGeometry.Geometry.Metric.InterpolationNorm
import DifferentialGeometry.Geometry.Curvature.RoundCylinderLowCluster
import DifferentialGeometry.Geometry.Curvature.HamiltonIveyRegion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pinching and the fitted collar

The height s increases toward the tip. The conformal exponent is negative.
Here A is the whole amplitude, including the neck accuracy. We use
Morgan and Tian, arXiv:math/0607607v2, Chapter 13, pp. 325–327 for
the fit and Theorem 13.2, with the choice of C₀ on page 332.

On a fixed compact band the same fitted tensor is shorter in every
direction and has strictly positive least curvature. The theorem
simultaneous treats heights from one to four. Before one, physical
preserves the original pinching inequalities. Farther along, warped
checks the signs of the two model expressions as real inequalities.
The polar chart, curvature formulas there and the global gluing are
part of the written proof.
-/

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Poincare.CollarGain
open scoped ContDiff

noncomputable section
namespace RicciFlow.Poincare.FittedBend

def F (A q s : ℝ) := -A * expNegInvGlue (s / q)
def slope (A q s : ℝ) := -A / q * ((s / q)⁻¹ ^ 2 * expNegInvGlue (s / q))
def D (A q s : ℝ) := A / q ^ 2 * ((s / q)⁻¹ ^ 3 * ((s / q)⁻¹ - 2) * expNegInvGlue (s / q))

-- BEGIN READER smooth
theorem smooth (A q : ℝ) : ContDiff ℝ ∞ (F A q) := by
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.div_const q))
-- END READER smooth

-- BEGIN READER first
theorem first (A q : ℝ) : deriv (F A q) = slope A q := by
  funext s
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (s / q)
  simp only [Polynomial.eval_one, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X, one_mul] at h
  have d := (h.comp s ((hasDerivAt_id' s).div_const q)).const_mul (-A)
  exact d.deriv.trans (by unfold slope; ring)
-- END READER first

-- BEGIN READER second
theorem second (A q s : ℝ) : -deriv (deriv (F A q)) s = D A q s := by
  rw [first]
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X ^ 2) (s / q)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
    Polynomial.eval_mul, Polynomial.eval_sub] at h
  have d := (h.comp s ((hasDerivAt_id' s).div_const q)).const_mul (-A / q)
  have e : deriv (slope A q) s = _ := d.deriv
  rw [e]
  norm_num [D]
  ring
-- END READER second

-- BEGIN READER small
theorem small {A q s : ℝ} (ha : 0 < A) (ha' : A ≤ 1 / 10000)
    (hq : 200000 ≤ q) (hs : 0 < s) (hs' : s ≤ 4) :
    0 < D A q s ∧ D A q s ≤ 1 / 10000 ∧
      max |F A q s| |deriv (F A q) s| ≤ D A q s / 10000 := by
  let u := (s / q)⁻¹
  have hq0 : 0 < q := by linarith
  have hsq : 0 < s / q := div_pos hs hq0
  have hu : q / 4 ≤ u := by
    change q / 4 ≤ (s / q)⁻¹
    rw [inv_div]
    exact div_le_div_of_nonneg_left hq0.le hs hs'
  have hu0 : 0 < u := by linarith
  have hl : 10000 * q ≤ u * (u - 2) := by
    nlinarith [show 50000 ≤ u by linarith]
  have huq : q ≤ u ^ 2 := by nlinarith
  have hx : expNegInvGlue (s / q) = Real.exp (-u) := ite_eq_right hsq.not_ge
  have hb := Real.exp_pos (-u)
  have hd : D A q s = (A * Real.exp (-u)) * (u ^ 3 * (u - 2)) / q ^ 2 := by
    unfold D
    rw [hx]
    dsimp [u]
    ring
  rw [hd, first]
  constructor
  · have : 0 < u - 2 := by linarith
    positivity
  constructor
  · have he := Real.pow_div_factorial_le_exp u hu0.le 4
    norm_num [Nat.factorial] at he
    have hz : u ^ 3 * (u - 2) ≤ q ^ 2 * Real.exp u := by
      have h24 : 24 ≤ q ^ 2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right h24 (Real.exp_pos u).le,
        show 0 < u ^ 3 by positivity]
    apply le_trans _ ha'
    rw [Real.exp_neg, div_le_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_le_iff₀ (Real.exp_pos u)]
    linarith [mul_le_mul_of_nonneg_left hz ha.le]
  · unfold F slope
    rw [hx, neg_mul, abs_neg, abs_of_pos (mul_pos ha hb), neg_div, neg_mul, abs_neg,
      abs_of_pos (show 0 < A / q * (u ^ 2 * Real.exp (-u)) by positivity)]
    have h1 : A * Real.exp (-u) ≤ A / q * (u ^ 2 * Real.exp (-u)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq0]
      linarith [mul_le_mul_of_nonneg_left huq (mul_pos ha hb).le]
    rw [max_eq_right h1]
    field_simp
    nlinarith
-- END READER small

-- BEGIN READER outside
theorem outside {A q s : ℝ} (hq : 0 < q) (hs : s ≤ 0) :
    F A q s = 0 ∧ deriv (F A q) s = 0 ∧ deriv (deriv (F A q)) s = 0 := by
  have hz := expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hq.le)
  have hd := second A q s
  simp only [D, hz, mul_zero] at hd
  simp only [first, F, slope, hz, mul_zero, true_and]
  rw [first] at hd
  exact neg_eq_zero.mp hd
-- END READER outside

-- BEGIN READER gain
theorem gain {U : TopologicalSpace.Opens Cyl} (g : SmoothRiemannianMetric I U)
    (x : U) (hg : near g x) {A q : ℝ} (ha : 0 < A) (ha' : A ≤ 1 / 10000)
    (hq : 200000 ≤ q) (hs : 0 < z x) (hs' : z x ≤ 4) :
    let g' := rounded g (smooth A q)
    0 < D A q (z x) ∧ metricScalarAt g x + D A q (z x) < metricScalarAt g' x ∧
      nu g x + D A q (z x) < nu g' x := by
  obtain ⟨hd, hu, hr⟩ := small ha ha' hq hs hs'
  refine ⟨hd, ?_⟩
  have hf : F A q (z x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (expNegInvGlue.nonneg _)
  have hi := strict g x hg _ (smooth A q) hf (by rw [second]; exact hd)
    (by rw [second]; exact hu) (by rw [second]; exact hr)
  dsimp only at hi
  rw [second] at hi
  exact hi
-- END READER gain

-- BEGIN READER after_one
theorem after_one {K δ q s : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ)
    (hq : 200000 ≤ q) (hs : 1 ≤ s) (hs' : s ≤ 4)
    (ha : 2 * K * Real.exp q * δ ≤ 1 / 10000) :
    let A := 2 * K * Real.exp q * δ
    2 * K * δ ≤ -F A q s ∧ 2 * K * δ ≤ D A q s := by
  let A := 2 * K * Real.exp q * δ
  have hk : 0 < K := by linarith
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < s := by linarith
  have hA : 0 < A := by unfold A; positivity
  have hglue : expNegInvGlue (s / q) = Real.exp (-(q / s)) := by
    rw [expNegInvGlue, ite_eq_right (div_pos hs0 hq0).not_ge, inv_div]
  have he : 1 ≤ Real.exp (q + -(q / s)) := Real.one_le_exp_iff.mpr (by
    have ht : q / s ≤ q := (div_le_iff₀ hs0).mpr (le_mul_of_one_le_right hq0.le hs)
    linarith)
  have hf : 2 * K * δ ≤ -F A q s := by
    unfold F A
    rw [hglue]
    rw [Real.exp_add] at he
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * K * δ by positivity)]
  obtain ⟨hd, _, hr⟩ := small hA ha hq hs0 hs'
  have hc := (neg_le_abs (F A q s)).trans ((le_max_left _ _).trans hr)
  exact ⟨hf, by change 2 * K * δ ≤ D A q s; linarith⟩
-- END READER after_one

-- BEGIN READER blend
theorem blend {U : TopologicalSpace.Opens Cyl} (g : SmoothRiemannianMetric I U)
    (x : U) (hg : near g x) {K δ q : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hq : 200000 ≤ q)
    (hs : 1 ≤ z x) (hs' : z x ≤ 4) (hmin : -(2 * K * δ) ≤ nu g x)
    (ha : 2 * K * Real.exp q * δ ≤ 1 / 10000) :
    0 < nu (rounded g (smooth (2 * K * Real.exp q * δ) q)) x := by
  have hk : 0 < K := by linarith
  have h := gain g x hg (by positivity) ha hq (by linarith) hs'
  have hm := (after_one hK hδ hq hs hs' ha).2
  exact lt_of_le_of_lt (by linarith) h.2.2
-- END READER blend

local instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩

-- BEGIN READER before_one
theorem before_one {U : TopologicalSpace.Opens Cyl} (g : SmoothRiemannianMetric I U)
    (x : U) (hg : near g x) {A q a L : ℝ}
    (ha : 0 < A) (ha' : A ≤ 1 / 10000) (hq : 200000 ≤ q)
    (hs : 0 < z x) (hs' : z x ≤ 1) (ht : 0 < a)
    (hin : (metricScalarAt g x, nu g x) ∈ fixedHamiltonIveyRegion a)
    (hL : L ≤ metricScalarAt g x) :
    let g' := rounded g (smooth A q)
    (metricScalarAt g' x, nu g' x) ∈ fixedHamiltonIveyRegion a ∧ L ≤ metricScalarAt g' x := by
  have hR : 0 ≤ metricScalarAt g x := by
    have h := abs_scalar_curvature_restricted_roundCylinder_sub_one_le
      U g x (1 / 100000000) (by norm_num) hg
    linarith [(abs_le.mp h).1]
  obtain ⟨hd, hr, hn⟩ := gain g x hg ha ha' hq hs (hs'.trans (by norm_num))
  exact mem_fixedHamiltonIveyRegion_and_scalar_lower_bound_of_le ht
    (by linarith) (by linarith) (by linarith) hin hL
-- END READER before_one

open Bundle Manifold DifferentialGeometry.Geometry DifferentialGeometry.Analysis
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature.DimensionThree DifferentialGeometry.Geometry.Metric
open scoped Manifold ENNReal InnerProductSpace

variable {U : TopologicalSpace.Opens Cyl}

def within (g : SmoothRiemannianMetric I U) (W : Set U) (ε : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 2 → ∀ x ∈ W, metricDerivNorm j g (refMetric U) (refMetric U) x ≤ ε

-- BEGIN READER incoming
theorem incoming (g : SmoothRiemannianMetric I U) (x : U)
    {ε : ℝ} (he : ε ≤ 1 / 2)
    (hg : ∀ j : ℕ, j ≤ 2 → metricDerivNorm j g (refMetric U) (refMetric U) x ≤ ε) :
    |nu g x| ≤ 7207 * ε := by
  let B : Module.Basis (Fin 3) ℝ (TangentSpace I x) :=
    (DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis g x).choose.reindex
      (finCongr (by change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3; simp))
  have hb : OrthonormalBasisAt g x B := by
    intro i j
    unfold B
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply,
      (DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis g x).choose_spec]
    simp only [Equiv.apply_eq_iff_eq, delta3]
  obtain ⟨v, hv, hc⟩ :=
    exists_unit_rankOne_approx_of_roundCylinder_metric_jets U g x ε he hg B hb
  obtain ⟨_, _, _, hμ, _, _⟩ := exists_unit_least_eigenvector_low_cluster _
    (traceNormalizedCurvatureOperatorAt_isSelfAdjoint g x B) hv hc
  rw [iInf_rayleigh_traceNormalizedCurvatureOperatorAt g x B hb] at hμ
  exact hμ
-- END READER incoming

-- BEGIN READER eta
theorem eta {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1 / 2) :
    0 < Real.sqrt (1 - δ) ∧ Real.sqrt (1 - δ) ≤ 1 ∧
      |Real.sqrt (1 - δ) - 1| ≤ δ := by
  have he : 0 < 1 - δ := by linarith
  have hp := Real.sqrt_pos.mpr he
  have hsq := Real.sq_sqrt he.le
  have hu : Real.sqrt (1 - δ) ≤ 1 := by nlinarith
  refine ⟨hp, hu, ?_⟩
  rw [abs_of_nonpos (by linarith)]
  nlinarith
-- END READER eta

-- BEGIN READER interpolated
theorem interpolated (χ : U → ℝ) (hc : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hc' : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) {W : Set U} (hw : IsCompact W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : SmoothRiemannianMetric I U) {δ : ℝ},
      0 < δ → within g W δ → ∀ (r : ℝ) (hr : 0 < r), |r - 1| ≤ δ →
        within (g.convexComb (scaleMetric r hr (refMetric U)) χ hc hc') W (C * δ) := by
  obtain ⟨c, hp, h⟩ := exists_metricDerivENormSupOn_conformal_convexComb_bound
    (refMetric U) (refMetric U) (fun _ => 0) contMDiff_const χ hc hc' hw 2
  refine ⟨2 * c, by positivity, ?_⟩
  intro g δ hd hg r hr hb j hj x hx
  have hm := h g r hr
  rw [conformalMetricOfContDiff_zero, conformalMetricOfContDiff_zero] at hm
  have hsup : metricDerivENormSupOn W 2 g (refMetric U) (refMetric U) ≤ ENNReal.ofReal δ :=
    (metricDerivENormSupOn_le_iff _ _ _ _ _ _).mpr
      (fun i hi y hy => ENNReal.ofReal_le_ofReal (hg i hi y hy))
  have h₁ := (ofReal_metricDerivNorm_le_sup W 2
    (g.convexComb (scaleMetric r hr (refMetric U)) χ hc hc')
    (refMetric U) (refMetric U) hj hx).trans (hm.trans
      (mul_le_mul' le_rfl (add_le_add hsup (ENNReal.ofReal_le_ofReal hb))))
  rw [← ENNReal.ofReal_add hd.le hd.le, ← ENNReal.ofReal_mul hp.le] at h₁
  rw [show 2 * c * δ = c * (δ + δ) by ring]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h₁
-- END READER interpolated

-- BEGIN READER shorter
theorem shorter (g : SmoothRiemannianMetric I U) (x : U) {δ r w : ℝ}
    (hd : 0 < δ) (hs : δ ≤ 1 / 2) (hr : 0 < r) (hr' : r ≤ 1)
    (hw : δ ≤ -w) (χ : U → ℝ) (hc : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hc' : ∀ y, χ y ∈ Set.Icc (0 : ℝ) 1)
    (hg : metricDerivNorm 0 g (refMetric U) (refMetric U) x ≤ δ)
    (v : TangentSpace I x) :
    Real.exp (2 * w) *
      (g.convexComb (scaleMetric r hr (refMetric U)) χ hc hc').inner x v v ≤ g.inner x v v := by
  have hm : Real.exp (2 * w) ≤ 1 - δ := by
    apply (Real.exp_le_exp.mpr (show 2 * w ≤ -(2 * δ) by linarith)).trans
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * δ))
      (by linarith : 0 ≤ 1 - δ), mul_le_mul_of_nonneg_left hs hd.le]
  have h0 := metric_inner_self_nonneg (refMetric U) x v
  have h1 := metric_inner_self_nonneg g x v
  have h2 := metricDifference_abs_le g (refMetric U) (refMetric U) x v v
  rw [mul_assoc, Real.mul_self_sqrt h0] at h2
  have h3 : Real.exp (2 * w) * (r * (refMetric U).inner x v v) ≤ g.inner x v v := by
    rw [← mul_assoc]
    have h4 := (mul_le_of_le_one_right (Real.exp_pos (2 * w)).le hr').trans hm
    linarith only [mul_le_mul_of_nonneg_right h4 h0, (abs_le.mp h2).1,
      mul_le_mul_of_nonneg_right hg h0]
  have h5 := mul_le_of_le_one_left h1 (show Real.exp (2 * w) ≤ 1 by linarith)
  rw [convexComb_inner, scaleMetric_inner]
  simp only [smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left h5 (hc' x).1,
    mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr (hc' x).2)]
-- END READER shorter

-- BEGIN READER simultaneous
theorem simultaneous (χ : U → ℝ) (hc : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hc' : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) {W : Set U} (hw : IsCompact W) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ q : ℝ, 200000 ≤ q →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ hr : 0 < Real.sqrt (1 - δ), ∀ g : SmoothRiemannianMetric I U, within g W δ →
          ∀ x ∈ W, 1 ≤ z x → z x ≤ 4 →
            let m := g.convexComb (scaleMetric _ hr (refMetric U)) χ hc hc'
            let g' := rounded m (smooth (2 * K * Real.exp q * δ) q)
            0 < nu g' x ∧ 0 < metricScalarAt g' x ∧
              ∀ v : TangentSpace I x, g'.inner x v v ≤ g.inner x v v := by
  obtain ⟨C, hp, hi⟩ := interpolated χ hc hc' hw
  refine ⟨max 1 (7207 * C / 2), le_max_left _ _, ?_⟩
  intro K hK q hq
  obtain ⟨hk, he⟩ := max_le_iff.mp hK
  have hk' : 0 < K := by linarith
  refine ⟨min (1 / 2) (min ((1 / 100000000) / C)
    ((1 / 10000) / (2 * K * Real.exp q))), by positivity, ?_⟩
  intro δ hd hd'
  obtain ⟨hs, hu⟩ := le_min_iff.mp hd'
  obtain ⟨hr, hr', hr''⟩ := eta hd hs
  refine ⟨hr, ?_⟩
  intro g hg x hx hz hz'
  let m := g.convexComb (scaleMetric _ hr (refMetric U)) χ hc hc'
  have hm (j : ℕ) (hj : j ≤ 2) : metricDerivNorm j m (refMetric U) (refMetric U) x ≤ C * δ :=
    hi g hd hg _ hr hr'' j hj x hx
  have hj : C * δ ≤ 1 / 100000000 := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp (le_min_iff.mp hu).1
  have hnear : near m x := fun j h => (hm j h).trans hj
  have ha : 2 * K * Real.exp q * δ ≤ 1 / 10000 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (le_min_iff.mp hu).2
  have hl := (abs_le.mp (incoming m x (hj.trans (by norm_num)) hm)).1
  have hn : -(2 * K * δ) ≤ nu m x := by
    linarith only [hl, mul_le_mul_of_nonneg_right he hd.le]
  refine ⟨blend m x hnear hk hd hq hz hz' hn ha, ?_, ?_⟩
  · have hR := abs_scalar_curvature_restricted_roundCylinder_sub_one_le
      U m x (1 / 100000000) (by norm_num) hnear
    have h := gain m x hnear (by positivity) ha hq (by linarith) hz'
    exact lt_trans (by linarith [(abs_le.mp hR).1, h.1]) h.2.1
  · exact shorter g x hd hs hr hr' (le_trans (by nlinarith : δ ≤ 2 * K * δ)
      (after_one hk hd hq hz hz' ha).1) χ hc hc' (hg 0 (by decide) x hx)
-- END READER simultaneous

def pinched (t R ν : ℝ) : Prop :=
  -6 / (1 + 4 * t) ≤ R ∧
    let X := max 0 (-(ν / 2))
    0 < X → 2 * X * (Real.log X + Real.log (1 + t) - 3) ≤ R

-- BEGIN READER convention
theorem convention {t : ℝ} (ht : 0 ≤ t) (R ν : ℝ) :
    pinched t R ν ↔ -6 / (1 + 4 * t) ≤ R ∧
      (R, ν) ∈ fixedHamiltonIveyRegion ((1 + t) / 2) := by
  unfold pinched
  refine and_congr_right fun _ => ?_
  change (0 < max 0 (-(ν / 2)) → _) ↔
    0 ≤ ν ∨ fixedHamiltonIveyBarrier ((1 + t) / 2) (-ν) ≤ R
  by_cases hn : 0 ≤ ν
  · rw [max_eq_left (by linarith : -(ν / 2) ≤ 0)]
    simp [hn]
  · have hx : 0 < -(ν / 2) := by linarith
    have he : ((1 + t) / 2) * -ν = -(ν / 2) * (1 + t) := by ring
    rw [max_eq_right hx.le, or_iff_right hn, fixedHamiltonIveyBarrier, he,
      Real.log_mul hx.ne' (by positivity), show 2 * -(ν / 2) = -ν by ring]
    exact ⟨fun h => h hx, fun h _ => h⟩
-- END READER convention

-- BEGIN READER physical
theorem physical (g : SmoothRiemannianMetric I U) (x : U) (hg : near g x)
    {t c A q : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (ha : 0 < A) (ha' : A ≤ 1 / 10000)
    (hq : 200000 ≤ q) (hs : 0 < z x) (hs' : z x ≤ 1)
    (hin : pinched t (c * metricScalarAt g x) (c * nu g x)) :
    let g' := rounded g (smooth A q)
    pinched t (c * metricScalarAt g' x) (c * nu g' x) := by
  have ht' : 0 < c * ((1 + t) / 2) := by positivity
  have scale (R ν : ℝ) : (R, ν) ∈ fixedHamiltonIveyRegion (c * ((1 + t) / 2)) ↔
      (c * R, c * ν) ∈ fixedHamiltonIveyRegion ((1 + t) / 2) := by
    simpa only [mul_div_cancel_left₀ _ hc.ne'] using
      mem_fixedHamiltonIveyRegion_scale_iff hc ((1 + t) / 2) (c * R) (c * ν)
  obtain ⟨hL, hi⟩ := (convention ht _ _).mp hin
  rw [mul_comm c] at hL
  obtain ⟨h₁, h₂⟩ := before_one g x hg ha ha' hq hs hs' ht'
    ((scale _ _).mpr hi) ((div_le_iff₀ hc).mpr hL)
  apply (convention ht _ _).mpr
  exact ⟨by rw [mul_comm c]; exact (div_le_iff₀ hc).mp h₂, (scale _ _).mp h₁⟩
-- END READER physical

-- BEGIN READER slope_control
theorem slope_control {A q s : ℝ} (ha : 0 < A) (hq : 0 < q) (hs : 0 < s) :
    let p := -deriv (F A q) s
    0 < p ∧ p ≤ 2 * A / q ∧ D A q s = p * ((q - 2 * s) / s ^ 2) := by
  have he := Real.pow_div_factorial_le_exp (q / s) (by positivity) 2
  norm_num [Nat.factorial] at he
  have hglue : expNegInvGlue (s / q) = Real.exp (-(q / s)) := by
    rw [expNegInvGlue, ite_eq_right (div_pos hs hq).not_ge, inv_div]
  simp only [first, slope, D, neg_div, neg_mul, neg_neg, inv_div, hglue, Real.exp_neg]
  refine ⟨by positivity, ?_, ?_⟩
  · have hx : (q / s) ^ 2 * (Real.exp (q / s))⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ A / q)).trans_eq (by ring)
  · field_simp
-- END READER slope_control

-- BEGIN READER warped
theorem warped {ψ d e m B A b q s : ℝ}
    (hψ : 0 < ψ) (hc : e ≤ 0) (hd : |d| ≤ 1 - m)
    (hl : -B ≤ d / ψ) (hb : 0 ≤ B)
    (hs : 0 < s) (hs' : s ≤ b)
    (ha : 0 < A) (hq : 2 * b + B * b ^ 2 < q)
    (hm : 2 * A / q * ψ < m) :
    let p := -deriv (F A q) s
    0 < -e / ψ + D A q s + p * (d / ψ) ∧
      0 < (1 - d ^ 2) / ψ ^ 2 + 2 * p * (d / ψ) - p ^ 2 := by
  have hq0 : 0 < q := by nlinarith [mul_nonneg hb (sq_nonneg b)]
  let p := -deriv (F A q) s
  obtain ⟨hp, hp', hD⟩ := slope_control ha hq0 hs
  constructor
  · have ht : B < (q - 2 * s) / s ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (show s ^ 2 ≤ b ^ 2 by gcongr) hb]
    have hpos := mul_pos hp (show 0 < (q - 2 * s) / s ^ 2 + d / ψ by linarith)
    linarith only [hD, hpos, div_nonneg (neg_nonneg.mpr hc) hψ.le]
  · have ht : p * ψ < m := (mul_le_mul_of_nonneg_right hp' hψ.le).trans_lt hm
    have hpos : 0 < p * ψ := mul_pos hp hψ
    have h₁ : 0 < 1 - (d - p * ψ) := by linarith [(abs_le.mp hd).2]
    have h₂ : 0 < 1 + (d - p * ψ) := by linarith [(abs_le.mp hd).1]
    change 0 < (1 - d ^ 2) / ψ ^ 2 + 2 * p * (d / ψ) - p ^ 2
    convert div_pos (mul_pos h₁ h₂) (sq_pos_of_pos hψ) using 1
    field_simp
    ring
-- END READER warped

-- BEGIN READER positive
theorem positive {t R ν c : ℝ} (ht : 0 ≤ t) (hR : 0 < R) (hn : 0 < ν) (hc : 0 < c) :
    pinched t (c * R) (c * ν) := by
  apply (convention ht _ _).mpr
  exact ⟨(div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)).trans
    (mul_pos hc hR).le, Or.inl (mul_pos hc hn).le⟩
-- END READER positive

end RicciFlow.Poincare.FittedBend
