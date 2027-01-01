/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Bamler.MetricFlow.TwoPointFlow
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.MeasureTheory.WassersteinTwo.Primal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A shrinking pair and failure of quadratic contraction

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones
2023, Definition 3.1, Proposition 3.16 and Remark 3.17 (arXiv:2008.09298v2
Definition 3.2, Proposition 3.24 and Remark 3.25).

The metric changes with time. The transition between the two labels preserves
their real coordinate in expectation. We use the Gaussian of variance two.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal

namespace Bamler.ShrinkingPair

/-- The sum of two Gaussian density ratios bounds a quadratic from below. -/
-- BEGIN READER density_ratio_bound
theorem density_ratio_bound (x y z : ℝ) :
    2 + (x ^ 2 + y ^ 2 - 2 * z ^ 2) / 4 ≤
      gaussianDensity z * ((gaussianDensity x)⁻¹ + (gaussianDensity y)⁻¹) := by
  have ratio (t : ℝ) : gaussianDensity z * (gaussianDensity t)⁻¹ =
      Real.exp ((t ^ 2 - z ^ 2) / 4) := by
    rw [gaussianDensity, gaussianDensity,
      show (t ^ 2 - z ^ 2) / 4 = -(z ^ 2) / 4 - -(t ^ 2) / 4 by ring, Real.exp_sub]
    have hp : 0 < Real.sqrt (4 * Real.pi) := by positivity
    field_simp
  rw [mul_add, ratio x, ratio y]
  linarith [Real.add_one_le_exp ((x ^ 2 - z ^ 2) / 4),
    Real.add_one_le_exp ((y ^ 2 - z ^ 2) / 4)]
-- END READER density_ratio_bound

/-- Integrated density ratios give the precise cubic term. -/
-- BEGIN READER profile_cubic
theorem profile_cubic {x y : ℝ} (h : x ≤ y) :
    (y - x) * (1 + (y - x) ^ 2 / 24) ≤
      ((gaussianProfile y - gaussianProfile x) / 2) *
        ((gaussianDensity x)⁻¹ + (gaussianDensity y)⁻¹) := by
  let c := (gaussianDensity x)⁻¹ + (gaussianDensity y)⁻¹
  let b := 2 + (x ^ 2 + y ^ 2) / 4
  let f (z : ℝ) := gaussianProfile z * c - z * b + z ^ 3 / 6
  have hf (z : ℝ) : HasDerivAt f (gaussianDensity z * c - b + z ^ 2 / 2) z := by
    have hd := (((hasDerivAt_gaussianProfile_density z).mul_const c).sub
      ((hasDerivAt_id' z).mul_const b)).add ((hasDerivAt_pow 3 z).div_const 6)
    convert hd using 1
    norm_num
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg
    (fun z => (hf z).differentiableAt) fun z => by
      rw [(hf z).deriv]
      dsimp [c, b]
      linarith [density_ratio_bound x y z]
  have := hm h
  dsimp [f, b, c] at this
  linarith
-- END READER profile_cubic

/-- Spacing of the two symmetric probability levels around m, in normal coordinates. -/
def gap (m r : ℝ) := gaussianQuantileReal (m + r) - gaussianQuantileReal (m - r)

/-- Derivative of the gap, at interior levels. -/
def speed (m r : ℝ) :=
  (gaussianDensity (gaussianQuantileReal (m - r)))⁻¹ +
  (gaussianDensity (gaussianQuantileReal (m + r)))⁻¹

-- BEGIN READER gap_estimates
theorem gap_estimates {m r : ℝ} (hr : 0 < r) (hl : 0 < m - r) (hu : m + r < 1) :
    0 < gap m r ∧ HasDerivAt (gap m) (speed m r) r ∧
      gap m r * (1 + gap m r ^ 2 / 24) ≤ r * speed m r := by
  have ha : m - r ∈ Ioo (0 : ℝ) 1 := ⟨hl, by linarith⟩
  have hb : m + r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hu⟩
  have hlt := strictMonoOn_gaussianQuantileReal ha hb (by linarith)
  refine ⟨sub_pos.mpr hlt, ?_, ?_⟩
  · have h₁ := (hasDerivAt_gaussianQuantileReal hb).comp r
      ((hasDerivAt_id' r).const_add m)
    have h₂ := (hasDerivAt_gaussianQuantileReal ha).comp r
      ((hasDerivAt_id' r).const_sub m)
    convert h₁.sub h₂ using 1
    · rfl
    unfold speed
    ring
  · have h := profile_cubic hlt.le
    rw [gaussianProfile_gaussianQuantileReal hb, gaussianProfile_gaussianQuantileReal ha,
      show (m + r - (m - r)) / 2 = r by ring] at h
    exact h
-- END READER gap_estimates

/-- Adding 1/24 before multiplying by r squared gives a monotone expression. -/
def comparison (m r : ℝ) := r ^ 2 / gap m r ^ 2 + r ^ 2 / 24

-- BEGIN READER gap_comparison_le
theorem gap_comparison_le {m a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hl : 0 < m - b) (hu : m + b < 1) :
    comparison m b ≤ comparison m a := by
  let v (r : ℝ) := 2 * r / gap m r ^ 3 *
    (gap m r * (1 + gap m r ^ 2 / 24) - r * speed m r)
  have step (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivAt (comparison m) (v r) r ∧ v r ≤ 0 := by
    have hpos := ha.trans_le hr.1
    obtain ⟨hp, hd, hineq⟩ := gap_estimates (m := m) hpos
      (by linarith [hr.2]) (by linarith [hr.2])
    constructor
    · have h₁ := (hasDerivAt_pow 2 r).div (hd.pow 2) (pow_ne_zero 2 hp.ne')
      have h₂ := h₁.add ((hasDerivAt_pow 2 r).div_const 24)
      convert h₂ using 1
      · rfl
      dsimp [v]
      field_simp
      ring
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hineq)
  have hm : AntitoneOn (comparison m) (Icc a b) := antitoneOn_of_deriv_nonpos
    (convex_Icc _ _) (fun x hx => (step x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (step x (interior_subset hx)).1.differentiableAt.differentiableWithinAt)
    (fun x hx => (step x (interior_subset hx)).1.deriv.le.trans (step x (interior_subset hx)).2)
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
-- END READER gap_comparison_le

/-- Arithmetic form of the comparison at two diameters. -/
private theorem gap_time_bound {s t T τ r a b : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hT : 0 < T) (hτ : 0 ≤ τ) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hd : s ^ 2 - t ^ 2 = 24 * τ)
    (hin : a ≤ s / Real.sqrt T)
    (hcomp : r ^ 2 / a ^ 2 + r ^ 2 / 24 ≤
      (t / s * r) ^ 2 / b ^ 2 + (t / s * r) ^ 2 / 24) :
    b ≤ t / Real.sqrt (T + τ) := by
  have h₁ : T ≤ s ^ 2 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h := pow_le_pow_left₀ ha.le hin 2
    rw [div_pow, Real.sq_sqrt hT.le, le_div_iff₀ hT] at h
    linarith
  have h₂ : s ^ 2 / a ^ 2 + τ ≤ t ^ 2 / b ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hcomp (show 0 ≤ s ^ 2 / r ^ 2 by positivity)
    convert sub_le_sub hm (le_refl (t ^ 2 / 24)) using 1
    · rw [show τ = (s ^ 2 - t ^ 2) / 24 by linarith]
      field_simp
      ring
    · field_simp
      ring
  have h₃ : T + τ ≤ t ^ 2 / b ^ 2 := by linarith
  rw [le_div_iff₀ (by positivity)] at h₃
  rw [le_div_iff₀ (by positivity)]
  have h₄ : (b * Real.sqrt (T + τ)) ^ 2 ≤ t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  nlinarith

/-- Normal coordinates give the heat regularization estimate for one transition. -/
-- BEGIN READER gaussian_step
theorem gaussian_step {s t T τ x y : ℝ} (hs : 0 < s) (ht : 0 < t) (hle : t ≤ s)
    (hT : 0 < T) (hd : s ^ 2 - t ^ 2 = 24 * τ)
    (hin : |x - y| ≤ s / Real.sqrt T) :
    let a := gaussianProfile x
    let b := gaussianProfile y
    let p := (1 + t / s) / 2
    |gaussianQuantileReal (p * a + (1 - p) * b) -
      gaussianQuantileReal (p * b + (1 - p) * a)| ≤ t / Real.sqrt (τ + T) := by
  wlog hxy : y ≤ x generalizing x y
  · dsimp only
    rw [abs_sub_comm]
    exact this (by rwa [abs_sub_comm]) (le_of_not_ge hxy)
  have hτ : 0 ≤ τ := by nlinarith [sq_nonneg (s - t)]
  dsimp only
  rcases hxy.eq_or_lt with h | h
  · rw [h, sub_self, abs_zero]
    positivity
  set a := gaussianProfile x
  set b := gaussianProfile y
  set m := (a + b) / 2
  set r := (a - b) / 2
  have ha : m + r = a := by dsimp [m, r]; ring
  have hb : m - r = b := by dsimp [m, r]; ring
  have hr : 0 < r := half_pos (sub_pos.mpr (strictMono_gaussianProfile h))
  have hlow : 0 < m - r := hb.symm ▸ (gaussianProfile_mem_Ioo y).1
  have hupp : m + r < 1 := ha.symm ▸ (gaussianProfile_mem_Ioo x).2
  have hsmall : 0 < t / s * r := by positivity
  have hcomp : t / s * r ≤ r := mul_le_of_le_one_left hr.le ((div_le_one hs).mpr hle)
  have h0 := (gap_estimates hr hlow hupp).1
  have h1 := (gap_estimates (m := m) hsmall (by linarith) (by linarith)).1
  have hgap : gap m r = x - y := by
    rw [gap, ha, hb, gaussianQuantileReal_gaussianProfile, gaussianQuantileReal_gaussianProfile]
  have hmain := gap_time_bound hs ht hT hτ hr h0 h1 hd
    (by rw [hgap]; exact le_trans (le_abs_self _) hin)
    (gap_comparison_le hsmall hcomp hlow hupp)
  rw [show (1 + t / s) / 2 * a + (1 - (1 + t / s) / 2) * b = m + t / s * r by
        dsimp [m, r]; ring,
      show (1 + t / s) / 2 * b + (1 - (1 + t / s) / 2) * a = m - t / s * r by
        dsimp [m, r]; ring]
  change |gap m (t / s * r)| ≤ _
  rw [abs_of_pos h1, add_comm τ T]
  exact hmain
-- END READER gaussian_step

open TwoPointFlow

/-- Time is negative. The diameter is √(-24t), decreasing in forward time. -/
def diameter (t : Iio (0 : ℝ)) : ℝ := Real.sqrt (-24 * (t : ℝ))

abbrev Space (t : Iio (0 : ℝ)) := Slice (diameter t)

theorem diameter_pos (t : Iio (0 : ℝ)) : 0 < diameter t :=
  Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (by norm_num) t.property)

theorem diameter_sq (t : Iio (0 : ℝ)) : diameter t ^ 2 = -24 * (t : ℝ) :=
  Real.sq_sqrt (mul_pos_of_neg_of_neg (by norm_num) t.property).le

theorem diameter_diff (s t : Iio (0 : ℝ)) :
    diameter s ^ 2 - diameter t ^ 2 = 24 * ((t : ℝ) - (s : ℝ)) := by
  rw [diameter_sq, diameter_sq]
  ring

theorem diameter_antitone {s t : Iio (0 : ℝ)} (hst : s ≤ t) : diameter t ≤ diameter s := by
  have he := diameter_diff s t
  have h : (s : ℝ) ≤ t := hst
  nlinarith [diameter_pos s, diameter_pos t]

private theorem labels {t : Iio (0 : ℝ)} (x : Space t) : x = plus (diameter t) ∨
    x = minus (diameter t) :=
  eq_or_eq_swap (plus (diameter t)) x

/-- Probability of the positive label at the earlier time. -/
def posWeight (s t : Iio (0 : ℝ)) (x : Space t) := (1 + 2 * (x : ℝ) / diameter s) / 2

private theorem weights {s t : Iio (0 : ℝ)} (h : s ≤ t) (x : Space t) :
    0 ≤ posWeight s t x ∧ 0 ≤ 1 - posWeight s t x := by
  have hm : |2 * (x : ℝ) / diameter s| ≤ 1 := by
    rw [abs_div, abs_of_pos (diameter_pos s), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_coe, abs_of_pos (diameter_pos t), div_le_iff₀ (diameter_pos s)]
    linarith [diameter_antitone h]
  unfold posWeight
  exact ⟨by linarith [(abs_le.mp hm).1], by linarith [(abs_le.mp hm).2]⟩

/-- The two endpoint masses, with the time ordering used in their nonnegativity. -/
def law (s t : Iio (0 : ℝ)) (h : s ≤ t) (x : Space t) : ProbabilityMeasure (Space s) :=
  ⟨ENNReal.ofReal (posWeight s t x) • Measure.dirac (plus (diameter s)) +
    ENNReal.ofReal (1 - posWeight s t x) • Measure.dirac (minus (diameter s)), by
      refine ⟨?_⟩
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        ← ENNReal.ofReal_add (weights h x).1 (weights h x).2]
      simp⟩

/-- The heat transition from time t to time s. -/
def transition (s t : Iio (0 : ℝ)) (h : s ≤ t) : Kernel (Space t) (Space s) :=
  Kernel.ofFunOfCountable fun x => (law s t h x : Measure (Space s))

theorem transition_apply {s t : Iio (0 : ℝ)} (h : s ≤ t) (x : Space t) :
    transition s t h x =
    ENNReal.ofReal (posWeight s t x) • Measure.dirac (plus (diameter s)) +
    ENNReal.ofReal (1 - posWeight s t x) • Measure.dirac (minus (diameter s)) := rfl

instance transition_markov (s t : Iio (0 : ℝ)) (h : s ≤ t) :
    IsMarkovKernel (transition s t h) :=
  ⟨fun x => (law s t h x).property⟩

-- BEGIN READER transition_integral
theorem transition_integral {s t : Iio (0 : ℝ)} (h : s ≤ t) (x : Space t) (f : Space s → ℝ) :
    (∫ y, f y ∂transition s t h x) =
      posWeight s t x * f (plus (diameter s)) + (1 - posWeight s t x) * f (minus (diameter s)) := by
  rw [transition_apply, integral_add_measure
    ((integrable_dirac (by finiteness)).smul_measure (by finiteness))
    ((integrable_dirac (by finiteness)).smul_measure (by finiteness)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (weights h x).1, ENNReal.toReal_ofReal (weights h x).2,
    smul_eq_mul, smul_eq_mul]
-- END READER transition_integral

/-- The transition preserves the expected coordinate. -/
-- BEGIN READER coordinate_mean
theorem coordinate_mean {s t : Iio (0 : ℝ)} (h : s ≤ t) (x : Space t) :
    (∫ y, (y : ℝ) ∂transition s t h x) = (x : ℝ) := by
  rw [transition_integral]
  dsimp [posWeight, plus, minus]
  have hs := diameter_pos s
  field_simp
  ring
-- END READER coordinate_mean

@[simp] theorem transition_refl (t : Iio (0 : ℝ)) : transition t t le_rfl = Kernel.id := by
  ext1 x
  rw [transition_apply, Kernel.id_apply]
  have hp := diameter_pos t
  rcases labels x with rfl | rfl
  · rw [show posWeight t t (plus (diameter t)) = 1 by dsimp [posWeight, plus]; field_simp; ring]
    simp
  · rw [show posWeight t t (minus (diameter t)) = 0 by dsimp [posWeight, minus]; field_simp; ring]
    simp

/-- Composition reproduces the transition. Integration is affine interpolation. -/
-- BEGIN READER transition_comp
theorem transition_comp (r s t : Iio (0 : ℝ)) (hrs : r ≤ s) (hst : s ≤ t) :
    transition r s hrs ∘ₖ transition s t hst = transition r t (hrs.trans hst) := by
  ext1 x
  have test (u : Space r → ℝ) :
      (∫ z, u z ∂(transition r s hrs ∘ₖ transition s t hst) x) =
        ∫ z, u z ∂transition r t (hrs.trans hst) x := by
    rw [Kernel.integral_comp (Integrable.of_finite), transition_integral, transition_integral,
      transition_integral, transition_integral]
    have hs := diameter_pos s
    have hr := diameter_pos r
    dsimp [posWeight, plus, minus]
    field_simp
    ring
  ext1 E hE
  have hh := test (E.indicator 1)
  rw [integral_indicator_one hE, integral_indicator_one hE] at hh
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hh
-- END READER transition_comp

private theorem transition_levels {s t : Iio (0 : ℝ)} (h : s ≤ t) (u : Space s → ℝ) :
    let p := (1 + diameter t / diameter s) / 2
    (∫ z, u z ∂transition s t h (plus (diameter t))) =
      p * u (plus (diameter s)) + (1 - p) * u (minus (diameter s)) ∧
    (∫ z, u z ∂transition s t h (minus (diameter t))) =
      p * u (minus (diameter s)) + (1 - p) * u (plus (diameter s)) := by
  simp only [transition_integral, posWeight, plus, minus]
  constructor <;> ring

/-- The positive parameter Gaussian regularization required by journal Lemma 3.3. -/
-- BEGIN READER restricted_law
theorem restricted_law : RestrictedGaussianLaw (Slice := Space) transition := by
  intro s t hst T hT f hf
  let u (x : Space s) := gaussianProfile (f x)
  let p (x : Space t) := ∫ y, u y ∂transition s t hst.le x
  let g (x : Space t) := gaussianQuantileReal (p x)
  have hu (x : Space t) : p x ∈ Ioo (0 : ℝ) 1 :=
    integral_gaussianProfile_mem_Ioo _ hf.continuous.measurable
  have hf' : |f (plus (diameter s)) - f (minus (diameter s))| ≤ diameter s / Real.sqrt T := by
    have h := hf.dist_le_mul (plus (diameter s)) (minus (diameter s))
    rw [Real.dist_eq, dist_plus_minus (diameter_pos s), NNReal.coe_inv, Real.coe_sqrt] at h
    rwa [div_eq_inv_mul]
  have hlt : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
  have gstep := gaussian_step (diameter_pos s) (diameter_pos t) (diameter_antitone hst.le)
    (NNReal.coe_pos.mpr hT) (diameter_diff s t) hf'
  have bound : dist (g (plus (diameter t))) (g (minus (diameter t))) ≤
      ((NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ : ℝ≥0) *
        dist (plus (diameter t)) (minus (diameter t)) := by
    obtain ⟨ha, hb⟩ := transition_levels hst.le u
    rw [Real.dist_eq, dist_plus_minus (diameter_pos t), NNReal.coe_inv, Real.coe_sqrt,
      NNReal.coe_add, Real.coe_toNNReal _ hlt.le, ← div_eq_inv_mul]
    dsimp only [g, p]
    rw [ha, hb]
    exact gstep
  refine ⟨g, LipschitzWith.of_dist_le_mul fun x y => ?_,
    fun x => (gaussianProfile_gaussianQuantileReal (hu x)).symm⟩
  rcases labels x with rfl | rfl <;> rcases labels y with rfl | rfl
  · simp
  · exact bound
  · rw [dist_comm, dist_comm (minus (diameter t))]
    exact bound
  · simp
-- END READER restricted_law

/-- The shrinking ancient pair, with the full Gaussian law including parameter zero. -/
def flow : MetricFlow (Iio (0 : ℝ)) :=
  MetricFlow.ofRestrictedGaussianLaw Space transition transition_refl transition_comp restricted_law

private theorem square_coord {t : Iio (0 : ℝ)} (x : Space t) :
    (x : ℝ) ^ 2 = diameter t ^ 2 / 4 := by
  rw [← sq_abs, abs_coe, abs_of_pos (diameter_pos t)]
  ring

private theorem square_distance {t : Iio (0 : ℝ)} (x y : Space t) :
    dist x y ^ 2 = diameter t ^ 2 / 2 - 2 * (x : ℝ) * (y : ℝ) := by
  rw [Subtype.dist_eq, Real.dist_eq, sq_abs]
  nlinarith [square_coord x, square_coord y]

-- BEGIN READER variance_formula
theorem variance_formula (s t : Iio (0 : ℝ)) (h : s ≤ t) (x y : Space t) :
    metricVariance (transition s t h x) (transition s t h y) =
      ENNReal.ofReal (dist x y ^ 2 + 12 * ((t : ℝ) - (s : ℝ))) := by
  have hi (u : Space s) :
      (∫ v, dist u v ^ 2 ∂transition s t h y) =
        diameter s ^ 2 / 2 - 2 * (u : ℝ) * (y : ℝ) := by
    simp_rw [square_distance]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
      probReal_univ, one_smul, integral_const_mul, coordinate_mean]
  have hj : (∫ u, ∫ v, dist u v ^ 2 ∂transition s t h y ∂transition s t h x) =
      dist x y ^ 2 + 12 * ((t : ℝ) - (s : ℝ)) := by
    simp_rw [hi]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
      probReal_univ, one_smul, integral_mul_const, integral_const_mul, coordinate_mean,
      square_distance]
    linarith [diameter_diff s t]
  rw [← hj, ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Filter.Eventually.of_forall fun u => integral_nonneg fun v => sq_nonneg _)]
  unfold metricVariance
  apply lintegral_congr
  intro u
  rw [ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Filter.Eventually.of_forall fun v => sq_nonneg _)]
  apply lintegral_congr
  intro v
  rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
-- END READER variance_formula

/-- The flow is 12-concentrated, with equality as proved by the variance formula. -/
theorem concentrated : flow.IsHConcentrated 12 := by
  intro s t h x y
  change Space t at x y
  change metricVariance (transition s t h x) (transition s t h y) ≤
    edist x y ^ 2 + ENNReal.ofReal (((12 : ℝ≥0) : ℝ) * ((t : ℝ) - (s : ℝ)))
  have ht : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr h
  rw [variance_formula, ENNReal.ofReal_add (sq_nonneg _) (by positivity),
    ENNReal.ofReal_pow dist_nonneg, edist_dist]
  norm_num

/-- In one slice squared distance controls the signed displacement by the diameter. -/
private theorem signed_lower {s : Iio (0 : ℝ)} (u v : Space s) :
    diameter s * ((u : ℝ) - (v : ℝ)) ≤ dist u v ^ 2 := by
  rcases labels u with rfl | rfl <;> rcases labels v with rfl | rfl <;>
    rw [square_distance] <;> dsimp [plus, minus] <;> nlinarith [sq_nonneg (diameter s)]

/-- All couplings pay at least the product of the diameters in quadratic cost. -/
-- BEGIN READER quadratic_lower
theorem quadratic_lower (s t : Iio (0 : ℝ)) (h : s ≤ t) :
    ENNReal.ofReal (diameter s * diameter t) ≤
    wassersteinTwoSquared (law s t h (plus (diameter t))) (law s t h (minus (diameter t))) := by
  apply le_iInf₂
  intro q hq
  change q.IsCoupling (transition s t h (plus (diameter t)))
    (transition s t h (minus (diameter t))) at hq
  have := hq.isProbabilityMeasure
  have h₁ : (∫ z, (z.1 : ℝ) ∂q) = (plus (diameter t) : ℝ) := by
    have h' := coordinate_mean h (plus (diameter t))
    rw [← hq.fst_eq, Measure.fst, integral_map measurable_fst.aemeasurable
      (Integrable.of_finite).aestronglyMeasurable] at h'
    exact h'
  have h₂ : (∫ z, (z.2 : ℝ) ∂q) = (minus (diameter t) : ℝ) := by
    have h' := coordinate_mean h (minus (diameter t))
    rw [← hq.snd_eq, Measure.snd, integral_map measurable_snd.aemeasurable
      (Integrable.of_finite).aestronglyMeasurable] at h'
    exact h'
  have hh : diameter s * diameter t ≤ ∫ z, dist z.1 z.2 ^ 2 ∂q := by
    calc
      _ = ∫ z, diameter s * ((z.1 : ℝ) - (z.2 : ℝ)) ∂q := by
        rw [integral_const_mul, integral_sub Integrable.of_finite Integrable.of_finite, h₁, h₂]
        dsimp [plus, minus]
        ring
      _ ≤ _ := integral_mono Integrable.of_finite Integrable.of_finite fun z => signed_lower _ _
  apply (ENNReal.ofReal_le_ofReal hh).trans
  rw [ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (Filter.Eventually.of_forall fun z => sq_nonneg _)]
  apply le_of_eq
  apply lintegral_congr
  intro z
  rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
-- END READER quadratic_lower

/-- Matching the common mass on each label attains the lower bound. -/
-- BEGIN READER quadratic_exact
theorem quadratic_exact (s t : Iio (0 : ℝ)) (h : s ≤ t) :
    wassersteinTwoSquared (law s t h (plus (diameter t))) (law s t h (minus (diameter t))) =
    ENNReal.ofReal (diameter s * diameter t) := by
  refine le_antisymm ?_ (quadratic_lower s t h)
  let w := diameter t / diameter s
  let a := (1 - w) / 2
  have hw : 0 ≤ w := div_nonneg (diameter_pos t).le (diameter_pos s).le
  have ha : 0 ≤ a := div_nonneg
    (sub_nonneg.mpr ((div_le_one (diameter_pos s)).mpr (diameter_antitone h))) (by norm_num)
  let u := plus (diameter s)
  let v := minus (diameter s)
  let q := ENNReal.ofReal a • Measure.dirac (u, u) + ENNReal.ofReal w • Measure.dirac (u, v) +
    ENNReal.ofReal a • Measure.dirac (v, v)
  have h₁ : posWeight s t (plus (diameter t)) = a + w := by dsimp [posWeight, a, w, plus]; ring
  have h₂ : posWeight s t (minus (diameter t)) = a := by dsimp [posWeight, a, w, minus]; ring
  have hq : q.IsCoupling (transition s t h (plus (diameter t)))
    (transition s t h (minus (diameter t))) := by
    constructor
    · rw [transition_apply, h₁, show 1 - (a + w) = a by dsimp [a]; ring,
        ENNReal.ofReal_add ha hw, add_smul]
      simp only [q, u, v, Measure.fst, Measure.map_add _ _ measurable_fst,
        Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac]
    · rw [transition_apply, h₂, show 1 - a = w + a by dsimp [a]; ring,
        ENNReal.ofReal_add hw ha, add_smul, ← add_assoc]
      simp only [q, u, v, Measure.snd, Measure.map_add _ _ measurable_snd,
        Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac]
  unfold wassersteinTwoSquared
  refine iInf_le_of_le q (iInf_le_of_le hq ?_)
  simp only [q, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, edist_self,
    zero_pow (by decide : 2 ≠ 0), smul_eq_mul, mul_zero, zero_add, add_zero]
  rw [edist_dist, dist_plus_minus (diameter_pos s), ← ENNReal.ofReal_pow (diameter_pos s).le,
      ← ENNReal.ofReal_mul hw]
  have hs := diameter_pos s
  apply le_of_eq
  congr 1
  dsimp [w]
  field_simp
-- END READER quadratic_exact

/-- First transport distance between the two rows remains the terminal diameter. -/
-- BEGIN READER linear_exact
theorem linear_exact (s t : Iio (0 : ℝ)) (h : s ≤ t) :
    wassersteinOnePrimal
      (law s t h (plus (diameter t)))
      (law s t h (minus (diameter t))) =
        ENNReal.ofReal (diameter t) := by
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (diameter_pos s)).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← wassersteinTwoSquared_eq_of_equidistant _ _ (diameter_pos s),
    ← ENNReal.ofReal_mul (diameter_pos s).le]
  · exact quadratic_exact s t h
  · intro x y
    rcases eq_or_eq_swap x y with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (dist_swap (diameter_pos s) x)
-- END READER linear_exact

/-- Two actual conjugate heat flows on the ancient interval ending at -1.
Their first transport distance is constant, while their squared quadratic
transport distance is strictly decreasing in forward time. -/
-- BEGIN READER shrinking_pair_counterexample
theorem shrinking_pair_counterexample :
    ∃ (F : MetricFlow.{0} (Iic (-1 : ℝ))), F.IsHConcentrated 12 ∧
      ∃ (μ ν : F.ConjugateHeatFlow),
        (∀ s, wassersteinOnePrimal (μ.probability s) (ν.probability s) =
          ENNReal.ofReal (Real.sqrt 24) ∧
          wassersteinTwoSquared (μ.probability s) (ν.probability s) =
            ENNReal.ofReal (Real.sqrt (-24 * (s : ℝ)) * Real.sqrt 24)) ∧
        StrictAnti (fun s =>
          wassersteinTwoSquared (μ.probability s) (ν.probability s)) := by
  let T : Iio (0 : ℝ) := ⟨-1, by norm_num⟩
  have sub : Iic (-1 : ℝ) ⊆ Iio (0 : ℝ) :=
    fun _ hx => lt_of_le_of_lt (mem_Iic.mp hx) (by norm_num)
  let τ (s : Iic (-1 : ℝ)) : Iio (0 : ℝ) := ⟨s, sub s.property⟩
  have hτ (s : Iic (-1 : ℝ)) : τ s ≤ T := mem_Iic.mp s.property
  let F := flow.restrict sub
  let M (x : Space T) : F.ConjugateHeatFlow :=
    { probability := fun s => (transition (τ s) T (hτ s) x).toProbabilityMeasure
      reproduction := by
        intro s t hst
        exact congrArg (fun k => k x) (transition_comp (τ s) (τ t) T hst (hτ t)).symm }
  refine ⟨F, ?_, M (plus (diameter T)), M (minus (diameter T)), ?_, ?_⟩
  · intro s t hst x y
    exact concentrated (τ s) (τ t) hst x y
  · intro s
    have hT : diameter T = Real.sqrt 24 := by norm_num [diameter, T]
    have h₁ := linear_exact (τ s) T (hτ s)
    have h₂ := quadratic_exact (τ s) T (hτ s)
    rw [← hT]
    exact ⟨h₁, h₂⟩
  · intro s t hst
    apply lt_of_eq_of_lt (quadratic_exact (τ t) T (hτ t))
    apply lt_of_lt_of_eq _ (quadratic_exact (τ s) T (hτ s)).symm
    rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos (diameter_pos (τ s)) (diameter_pos T))]
    apply mul_lt_mul_of_pos_right _ (diameter_pos T)
    have hlt : (τ s : ℝ) < (τ t : ℝ) := hst
    nlinarith [diameter_diff (τ s) (τ t), diameter_pos (τ s), diameter_pos (τ t)]
-- END READER shrinking_pair_counterexample

end Bamler.ShrinkingPair
