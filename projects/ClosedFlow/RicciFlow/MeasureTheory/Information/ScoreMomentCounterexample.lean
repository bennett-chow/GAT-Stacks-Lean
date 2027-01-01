/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.DensityScore
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A smooth statistical score model with unbounded fourth moment

Bamler EntropyRevision, `prop:score-moment-guard` / ER-MODEL-score-moments.
The actual density score of this two-point family has uniform normalized Fisher
control on an open parameter interval, yet its fourth moment is unbounded at
unit variance. This is a statistical model; it asserts no heat equation or
Ricci flow structure. All tilted measures use the same reference probability.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal ContDiff
namespace MeasureTheory.TwoPointScore

/-- The actual positive-atom weight, valid for every real parameter. -/
def weight (M : ℝ) : unitInterval :=
  ⟨(M ^ 2 + 1)⁻¹, inv_nonneg.mpr (by positivity),
    (inv_le_one₀ (by positivity)).mpr (by nlinarith [sq_nonneg M])⟩

/-- Canonical two-point reference probability. -/
def baseMeasure (M : ℝ) : Measure Bool := bernoulliMeasure true false (weight M)

instance instIsProbabilityMeasureBaseMeasure (M : ℝ) :
    IsProbabilityMeasure (baseMeasure M) := by
  unfold baseMeasure
  infer_instance

/-- The two centered values used to generate the density family. -/
def baseScore (M : ℝ) (y : Bool) : ℝ := if y then M else - M⁻¹

/-- Actual affine density relative to the same reference probability. -/
def density (M θ : ℝ) (y : Bool) : ℝ := 1 + θ * baseScore M y

/-- The open parameter interval on which the densities stay uniformly positive. -/
def parameterInterval (M : ℝ) : Set ℝ := Ioo ( - (2 * M)⁻¹) ((2 * M)⁻¹)

/-- The actual tilted measure, using the same density and reference measure. -/
def tiltedMeasure (M θ : ℝ) : Measure Bool :=
  (baseMeasure M).withDensity (fun y => ENNReal.ofReal (density M θ y))

/-- Exact integration against the actual two-point reference probability. -/
theorem integral_base (M : ℝ) (f : Bool → ℝ) :
    (∫ y, f y ∂baseMeasure M) = (M ^ 2 + 1)⁻¹ * f true + (1 - (M ^ 2 + 1)⁻¹) * f false := by
  rw [baseMeasure, integral_bernoulliMeasure]
  simp [weight, smul_eq_mul]

/-- Every sample function is integrable under the reference law. -/
theorem integrable_base (M : ℝ) (f : Bool → ℝ) : Integrable f (baseMeasure M) :=
  integrable_bernoulliMeasure _ _ _ _

/-- The actual generating score is centered. -/
theorem integral_baseScore {M : ℝ} (hM : 1 ≤ M) :
    (∫ y, baseScore M y ∂baseMeasure M) = 0 := by
  rw [integral_base]
  simp only [baseScore, Bool.false_eq_true, ite_false, ite_true]
  have hn : M ≠ 0 := by linarith
  have hd : M ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Its exact second moment is one. -/
theorem integral_baseScore_sq {M : ℝ} (hM : 1 ≤ M) :
    (∫ y, (baseScore M y) ^ 2 ∂baseMeasure M) = 1 := by
  rw [integral_base]
  simp only [baseScore, Bool.false_eq_true, ite_false, ite_true]
  have hn : M ≠ 0 := by linarith
  have hd : M ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Its exact fourth moment grows quadratically with M. -/
theorem integral_baseScore_four {M : ℝ} (hM : 1 ≤ M) :
    (∫ y, (baseScore M y) ^ 4 ∂baseMeasure M) = M ^ 2 - 1 + M⁻¹ ^ 2 := by
  rw [integral_base]
  simp only [baseScore, Bool.false_eq_true, ite_false, ite_true]
  have hn : M ≠ 0 := by linarith
  have hd : M ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The density is smoothly parameterized on the full real line. -/
theorem contDiff_density (M : ℝ) (y : Bool) : ContDiff ℝ (∞ : ℕ∞ω) (fun θ => density M θ y) := by
  unfold density
  fun_prop

/-- Uniform lower bound on the specified open parameter interval. -/
theorem half_lt_density {M θ : ℝ} (hM : 1 ≤ M) (hθ : θ ∈ parameterInterval M) (y : Bool) :
    (1 / 2 : ℝ) < density M θ y := by
  have hMp : 0 < M := by linarith
  have hq : |baseScore M y| ≤ M := by
    cases y
    · simp only [baseScore, Bool.false_eq_true, ite_false, abs_neg, abs_inv, abs_of_pos hMp]
      exact ((inv_le_one₀ hMp).mpr hM).trans hM
    · simp only [baseScore, ite_true, abs_of_pos hMp, le_refl]
  have hθabs : |θ| < (2 * M)⁻¹ := abs_lt.mpr hθ
  have hmul : |θ| * M < (1 / 2 : ℝ) := by
    have h := mul_lt_mul_of_pos_right hθabs hMp
    have he : (2 * M)⁻¹ * M = (1 / 2 : ℝ) := by field_simp
    rwa [he] at h
  have hb : |θ * baseScore M y| < (1 / 2 : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hq (abs_nonneg θ)).trans_lt hmul
  have hl := (abs_lt.mp hb).1
  unfold density
  linarith

/-- The actual affine density is normalized on every parameter, before positivity is used. -/
theorem integral_density {M : ℝ} (hM : 1 ≤ M) (θ : ℝ) :
    (∫ y, density M θ y ∂baseMeasure M) = 1 := by
  unfold density
  rw [integral_add (integrable_const _) ((integrable_base M _).const_mul θ),
    integral_const_mul, integral_baseScore hM]
  simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]

/-- The tilted probability measure is normalized on the intended open interval. -/
theorem isProbabilityMeasure_tilted {M θ : ℝ} (hM : 1 ≤ M) (hθ : θ ∈ parameterInterval M) :
    IsProbabilityMeasure (tiltedMeasure M θ) := by
  refine ⟨?_⟩
  rw [tiltedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_base M _) (ae_of_all _ (fun y =>
      (by linarith [half_lt_density hM hθ y] : 0 ≤ density M θ y))), integral_density hM]
  exact ENNReal.ofReal_one

/-- Actual log derivative of the actual positive density, for every tangent direction. -/
theorem densityScore_eq_formula {M θ : ℝ} (hM : 1 ≤ M) (hθ : θ ∈ parameterInterval M)
    (v : ℝ) (y : Bool) : densityScore (density M) θ v y = v * baseScore M y / density M θ y := by
  have hd : HasDerivAt (fun s => density M s y) (baseScore M y) θ := by
    have h : HasDerivAt (fun s : ℝ => 1 + s * baseScore M y) (0 + 1 * baseScore M y) θ :=
      (hasDerivAt_const θ (1 : ℝ)).add ((hasDerivAt_id θ).mul_const (baseScore M y))
    simpa only [density, zero_add, one_mul] using h
  rw [densityScore_eq v y hd.differentiableAt (by linarith [half_lt_density hM hθ y])]
  rw [hd.hasFDerivAt.fderiv]
  simp

/-- Integrate any sample function against the actual tilt by its actual density. -/
theorem integral_tilted {M θ : ℝ} (hM : 1 ≤ M) (hθ : θ ∈ parameterInterval M) (f : Bool → ℝ) :
    (∫ y, f y ∂tiltedMeasure M θ) = ∫ y, density M θ y * f y ∂baseMeasure M := by
  rw [tiltedMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal (by linarith [half_lt_density hM hθ y])]
  rfl

/-- All observables of the actual tilted finite probability space are integrable. -/
theorem integrable_tilted {M θ : ℝ} (hM : 1 ≤ M) (hθ : θ ∈ parameterInterval M) (f : Bool → ℝ) :
    Integrable f (tiltedMeasure M θ) := by
  let : IsProbabilityMeasure (tiltedMeasure M θ) := isProbabilityMeasure_tilted hM hθ
  exact Integrable.of_finite

/-- The parameter domain is open and contains the interior test parameter zero. -/
theorem parameterInterval_open_zero {M : ℝ} (hM : 1 ≤ M) :
    IsOpen (parameterInterval M) ∧ 0 ∈ parameterInterval M := by
  refine ⟨isOpen_Ioo, ?_⟩
  have hMp : 0 < M := by linarith
  have hp : 0 < (2 * M)⁻¹ := by positivity
  exact ⟨neg_neg_of_pos hp, hp⟩

/-- The generating law is exactly the tilted law at parameter zero. -/
theorem tiltedMeasure_zero (M : ℝ) : tiltedMeasure M 0 = baseMeasure M := by
  simp [tiltedMeasure, density]

/-- The canonical actual score at parameter zero recovers the prescribed centered values. -/
theorem densityScore_zero {M : ℝ} (hM : 1 ≤ M) (v : ℝ) (y : Bool) :
    densityScore (density M) 0 v y = v * baseScore M y := by
  rw [densityScore_eq_formula hM (parameterInterval_open_zero hM).2]
  simp [density]

/-- Every tilted law has mean-zero actual score in every parameter direction. -/
theorem integral_score {M θ : ℝ} (hM : 1 ≤ M) (hθ : θ ∈ parameterInterval M) (v : ℝ) :
    (∫ y, densityScore (density M) θ v y ∂tiltedMeasure M θ) = 0 := by
  rw [integral_tilted hM hθ]
  have he (y : Bool) : density M θ y * densityScore (density M) θ v y = v * baseScore M y := by
    rw [densityScore_eq_formula hM hθ]
    have hn : density M θ y ≠ 0 := by linarith [half_lt_density hM hθ y]
    field_simp
  simp_rw [he]
  rw [integral_const_mul, integral_baseScore hM, mul_zero]

/-- The actual score has uniformly bounded second moment throughout the open interval. -/
theorem integral_score_sq_le {M θ : ℝ} (hM : 1 ≤ M) (hθ : θ ∈ parameterInterval M) (v : ℝ) :
    (∫ y, (densityScore (density M) θ v y) ^ 2 ∂tiltedMeasure M θ) ≤ 2 * v ^ 2 := by
  rw [integral_tilted hM hθ]
  have hp (y : Bool) : density M θ y * (densityScore (density M) θ v y) ^ 2 ≤
      2 * v ^ 2 * (baseScore M y) ^ 2 := by
    rw [densityScore_eq_formula hM hθ]
    have hk : 0 < density M θ y := by linarith [half_lt_density hM hθ y]
    have he : density M θ y * (v * baseScore M y / density M θ y) ^ 2 =
        v ^ 2 * (baseScore M y) ^ 2 / density M θ y := by field_simp
    rw [he]
    apply (div_le_iff₀ hk).mpr
    have h := mul_le_mul_of_nonneg_left (le_of_lt (half_lt_density hM hθ y))
      (show 0 ≤ 2 * v ^ 2 * (baseScore M y) ^ 2 by positivity)
    nlinarith
  calc
    _ ≤ ∫ y, 2 * v ^ 2 * (baseScore M y) ^ 2 ∂baseMeasure M :=
      integral_mono (integrable_base M _) (integrable_base M _) hp
    _ = 2 * v ^ 2 := by rw [integral_const_mul, integral_baseScore_sq hM, mul_one]

/-- At tau=1/4 the actual normalized Fisher quadratic form is bounded by the parameter metric. -/
theorem normalized_fisher_bound {M θ : ℝ} (hM : 1 ≤ M) (hθ : θ ∈ parameterInterval M) (v : ℝ) :
    2 * (1 / 4 : ℝ) * (∫ y, (densityScore (density M) θ v y) ^ 2 ∂tiltedMeasure M θ) ≤ v ^ 2 := by
  nlinarith [integral_score_sq_le hM hθ v]

/-- Exact unit second moment of the actual score at the interior parameter zero. -/
theorem integral_score_zero_sq {M : ℝ} (hM : 1 ≤ M) :
    (∫ y, (densityScore (density M) 0 1 y) ^ 2 ∂tiltedMeasure M 0) = 1 := by
  rw [tiltedMeasure_zero]
  simp_rw [densityScore_zero hM, one_mul]
  exact integral_baseScore_sq hM

/-- Exact fourth moment of the same actual score and actual probability. -/
theorem integral_score_zero_four {M : ℝ} (hM : 1 ≤ M) :
    (∫ y, (densityScore (density M) 0 1 y) ^ 4 ∂tiltedMeasure M 0) = M ^ 2 - 1 + M⁻¹ ^ 2 := by
  rw [tiltedMeasure_zero]
  simp_rw [densityScore_zero hM, one_mul]
  exact integral_baseScore_four hM

/-- Actual statistical variance is one; it is not a metric variance or a totalized shortcut. -/
theorem variance_score_zero {M : ℝ} (hM : 1 ≤ M) :
    ProbabilityTheory.variance (fun y => densityScore (density M) 0 1 y)
      (tiltedMeasure M 0) = 1 := by
  rw [variance_eq_integral (by fun_prop), integral_score hM (parameterInterval_open_zero hM).2]
  simp only [sub_zero]
  exact integral_score_zero_sq hM

/-- The concrete parameter M=4 violates the Gaussian fourth-moment bound at tau=1/4. -/
theorem fourth_moment_four :
    (∫ y, (densityScore (density 4) 0 1 y) ^ 4 ∂tiltedMeasure 4 0) = 241 / 16 ∧
    3 / (4 * (1 / 4 : ℝ) ^ 2) < ∫ y, (densityScore (density 4) 0 1 y) ^ 4 ∂tiltedMeasure 4 0 := by
  rw [integral_score_zero_four (by norm_num : (1 : ℝ) ≤ 4)]
  norm_num

/-- Fourth moments can exceed any prescribed real bound while the actual second moment stays one. -/
theorem exists_fourth_moment_gt (L : ℝ) : ∃ M : ℝ, 1 ≤ M ∧
    (∫ y, (densityScore (density M) 0 1 y) ^ 2 ∂tiltedMeasure M 0) = 1 ∧
    L < ∫ y, (densityScore (density M) 0 1 y) ^ 4 ∂tiltedMeasure M 0 := by
  let M := |L| + 2
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg L]
  refine ⟨M, hM, integral_score_zero_sq hM, ?_⟩
  rw [integral_score_zero_four hM]
  have hML : L + 1 < M := by dsimp [M]; linarith [le_abs_self L]
  nlinarith [sq_nonneg M⁻¹, mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ M by linarith)]

/-- The actual fourth moment tends to infinity along the family parameter. -/
theorem tendsto_fourth_moment :
    Tendsto (fun M : ℝ => ∫ y, (densityScore (density M) 0 1 y) ^ 4 ∂tiltedMeasure M 0)
      atTop atTop := by
  apply tendsto_atTop.2
  intro L
  filter_upwards [eventually_ge_atTop (max 1 (|L| + 2))] with M hM
  have h1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hL : |L| + 2 ≤ M := (le_max_right _ _).trans hM
  rw [integral_score_zero_four h1]
  nlinarith [le_abs_self L, sq_nonneg M⁻¹,
    mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ M by linarith)]

/-- Complete statistical counterexample: one smooth positive normalized density family on
an open interval has uniform Fisher control, while its actual score has unit variance
and arbitrarily large fourth moment at the interior parameter zero. -/
theorem score_moment_counterexample (L : ℝ) : ∃ M : ℝ, 1 ≤ M ∧
    IsOpen (parameterInterval M) ∧ 0 ∈ parameterInterval M ∧
    (∀ y, ContDiff ℝ (∞ : ℕ∞ω) (fun θ => density M θ y)) ∧
    (∀ θ ∈ parameterInterval M,
      (∀ y, 0 < density M θ y) ∧
      (∫ y, density M θ y ∂baseMeasure M) = 1 ∧
      IsProbabilityMeasure (tiltedMeasure M θ) ∧
      (∀ v : ℝ, 2 * (1 / 4 : ℝ) * (∫ y, (densityScore (density M) θ v y) ^ 2
        ∂tiltedMeasure M θ) ≤ v ^ 2)) ∧
    (∫ y, (densityScore (density M) 0 1 y) ^ 2 ∂tiltedMeasure M 0) = 1 ∧
    ProbabilityTheory.variance (fun y => densityScore (density M) 0 1 y)
      (tiltedMeasure M 0) = 1 ∧
    L < ∫ y, (densityScore (density M) 0 1 y) ^ 4 ∂tiltedMeasure M 0 := by
  obtain ⟨M, hM, h2, h4⟩ := exists_fourth_moment_gt L
  refine ⟨M, hM, (parameterInterval_open_zero hM).1, (parameterInterval_open_zero hM).2,
    contDiff_density M, ?_, h2, variance_score_zero hM, h4⟩
  intro θ hθ
  exact ⟨fun y => lt_trans (by norm_num) (half_lt_density hM hθ y),
    integral_density hM θ, isProbabilityMeasure_tilted hM hθ, normalized_fisher_bound hM hθ⟩

end MeasureTheory.TwoPointScore
