import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.CompactlySupported

/-! First-order cutoff weights for localizing divergence measures to a zero-energy set. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.CutoffProfile

/-- The descending cutoff at a positive energy scale. -/
def scaled (ε a : ℝ) : ℝ := value (a / ε)

/-- The positive slope magnitude of the descending cutoff at scale ε. -/
def slope (ε a : ℝ) : ℝ := -(deriv value (a / ε) / ε)

theorem scaled_contDiff (ε : ℝ) : ContDiff ℝ ∞ (scaled ε) :=
  contDiff.comp (contDiff_id.div_const ε)

theorem deriv_scaled (ε a : ℝ) : deriv (scaled ε) a = -slope ε a := by
  have hh := ((contDiff.differentiable (by simp) (a / ε)).hasDerivAt.comp a
    ((hasDerivAt_id a).div_const ε)).deriv
  change deriv (fun t => value (t / ε)) a = -slope ε a
  simpa only [slope, neg_neg, Function.comp_def, id_eq, one_div, div_eq_mul_inv, one_mul] using hh

theorem slope_continuous (ε : ℝ) : Continuous (slope ε) := by
  have hc := (contDiff.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).continuous_deriv (by decide)
  exact ((hc.comp (continuous_id.div_const ε)).div_const ε).neg

theorem slope_nonneg {ε : ℝ} (hε : 0 < ε) (a : ℝ) : 0 ≤ slope ε a :=
  neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (deriv_nonpos _) hε.le)

theorem energy_mul_slope_le {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) :
    a * slope ε a ≤ 2 * derivBound := by
  by_cases hb : 2 ≤ a / ε
  · simp only [slope, deriv_zero_of_ge hb, zero_div, neg_zero, mul_zero]
    exact mul_nonneg (by norm_num) derivBound_nonneg
  have hsmall := (div_lt_iff₀ hε).mp (lt_of_not_ge hb)
  have h := abs_deriv_le_derivBound (a / ε)
  rw [abs_of_nonpos (deriv_nonpos _)] at h
  rw [slope, ← neg_div, ← mul_div_assoc, div_le_iff₀ hε]
  have hbnd := mul_le_mul_of_nonneg_right hsmall.le derivBound_nonneg
  exact (mul_le_mul_of_nonneg_left h ha).trans (by linarith only [hbnd])

/-- As the scales shrink, a times the slope tends to zero in every compact
weighted integral, including when the zero set has positive measure. -/
theorem tendsto_integral_energy_mul_slope_zero
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {a φ : X → ℝ}
    (ha : Continuous a) (ha0 : ∀ x, 0 ≤ a x) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {ε : ℕ → ℝ} (hε : ∀ i, 0 < ε i) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, φ x * (a x * slope (ε i) (a x)) ∂μ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun i => ∫ x, φ x * (a x * slope (ε i) (a x)) ∂μ) atTop
      (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => |φ x| * (2 * derivBound))
    · exact Eventually.of_forall fun i =>
        (hφ.mul (ha.mul ((slope_continuous _).comp ha))).aestronglyMeasurable
    · refine Eventually.of_forall fun i => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (ha0 x) (slope_nonneg (hε i) _))]
      exact mul_le_mul_of_nonneg_left (energy_mul_slope_le (hε i) (ha0 x)) (abs_nonneg _)
    · exact (hφ.integrable_of_hasCompactSupport hc).abs.mul_const _
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : a x = 0
      · simp [hx]
      · have hp : 0 < a x := lt_of_le_of_ne (ha0 x) (Ne.symm hx)
        apply tendsto_const_nhds.congr'
        filter_upwards [hε0.eventually_lt_const (half_pos hp)] with i hi
        have hh : 2 ≤ a x / ε i := (le_div_iff₀ (hε i)).mpr (by linarith only [hi])
        simp only [slope, deriv_zero_of_ge hh, zero_div, neg_zero, mul_zero]
  simpa only [integral_zero] using hlim

end DifferentialGeometry.Analysis.CutoffProfile
