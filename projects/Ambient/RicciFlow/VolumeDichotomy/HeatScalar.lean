/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Scalar dissipation and almost staticity

Source: `VolumeDichotomy02.tex`, Appendix A, proof of `prop:radius`,
`eq:limits-moments` and the paragraph following `eq:limits-defect`.

Here `scalar t` is the conjugate-kernel expectation of scalar curvature and
`ricciSq t` is the expectation of the squared Ricci norm. The geometric
exhaustion argument giving the scalar dissipation inequality is an explicit
input; this file proves its scale-invariant consequences on the entire
Li–Wang almost-staticity window. It does not assert a curvature-radius theorem.
-/

noncomputable section
open MeasureTheory

namespace RicciFlow.VolumeDichotomy

/-- The probability-measure L¹--L² estimate, proved directly by integrating
`0 ≤ (|u| - E|u|)²`. This keeps the genuine second moment in the API. -/
theorem probability_integral_abs_le_sqrt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (u : X → ℝ) {V : ℝ}
    (hu : Integrable u μ) (hu2 : Integrable (fun x => (u x) ^ 2) μ)
    (hV : (∫ x, (u x) ^ 2 ∂μ) ≤ V) :
    (∫ x, |u x| ∂μ) ≤ Real.sqrt V := by
  let m := ∫ x, |u x| ∂μ
  have hint := integral_mono (hu.abs.const_mul (2 * m))
    (hu2.add (integrable_const (m ^ 2)))
    (fun x => show 2 * m * |u x| ≤ (u x) ^ 2 + m ^ 2 by
      nlinarith [sq_nonneg (|u x| - m), sq_abs (u x)])
  rw [integral_const_mul] at hint
  change 2 * m * m ≤ ∫ x, (u x) ^ 2 + m ^ 2 ∂μ at hint
  rw [integral_add hu2 (integrable_const (m ^ 2))] at hint
  simp only [integral_const, probReal_univ, one_smul] at hint
  have hsq : m ^ 2 ≤ V := by nlinarith
  have hVpos : 0 ≤ V := (sq_nonneg m).trans hsq
  have hsqrt := Real.sq_sqrt hVpos
  have hnonneg := Real.sqrt_nonneg V
  change m ≤ Real.sqrt V
  nlinarith

/-- Exact caloric mean and the scalar identity yield the centered coordinate
and its gradient defect bound. The functions are the actual selfsimilar
potential and scalar curvature on one heat-kernel probability space.

The second moment is centered at the pole value. Its estimate yields the L¹ defect bound. -/
theorem heat_coordinate_mean_and_defect {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F scalar : X → ℝ)
    {f B s S₀ : ℝ} (hf : 0 < f) (hB : 0 ≤ B) (hs : -B ≤ s) (hs0 : s ≤ 0)
    (hF : Integrable F μ) (hS : Integrable scalar μ)
    (hSpos : ∀ x, 0 ≤ scalar x)
    (hmean : (∫ x, F x + 2 * s ∂μ) = f)
    (hu2 : Integrable (fun x => (F x + 2 * s - f) ^ 2) μ)
    (hvar : (∫ x, (F x + 2 * s - f) ^ 2 ∂μ) ≤ 2 * B * (f + 2 * B))
    (hscalar : (∫ x, scalar x ∂μ) ≤ S₀) :
    (∫ x, (F x + 2 * s - f) / Real.sqrt f ∂μ) = 0 ∧
      (∫ x, |(F x - (1 - s) ^ 2 * scalar x) / f - 1| ∂μ) ≤
        (Real.sqrt (2 * B * (f + 2 * B)) + 2 * B + (1 + B) ^ 2 * S₀) / f := by
  have hu : Integrable (fun x => F x + 2 * s - f) μ :=
    (hF.add (integrable_const (2 * s))).sub (integrable_const f)
  have hmean0 : (∫ x, F x + 2 * s - f ∂μ) = 0 := by
    rw [integral_sub (f := fun x => F x + 2 * s)
      (hF.add (integrable_const (2 * s))) (integrable_const f)]
    simp [hmean]
  refine ⟨by rw [integral_div, hmean0, zero_div], ?_⟩
  have habs := probability_integral_abs_le_sqrt μ _ hu hu2 hvar
  have hSi : 0 ≤ ∫ x, scalar x ∂μ := integral_nonneg hSpos
  have hq : (1 - s) ^ 2 ≤ (1 + B) ^ 2 := by nlinarith
  have habss : |s| ≤ B := (abs_le.mpr ⟨hs, by linarith⟩)
  have hpoint : ∀ x,
      |(F x - (1 - s) ^ 2 * scalar x) / f - 1| ≤
        (|F x + 2 * s - f| + 2 * B + (1 - s) ^ 2 * scalar x) / f := by
    intro x
    have heq : (F x - (1 - s) ^ 2 * scalar x) / f - 1 =
        (F x + 2 * s - f - 2 * s - (1 - s) ^ 2 * scalar x) / f := by
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos hf]
    apply div_le_div_of_nonneg_right _ hf.le
    have hneg := neg_abs_le (F x + 2 * s - f)
    have hpos := le_abs_self (F x + 2 * s - f)
    have hmul : 0 ≤ (1 - s) ^ 2 * scalar x := mul_nonneg (sq_nonneg _) (hSpos x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hleft : Integrable (fun x => |(F x - (1 - s) ^ 2 * scalar x) / f - 1|) μ :=
    (((hF.sub (hS.const_mul ((1 - s) ^ 2))).div_const f).sub (integrable_const 1)).abs
  have hright : Integrable (fun x =>
      (|F x + 2 * s - f| + 2 * B + (1 - s) ^ 2 * scalar x) / f) μ :=
    ((hu.abs.add (integrable_const (2 * B))).add (hS.const_mul ((1 - s) ^ 2))).div_const f
  have hbound := integral_mono hleft hright hpoint
  rw [integral_div, integral_add (f := fun x => |F x + 2 * s - f| + 2 * B)
    (hu.abs.add (integrable_const (2 * B)))
    (hS.const_mul ((1 - s) ^ 2)),
    integral_add (f := fun x => |F x + 2 * s - f|) hu.abs (integrable_const (2 * B)),
    integral_const_mul ((1 - s) ^ 2)] at hbound
  simp only [integral_const, probReal_univ, one_smul] at hbound
  apply hbound.trans
  apply (div_le_div_iff_of_pos_right hf).2
  have hterm : (1 - s) ^ 2 * (∫ x, scalar x ∂μ) ≤ (1 + B) ^ 2 * S₀ :=
    (mul_le_mul_of_nonneg_right hq hSi).trans
      (mul_le_mul_of_nonneg_left hscalar (sq_nonneg _))
  linarith

/-- At any fixed time depth, the explicit defect envelope is uniformly small
for large pole potential, provided the pole scalar curvature is at most one.
The threshold is constructed from the variance and scalar terms. -/
theorem heat_defect_envelope_eventually_small {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ f₀ : ℝ, 0 < f₀ ∧ ∀ f ≥ f₀, ∀ S₀ ≤ (1 : ℝ),
      (Real.sqrt (2 * B * (f + 2 * B)) + 2 * B + (1 + B) ^ 2 * S₀) / f ≤ δ := by
  let D := 2 * B + (1 + B) ^ 2
  let f₀ := max 1 (max (2 * B) (max (16 * B / δ ^ 2) (2 * D / δ)))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨f₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro f hlarge S₀ hS₀
  have hf1 : 1 ≤ f := (le_max_left _ _).trans hlarge
  have hf : 0 < f := lt_of_lt_of_le zero_lt_one hf1
  have hBf : 2 * B ≤ f := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hlarge
  have hscale : 16 * B / δ ^ 2 ≤ f :=
    (le_trans (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans hlarge
  have hDf : 2 * D / δ ≤ f :=
    (le_trans (le_max_right _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans hlarge
  have hscale' : 16 * B ≤ f * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ)).1 hscale
  have hDf' : 2 * D ≤ f * δ := (div_le_iff₀ hδ).1 hDf
  have hvariance : 2 * B * (f + 2 * B) ≤ (δ * f / 2) ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hBf (show 0 ≤ 2 * B by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hscale' hf.le
    nlinarith
  have hV : 0 ≤ 2 * B * (f + 2 * B) := by positivity
  have hsqrt : Real.sqrt (2 * B * (f + 2 * B)) ≤ δ * f / 2 := by
    nlinarith [Real.sq_sqrt hV, Real.sqrt_nonneg (2 * B * (f + 2 * B)),
      mul_pos hδ hf]
  have hscalar : 2 * B + (1 + B) ^ 2 * S₀ ≤ D := by
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_left hS₀ (sq_nonneg (1 + B))]
  apply (div_le_iff₀ hf).2
  linarith

/-- The actual heat-coordinate gradient defect is small after averaging over
the Li–Wang window, uniformly for large pole potential at each fixed scale.
All spatial measures are probability measures; the hypotheses are exact
caloric means, centered second moments, and scalar moments. Time integrability
is explicit and no small-defect assumption occurs. -/
theorem heat_coordinate_time_average_eventually_small
    {X : Type*} [MeasurableSpace X] {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hεone : ε ≤ 1) :
    ∃ f₀ : ℝ, 0 < f₀ ∧ ∀ f ≥ f₀, ∀ S₀ ≤ (1 : ℝ),
      ∀ (μ : ℝ → Measure X) (F scalar : ℝ → X → ℝ),
      (∀ s, IsProbabilityMeasure (μ s)) →
      (∀ s ∈ Set.Icc (-(r ^ 2) / ε) (-ε * r ^ 2), Integrable (F s) (μ s)) →
      (∀ s ∈ Set.Icc (-(r ^ 2) / ε) (-ε * r ^ 2), Integrable (scalar s) (μ s)) →
      (∀ s ∈ Set.Icc (-(r ^ 2) / ε) (-ε * r ^ 2), ∀ x, 0 ≤ scalar s x) →
      (∀ s ∈ Set.Icc (-(r ^ 2) / ε) (-ε * r ^ 2),
        (∫ x, F s x + 2 * s ∂μ s) = f) →
      (∀ s ∈ Set.Icc (-(r ^ 2) / ε) (-ε * r ^ 2),
        Integrable (fun x => (F s x + 2 * s - f) ^ 2) (μ s)) →
      (∀ s ∈ Set.Icc (-(r ^ 2) / ε) (-ε * r ^ 2),
        (∫ x, (F s x + 2 * s - f) ^ 2 ∂μ s) ≤ 2 * |s| * (f + 2 * |s|)) →
      (∀ s ∈ Set.Icc (-(r ^ 2) / ε) (-ε * r ^ 2),
        (∫ x, scalar s x ∂μ s) ≤ S₀) →
      IntervalIntegrable
        (fun s => ∫ x, |(F s x - (1 - s) ^ 2 * scalar s x) / f - 1| ∂μ s)
        volume (-(r ^ 2) / ε) (-ε * r ^ 2) →
      (∫ s in (-(r ^ 2) / ε)..(-ε * r ^ 2),
        (∫ x, |(F s x - (1 - s) ^ 2 * scalar s x) / f - 1| ∂μ s)) / r ^ 2 ≤ ε := by
  let B := r ^ 2 / ε
  have hB : 0 ≤ B := div_nonneg (sq_nonneg r) hε.le
  obtain ⟨f₀, hf₀, hlarge⟩ := heat_defect_envelope_eventually_small hB (sq_pos_of_pos hε)
  refine ⟨f₀, hf₀, ?_⟩
  intro f hff S₀ hS₀ μ F scalar hμ hF hS hSpos hmean hu2 hvar hscalar htime
  have hf : 0 < f := hf₀.trans_le hff
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hab : -(r ^ 2) / ε ≤ -ε * r ^ 2 := by
    apply (div_le_iff₀ hε).2
    have hepsq : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hepsq)]
  have hpoint : ∀ s ∈ Set.Icc (-(r ^ 2) / ε) (-ε * r ^ 2),
      (∫ x, |(F s x - (1 - s) ^ 2 * scalar s x) / f - 1| ∂μ s) ≤ ε ^ 2 := by
    intro s hs
    have : IsProbabilityMeasure (μ s) := hμ s
    have hs0 : s ≤ 0 := hs.2.trans (by nlinarith [mul_pos hε hr2])
    have hsB : -B ≤ s := by simpa only [B, neg_div] using hs.1
    have hsabs : |s| ≤ B := abs_le.mpr ⟨hsB, hs0.trans hB⟩
    have hvarB : (∫ x, (F s x + 2 * s - f) ^ 2 ∂μ s) ≤ 2 * B * (f + 2 * B) := by
      apply (hvar s hs).trans
      nlinarith [mul_nonneg (sub_nonneg.mpr hsabs)
        (show 0 ≤ f + 2 * B + 2 * |s| by positivity)]
    exact (heat_coordinate_mean_and_defect (μ s) (F s) (scalar s) hf hB hsB hs0
      (hF s hs) (hS s hs) (hSpos s hs) (hmean s hs) (hu2 s hs) hvarB
      (hscalar s hs)).2.trans (hlarge f hff S₀ hS₀)
  have hint := intervalIntegral.integral_mono_on hab htime
    (intervalIntegrable_const (c := ε ^ 2)) hpoint
  rw [intervalIntegral.integral_const] at hint
  simp only [smul_eq_mul] at hint
  apply (div_le_iff₀ hr2).2
  have hcalc : (-ε * r ^ 2 - (-(r ^ 2) / ε)) * ε ^ 2 ≤ ε * r ^ 2 := by
    field_simp
    nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg r)]
  exact hint.trans hcalc

/-- Scalar dissipation bounds Ricci energy on every smaller past-time window.
The scalar expectation at the initial time is retained, rather than silently
replacing the moment inequality by an energy-bound hypothesis. -/
theorem ricci_energy_subwindow_le (ricciSq : ℝ → ℝ) {a b scalarAtA scalarAtPole : ℝ}
    (hab : a ≤ b) (hb : b ≤ 0)
    (hRic : ∀ t ∈ Set.Icc a 0, 0 ≤ ricciSq t)
    (hi : IntervalIntegrable ricciSq volume a 0)
    (hscalar : 0 ≤ scalarAtA)
    (hmoment : scalarAtA + 2 * (∫ t in a..0, ricciSq t) ≤ scalarAtPole) :
    (∫ t in a..b, ricciSq t) ≤ scalarAtPole / 2 := by
  have hmono : (∫ t in a..b, ricciSq t) ≤ ∫ t in a..0, ricciSq t := by
    apply intervalIntegral.integral_mono_interval (le_refl a) hab hb _ hi
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun t ht => hRic t ⟨ht.1.le, ht.2⟩)
  linarith

/-- The same dissipation inequality bounds the scalar expectation at each past
time, because Ricci energy is nonnegative. -/
theorem scalar_expectation_le_pole (scalar ricciSq : ℝ → ℝ) {S s : ℝ}
    (hs : s ≤ 0) (hRic : ∀ t ∈ Set.Icc s 0, 0 ≤ ricciSq t)
    (hmoment : scalar s + 2 * (∫ t in s..0, ricciSq t) ≤ S) : scalar s ≤ S := by
  have henergy := intervalIntegral.integral_nonneg (μ := volume) hs hRic
  linarith

/-- The two quantitative almost-staticity estimates used in Appendix A.
The smallness condition is solely the scalar-scale condition `r² S ≤ ε`;
the energy and scalar estimates are derived from the scalar evolution moment
inequality, including their constants and the correct time window. -/
theorem scalar_moments_almost_static (scalar ricciSq : ℝ → ℝ) {S r ε : ℝ}
    (hε : 0 < ε) (hεone : ε ≤ 1)
    (hRic : ∀ t ≤ 0, 0 ≤ ricciSq t)
    (hscalar : ∀ t < 0, 0 ≤ scalar t)
    (hi : IntervalIntegrable ricciSq volume (-(r ^ 2) / ε) 0)
    (hmoment : ∀ s < 0,
      scalar s + 2 * (∫ t in s..0, ricciSq t) ≤ S)
    (hsmall : r ^ 2 * S ≤ ε) (hr : r ≠ 0) :
    (r ^ 2 * (∫ t in (-(r ^ 2) / ε)..(-ε * r ^ 2), ricciSq t) ≤ ε / 2) ∧
      (∀ s ∈ Set.Icc (-(r ^ 2) / ε) (-ε * r ^ 2), r ^ 2 * scalar s ≤ ε) := by
  have hrpos : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have ha : -(r ^ 2) / ε < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hrpos) hε
  have hb : -ε * r ^ 2 < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hε) hrpos
  have hab : -(r ^ 2) / ε ≤ -ε * r ^ 2 := by
    apply (div_le_iff₀ hε).2
    have hepsq : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hepsq)]
  have henergy := ricci_energy_subwindow_le ricciSq hab hb.le
    (fun t ht => hRic t ht.2) hi (hscalar _ ha) (hmoment _ ha)
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left henergy hrpos.le
    nlinarith
  · intro s hs
    have hsneg : s < 0 := lt_of_le_of_lt hs.2 hb
    have hbound := scalar_expectation_le_pole scalar ricciSq hsneg.le
      (fun t ht => hRic t ht.2) (hmoment s hsneg)
    exact (mul_le_mul_of_nonneg_left hbound hrpos.le).trans hsmall

end RicciFlow.VolumeDichotomy
