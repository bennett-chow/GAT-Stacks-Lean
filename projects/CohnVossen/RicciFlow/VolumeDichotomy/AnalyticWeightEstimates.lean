/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! # Scalar multiplier calculus for the volume weight

Source: `VolumeDichotomy02.tex`, §3 (`lem:tail`) and §4, the paragraph
following `eq:signed-switch`. These are real-variable estimates; they do
not assert the remaining geometric tail or signed pairing estimate.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

/-- An explicit potential threshold putting the whole §3 scalar range
inside any prescribed scalar-to-potential cutoff. -/
theorem scalar_ratio_le_of_sqrt_range {S f ρ : ℝ} (hρ : 0 < ρ)
    (hf : max 1 (32 / ρ ^ 2) ≤ f) (hS : S ≤ 2 * Real.sqrt (1 + f)) :
    S / f ≤ ρ := by
  have hf1 : 1 ≤ f := (le_max_left _ _).trans hf
  have hfpos : 0 < f := by linarith
  have hcut : 32 ≤ ρ ^ 2 * f := by
    have hh := (le_max_right 1 (32 / ρ ^ 2)).trans hf
    simpa only [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hρ)).mp hh
  have hroot := Real.sq_sqrt (show 0 ≤ 1 + f by linarith)
  have hroot0 := Real.sqrt_nonneg (1 + f)
  have hprod := mul_nonneg (show 0 ≤ ρ ^ 2 * f - 32 by linarith) hfpos.le
  have hlarge : 2 * Real.sqrt (1 + f) ≤ ρ * f := by
    nlinarith [mul_pos hρ hfpos]
  exact (div_le_iff₀ hfpos).mpr (hS.trans hlarge)

/-- Filter form of the same range estimate, usable for any family of points. -/
theorem scalar_ratio_tendsto_zero_of_sqrt_range {X : Type*} {l : Filter X}
    {S f : X → ℝ} (hf : Tendsto f l atTop)
    (hS0 : ∀ᶠ x in l, 0 ≤ S x)
    (hS : ∀ᶠ x in l, S x ≤ 2 * Real.sqrt (1 + f x)) :
    Tendsto (fun x => S x / f x) l (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hf.eventually_ge_atTop 1, hS0] with x hx hzero
    exact ha.trans_le (div_nonneg hzero (by linarith))
  · intro b hb
    filter_upwards [hf.eventually_ge_atTop (max 1 (32 / (b / 2) ^ 2)), hS] with x hx hs
    exact (scalar_ratio_le_of_sqrt_range (by linarith : 0 < b / 2) hx hs).trans_lt
      (by linarith)

/-- Positive primitive construction of a scalar weight from its smooth
logarithmic derivative. The normalization is `h(0)=1`. -/
def scalarPrimitiveWeight (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-(∫ t in (0 : ℝ)..s, q t))

theorem scalarPrimitiveWeight_pos (q : ℝ → ℝ) (s : ℝ) :
    0 < scalarPrimitiveWeight q s := Real.exp_pos _

@[simp] theorem scalarPrimitiveWeight_zero (q : ℝ → ℝ) :
    scalarPrimitiveWeight q 0 = 1 := by simp [scalarPrimitiveWeight]

theorem hasDerivAt_scalarPrimitiveWeight {q : ℝ → ℝ} (hq : Continuous q) (s : ℝ) :
    HasDerivAt (scalarPrimitiveWeight q) (-q s * scalarPrimitiveWeight q s) s := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hq.intervalIntegrable 0 s) hq.aestronglyMeasurable.stronglyMeasurableAtFilter
    hq.continuousAt
  change HasDerivAt (fun x => Real.exp (-(∫ t in (0 : ℝ)..x, q t)))
    (-q s * Real.exp (-(∫ t in (0 : ℝ)..s, q t))) s
  simpa only [Pi.neg_apply, neg_mul, mul_comm] using hd.neg.exp

/-- Differentiating the logarithmic-slope ODE gives the exact second
 derivative, without assuming any second derivative formula as input. -/
theorem scalar_multiplier_second_derivative {h m : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (hh : DifferentiableAt ℝ h s) (hm : DifferentiableAt ℝ m s)
    (hODE : ∀ᶠ t in 𝓝 s, deriv h t = -m t * h t / t) :
    deriv (deriv h) s = ((m s * (m s + 1) - s * deriv m s) * h s) / s ^ 2 := by
  have heq := Filter.EventuallyEq.eq_of_nhds hODE
  have hd := ((hm.hasDerivAt.neg.mul hh.hasDerivAt).div (hasDerivAt_id s) hs.ne')
  have hd' := hd.congr_of_eventuallyEq hODE
  rw [hd'.deriv, heq]
  simp only [Pi.neg_apply, Pi.mul_apply, id_eq]
  field_simp
  ring

/-- The precise first and positive-second derivative estimates used after
`eq:signed-switch`. Nonnegative derivative of the slope supplies the
favorable sign in the second derivative. -/
theorem scalar_multiplier_derivative_bounds {h m : ℝ → ℝ} {s p : ℝ}
    (hs : 0 < s) (hhpos : 0 < h s)
    (hh : DifferentiableAt ℝ h s) (hm : DifferentiableAt ℝ m s)
    (hODE : ∀ᶠ t in 𝓝 s, deriv h t = -m t * h t / t)
    (hm0 : 0 ≤ m s) (hmp : m s ≤ p) (hmd : 0 ≤ deriv m s) :
    |deriv h s| ≤ p * h s / s ∧
      max (deriv (deriv h) s) 0 ≤ (1 + p) * |deriv h s| / s := by
  have heq := Filter.EventuallyEq.eq_of_nhds hODE
  have habs : |deriv h s| = m s * h s / s := by
    rw [heq, neg_mul, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  constructor
  · rw [habs]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmp hhpos.le) hs.le
  · rw [max_le_iff]
    constructor
    · rw [scalar_multiplier_second_derivative hs hh hm hODE, habs]
      apply (div_le_iff₀ (sq_pos_of_pos hs)).2
      have hpos := mul_nonneg (mul_nonneg hm0 hhpos.le) (sub_nonneg.mpr hmp)
      have hpos' := mul_nonneg (mul_nonneg hs.le hmd) hhpos.le
      field_simp
      nlinarith
    · have hp0 : 0 ≤ p := hm0.trans hmp
      positivity

/-- Smooth logarithmic derivative gives a smooth positive primitive. -/
theorem contDiff_scalarPrimitiveWeight {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (scalarPrimitiveWeight q) := by
  have hd (s : ℝ) := intervalIntegral.integral_hasDerivAt_right
    (hq.continuous.intervalIntegrable 0 s)
    hq.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuous.continuousAt
  have hi : ContDiff ℝ ∞ (fun s => ∫ t in (0 : ℝ)..s, q t) := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun s => (hd s).differentiableAt, ?_⟩
    convert hq using 1
    exact funext (fun s => (hd s).deriv)
  exact hi.neg.exp

/-- The quotient of a smooth slope which vanishes below two is smooth,
including at the apparent singularity at zero. -/
theorem contDiff_scalar_log_slope {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m)
    (hzero : ∀ s ≤ 2, m s = 0) : ContDiff ℝ ∞ (fun s => m s / s) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s = 0
  · subst s
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 2 by norm_num)] with t ht
    simp [hzero t ht.le]
  · exact hm.contDiffAt.div contDiffAt_id hs

/-- Construction of the manuscript's positive smooth multiplier from the
specified smooth slope. The defining ODE is proved, not supplied. -/
theorem exists_smooth_scalar_multiplier {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m)
    (hzero : ∀ s ≤ 2, m s = 0) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ s, 0 < h s) ∧
      (∀ s ≤ 2, h s = 1) ∧ (∀ s, deriv h s = -m s * h s / s) := by
  let q := fun s => m s / s
  have hq : ContDiff ℝ ∞ q := contDiff_scalar_log_slope hm hzero
  refine ⟨scalarPrimitiveWeight q, contDiff_scalarPrimitiveWeight hq,
    scalarPrimitiveWeight_pos q, ?_, ?_⟩
  · intro s hs
    have hz : (∫ t in (0 : ℝ)..s, q t) = 0 := by
      calc
        _ = ∫ t in (0 : ℝ)..s, (0 : ℝ) := intervalIntegral.integral_congr (by
          intro t ht
          have htle : t ≤ 2 := ht.2.trans (max_le (by norm_num) hs)
          simp [q, hzero t htle])
        _ = 0 := intervalIntegral.integral_zero
    simp [scalarPrimitiveWeight, hz]
  · intro s
    convert (hasDerivAt_scalarPrimitiveWeight hq.continuous s).deriv using 1
    dsimp [q]
    ring

/-- Once the slope is constant above three, the constructed multiplier is
exactly a positive constant times `S^(-p)` on the entire upper band. -/
theorem scalarPrimitiveWeight_eq_power_on_tail {m : ℝ → ℝ} {p : ℝ}
    (hm : ContDiff ℝ ∞ m) (hzero : ∀ s ≤ 2, m s = 0)
    (htail : ∀ s ≥ 3, m s = p) {s : ℝ} (hs : 3 ≤ s) :
    scalarPrimitiveWeight (fun t => m t / t) s =
      (scalarPrimitiveWeight (fun t => m t / t) 3 * (3 : ℝ) ^ p) * s ^ (-p) := by
  have hspos : 0 < s := by linarith
  let q := fun t => m t / t
  have hq := (contDiff_scalar_log_slope hm hzero).continuous
  have hi : (∫ t in (3 : ℝ)..s, q t) = p * Real.log (s / 3) := by
    calc
      _ = ∫ t in (3 : ℝ)..s, p * t⁻¹ := intervalIntegral.integral_congr (by
        intro t ht
        rw [uIcc_of_le hs] at ht
        simp [q, htail t ht.1, div_eq_mul_inv])
      _ = p * ∫ t in (3 : ℝ)..s, t⁻¹ := intervalIntegral.integral_const_mul _ _
      _ = _ := by rw [integral_inv_of_pos (by norm_num) hspos]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable (μ := volume) 0 3) (hq.intervalIntegrable (μ := volume) 3 s)
  change Real.exp (-(∫ t in (0 : ℝ)..s, q t)) = _
  rw [← hsplit, hi]
  rw [Real.log_div hspos.ne' (by norm_num),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Real.rpow_def_of_pos hspos]
  dsimp only [scalarPrimitiveWeight]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Construct the entire scalar multiplier used in §§3–4, including its
normalization, exact power tail and differentiated bounds. -/
theorem exists_power_scalar_multiplier {p : ℝ} (hp : 0 ≤ p) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ s, 0 < h s) ∧
      (∀ s ≤ 2, h s = 1) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ s ≥ 3, h s = C * s ^ (-p)) ∧
      (∀ s > 0, |deriv h s| ≤ p * h s / s ∧
        max (deriv (deriv h) s) 0 ≤ (1 + p) * |deriv h s| / s) ∧
      (∀ s > 3, deriv h s = -p * h s / s ∧
        deriv (deriv h) s = p * (p + 1) * h s / s ^ 2) := by
  let m := fun s => p * Real.smoothTransition (s - 2)
  have hm : ContDiff ℝ ∞ m := contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hmzero : ∀ s ≤ 2, m s = 0 := by
    intro s hs
    dsimp [m]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have hmtail : ∀ s ≥ 3, m s = p := by
    intro s hs
    dsimp [m]
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hmbounds (s : ℝ) : 0 ≤ m s ∧ m s ≤ p := by
    constructor
    · exact mul_nonneg hp (Real.smoothTransition.nonneg _)
    · exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hp).trans_eq
        (mul_one p)
  have hmmono : Monotone m := by
    intro s t hst
    exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) hp
  let q := fun s => m s / s
  let h := scalarPrimitiveWeight q
  have hq : ContDiff ℝ ∞ q := contDiff_scalar_log_slope hm hmzero
  have hh : ContDiff ℝ ∞ h := contDiff_scalarPrimitiveWeight hq
  have hODE (s : ℝ) : deriv h s = -m s * h s / s := by
    convert (hasDerivAt_scalarPrimitiveWeight hq.continuous s).deriv using 1
    dsimp [q, h]
    ring
  refine ⟨h, hh, scalarPrimitiveWeight_pos q, ?_, ?_, ?_, ?_⟩
  · intro s hs
    -- Use the defining integral, so no uniqueness assumption enters.
    have hz : (∫ t in (0 : ℝ)..s, q t) = 0 := by
      calc
        _ = ∫ t in (0 : ℝ)..s, (0 : ℝ) := intervalIntegral.integral_congr (by
          intro t ht
          simp [q, hmzero t (ht.2.trans (max_le (by norm_num) hs))])
        _ = 0 := intervalIntegral.integral_zero
    simp [h, scalarPrimitiveWeight, hz]
  · refine ⟨h 3 * (3 : ℝ) ^ p, mul_pos (scalarPrimitiveWeight_pos q 3)
      (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
    intro s hs
    exact scalarPrimitiveWeight_eq_power_on_tail hm hmzero hmtail hs
  · intro s hs
    apply scalar_multiplier_derivative_bounds hs (scalarPrimitiveWeight_pos q s)
      (hh.differentiable (by simp) s) (hm.differentiable (by simp) s)
      (Filter.Eventually.of_forall hODE) (hmbounds s).1 (hmbounds s).2
    exact hmmono.deriv_nonneg
  · intro s hs
    have hspos : 0 < s := by linarith
    have heq : m =ᶠ[𝓝 s] fun _ => p := by
      filter_upwards [lt_mem_nhds hs] with t ht
      exact hmtail t ht.le
    have hmd : deriv m s = 0 := by
      simpa only [deriv_const] using heq.deriv.eq_of_nhds
    constructor
    · rw [hODE s, hmtail s hs.le]
    · rw [scalar_multiplier_second_derivative hspos (hh.differentiable (by simp) s)
        (hm.differentiable (by simp) s) (Filter.Eventually.of_forall hODE),
        hmtail s hs.le, hmd]
      ring

end RicciFlow.VolumeDichotomy
