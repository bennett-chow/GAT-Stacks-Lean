/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.WeightedIntegral
import HarmonicMaps.Analysis.Calculus.SmoothTruncatedLinear
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Absolute continuity and derivatives of truncated radial integrals

This calculus is used with actual metric volume restricted to a compact normal
ball. The potential need only be measurable and bounded there.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal
namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Multiplying a truncated radial integral by any real power gives absolute
continuity on every compact interval with positive endpoints. -/
theorem absolutelyContinuousOnInterval_rpow_mul_integral_truncatedLinear
    {e q : α → ℝ} (he : Integrable e μ) (hq : AEStronglyMeasurable q μ)
    {Q : ℝ} (hqbound : ∀ᵐ x ∂μ, ‖q x‖ ≤ Q)
    (β : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AbsolutelyContinuousOnInterval
      (fun r : ℝ => r ^ β * ∫ x, e x * max (1 - 2 * (q x / r ^ 2)) 0 ∂μ) a b := by
  have hpos : ∀ r ∈ uIcc a b, 0 < r := by
    intro r hr
    exact (lt_min ha hb).trans_le hr.1
  have hi : ContDiffOn ℝ 1 (fun r : ℝ => (r ^ 2)⁻¹) (uIcc a b) :=
    (contDiffOn_id.pow 2).inv fun r hr => pow_ne_zero 2 (hpos r hr).ne'
  have hp : ContDiffOn ℝ 1 (fun r : ℝ => r ^ β) (uIcc a b) :=
    contDiffOn_id.rpow_const_of_ne fun r hr => (hpos r hr).ne'
  have hL := lipschitzWith_integral_mul_comp_smul he hq hqbound
    Real.lipschitzWith_truncatedLinear
  have hA := hL.comp_absolutelyContinuousOnInterval hi.absolutelyContinuousOnInterval
  convert hp.absolutelyContinuousOnInterval.mul hA using 1
  ext r
  simp only [Pi.mul_apply, Function.comp_apply, div_eq_mul_inv, mul_comm]

private theorem hasDerivAt_inv_sq {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-2 / r ^ 3) r := by
  convert ((hasDerivAt_id r).pow 2).inv (pow_ne_zero 2 hr) using 1
  · ext s
    simp
  · simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp

/-- At a radius whose corner level is null, differentiation of the truncated
radial integral is justified by its Lipschitz profile. -/
theorem hasDerivAt_rpow_mul_integral_truncatedLinear
    {e q : α → ℝ} (he : Integrable e μ) (hq : AEStronglyMeasurable q μ)
    {Q : ℝ} (hqbound : ∀ᵐ x ∂μ, ‖q x‖ ≤ Q)
    (β : ℝ) {r : ℝ} (hr : 0 < r)
    (hlevel : μ {x | q x = r ^ 2 / 2} = 0) :
    HasDerivAt
      (fun s : ℝ => s ^ β * ∫ x, e x * max (1 - 2 * (q x / s ^ 2)) 0 ∂μ)
      (β * r ^ (β - 1) * (∫ x, e x * max (1 - 2 * (q x / r ^ 2)) 0 ∂μ) +
        r ^ β * (4 / r ^ 3) * ∫ x in {x | q x < r ^ 2 / 2}, e x * q x ∂μ) r := by
  classical
  let D : α → ℝ := fun x => if (r ^ 2)⁻¹ * q x < 1 / 2 then -2 else 0
  have hDm : AEStronglyMeasurable D μ := by
    have hm : Measurable (fun t : ℝ => if t < 1 / 2 then (-2 : ℝ) else 0) :=
      measurable_const.ite measurableSet_Iio measurable_const
    exact (hm.comp_aemeasurable (hq.aemeasurable.const_mul _)).aestronglyMeasurable
  have hn : ∀ᵐ x ∂μ, q x ≠ r ^ 2 / 2 := by
    simpa only [ae_iff, not_not] using hlevel
  have hd : ∀ᵐ x ∂μ,
      HasDerivAt (fun t : ℝ => max (1 - 2 * t) 0) (D x) ((r ^ 2)⁻¹ * q x) := by
    filter_upwards [hn] with x hx
    apply Real.hasDerivAt_truncatedLinear
    intro hh
    apply hx
    field_simp at hh
    nlinarith
  have hI := hasDerivAt_integral_mul_comp_smul_of_lipschitz
    he hq hqbound Real.lipschitzWith_truncatedLinear hDm ((r ^ 2)⁻¹) hd
  have hcomp := hI.comp r (hasDerivAt_inv_sq hr.ne')
  have hprod := (Real.hasDerivAt_rpow_const (p := β) (Or.inl hr.ne')).mul hcomp
  have hset : NullMeasurableSet {x | q x < r ^ 2 / 2} μ :=
    nullMeasurableSet_lt hq.aemeasurable aemeasurable_const
  have hInt : (∫ x, e x * D x * q x ∂μ) =
      -2 * ∫ x in {x | q x < r ^ 2 / 2}, e x * q x ∂μ := by
    have heq : (fun x => e x * D x * q x) =
        fun x => -2 * ({x | q x < r ^ 2 / 2}.indicator (fun x => e x * q x)) x := by
      funext x
      have hiff : (r ^ 2)⁻¹ * q x < 1 / 2 ↔ q x < r ^ 2 / 2 := by
        rw [inv_mul_lt_iff₀ (sq_pos_of_pos hr)]
        constructor <;> intro hh <;> linarith
      by_cases hx : q x < r ^ 2 / 2
      · rw [indicator_of_mem (show x ∈ {x | q x < r ^ 2 / 2} from hx)]
        simp only [D, ite_eq_left (hiff.mpr hx)]
        ring
      · rw [indicator_of_notMem (show x ∉ {x | q x < r ^ 2 / 2} from hx)]
        simp only [D, ite_eq_right (fun hh => hx (hiff.mp hh)), mul_zero, zero_mul]
    rw [heq, integral_const_mul, integral_indicator₀ hset]
  rw [hInt] at hprod
  convert hprod using 1
  · ext s
    simp only [Pi.mul_apply, Function.comp_def, div_eq_mul_inv, mul_comm]
  · simp only [Function.comp_def, div_eq_mul_inv, mul_comm]
    ring

private theorem ae_measure_sq_levelSet_eq_zero [SFinite μ]
    {q : α → ℝ} (hq : AEStronglyMeasurable q μ) :
    ∀ᵐ r : ℝ ∂volume, 0 < r → μ {x | q x = r ^ 2 / 2} = 0 := by
  let A : Set ℝ := {t | 0 < μ {x | q x = t}}
  have hA : A.Countable :=
    Measure.countable_meas_level_set_pos₀ hq.aemeasurable.nullMeasurable
  have hz : volume ((fun t : ℝ => Real.sqrt (2 * t)) '' A) = 0 :=
    (hA.image _).measure_zero volume
  have hn : ∀ᵐ r : ℝ ∂volume, r ∉ (fun t : ℝ => Real.sqrt (2 * t)) '' A := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hz
  filter_upwards [hn] with r hr hpos
  by_contra hne
  apply hr
  refine ⟨r ^ 2 / 2, bot_lt_iff_ne_bot.mpr hne, ?_⟩
  dsimp only
  rw [show 2 * (r ^ 2 / 2) = r ^ 2 by ring, Real.sqrt_sq hpos.le]

/-- The positive-radius derivative formula holds almost everywhere without
assuming that every level set of the potential is null. -/
theorem ae_hasDerivAt_rpow_mul_integral_truncatedLinear [SFinite μ]
    {e q : α → ℝ} (he : Integrable e μ) (hq : AEStronglyMeasurable q μ)
    {Q : ℝ} (hqbound : ∀ᵐ x ∂μ, ‖q x‖ ≤ Q) (β : ℝ) :
    ∀ᵐ r : ℝ ∂volume, 0 < r → HasDerivAt
      (fun s : ℝ => s ^ β * ∫ x, e x * max (1 - 2 * (q x / s ^ 2)) 0 ∂μ)
      (β * r ^ (β - 1) * (∫ x, e x * max (1 - 2 * (q x / r ^ 2)) 0 ∂μ) +
        r ^ β * (4 / r ^ 3) * ∫ x in {x | q x < r ^ 2 / 2}, e x * q x ∂μ) r := by
  filter_upwards [ae_measure_sq_levelSet_eq_zero hq] with r hr hpos
  exact hasDerivAt_rpow_mul_integral_truncatedLinear he hq hqbound β hpos (hr hpos)

end MeasureTheory
end
