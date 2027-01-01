/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.RealDensity
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual two-level probability densities and relative entropy

Reusable integration, change-of-density, canonical log-likelihood and extended
KL formulas. All absolute-continuity and integrability obligations are proved.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory InformationTheory
open scoped Topology ENNReal NNReal
namespace MeasureTheory.TwoLevel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X} {a p q : ℝ}

open Classical in
/-- Two constant values on a measurable cell and its complement. -/
def cell (A : Set X) (u v : ℝ) (x : X) : ℝ := if x ∈ A then u else v

/-- Actual density assigning mass p to a cell of background mass a. -/
def density (A : Set X) (a p : ℝ) : X → ℝ := cell A (p / a) ((1 - p) / (1 - a))

/-- Actual probability candidate under the two-level density. -/
def law (μ : Measure X) (A : Set X) (a p : ℝ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (density A a p x))

/-- Measurability of a two-level observable. -/
theorem measurable_cell (hA : MeasurableSet A) (u v : ℝ) : Measurable (cell A u v) := by
  classical
  exact measurable_const.piecewise hA measurable_const

/-- Every two-level observable is integrable under a finite measure. -/
theorem integrable_cell [IsFiniteMeasure μ] (hA : MeasurableSet A) (u v : ℝ) :
    Integrable (cell A u v) μ := by
  classical
  exact Integrable.piecewise hA (integrable_const u) (integrable_const v)

/-- Measurability of the actual density. -/
theorem measurable_density (hA : MeasurableSet A) (a p : ℝ) :
    Measurable (density A a p) := measurable_cell hA _ _

/-- Integrability of the actual density under a finite measure. -/
theorem integrable_density [IsFiniteMeasure μ] (hA : MeasurableSet A) (a p : ℝ) :
    Integrable (density A a p) μ := integrable_cell hA _ _

/-- Exact actual integration of a two-level observable under a probability. -/
theorem integral_cell [IsProbabilityMeasure μ] (hA : MeasurableSet A)
    (ha : μ.real A = a) (u v : ℝ) :
    (∫ x, cell A u v x ∂μ) = a * u + (1 - a) * v := by
  classical
  change (∫ x, A.piecewise (fun _ => u) (fun _ => v) x ∂μ) = _
  rw [integral_piecewise hA (integrable_const _) (integrable_const _)]
  simp only [setIntegral_const, smul_eq_mul, ha, measureReal_compl hA, probReal_univ]

omit [MeasurableSpace X] in
/-- Both levels of the density are strictly positive. -/
theorem density_pos (ha : a ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (x : X) :
    0 < density A a p x := by
  rcases ha with ⟨ha0, ha1⟩
  rcases hp with ⟨hp0, hp1⟩
  unfold density cell
  split_ifs <;> positivity

/-- Exact normalization, derived from actual cell mass. -/
theorem integral_density [IsProbabilityMeasure μ] (hA : MeasurableSet A)
    (haμ : μ.real A = a) (ha : a ∈ Ioo 0 1) (p : ℝ) :
    (∫ x, density A a p x ∂μ) = 1 := by
  rw [density, integral_cell hA haμ]
  have ha0 : a ≠ 0 := ne_of_gt ha.1
  have ha1 : 1 - a ≠ 0 := by linarith [ha.2]
  field_simp
  ring

/-- The density defines a genuine probability on the same reference space. -/
theorem isProbabilityMeasure_law [IsProbabilityMeasure μ] (hA : MeasurableSet A)
    (haμ : μ.real A = a) (ha : a ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    IsProbabilityMeasure (law μ A a p) := by
  refine ⟨?_⟩
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_density hA _ _)
      (ae_of_all _ (fun x => (density_pos ha hp x).le)), integral_density hA haμ ha]
  exact ENNReal.ofReal_one

/-- Under the actual law the cell expectation uses p, independent of background cell size. -/
theorem integral_cell_law [IsProbabilityMeasure μ] (hA : MeasurableSet A)
    (haμ : μ.real A = a) (ha : a ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (u v : ℝ) :
    (∫ x, cell A u v x ∂law μ A a p) = p * u + (1 - p) * v := by
  rw [law, integral_withDensity_ofReal (measurable_density hA _ _).aemeasurable
    (ae_of_all _ (fun x => (density_pos ha hp x).le))]
  have he : (fun x => density A a p x * cell A u v x) =
      cell A (p / a * u) ((1 - p) / (1 - a) * v) := by
    funext x
    unfold density cell
    split_ifs <;> rfl
  rw [he, integral_cell hA haμ]
  have ha0 : a ≠ 0 := ne_of_gt ha.1
  have ha1 : 1 - a ≠ 0 := by linarith [ha.2]
  field_simp

/-- The same two-level probability is obtained by its actual density ratio under another tilt. -/
theorem law_change_density (hA : MeasurableSet A)
    (ha : a ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) :
    law μ A a p = (law μ A a q).withDensity
      (fun x => ENNReal.ofReal (cell A (p / q) ((1 - p) / (1 - q)) x)) := by
  unfold law
  rw [← withDensity_mul μ (measurable_density hA _ _).ennreal_ofReal
    (measurable_cell hA _ _).ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (density_pos ha hq x).le]
  congr 1
  have ha0 : a ≠ 0 := ne_of_gt ha.1
  have hq0 : q ≠ 0 := ne_of_gt hq.1
  have ha1 : 1 - a ≠ 0 := by linarith [ha.2]
  have hq1 : 1 - q ≠ 0 := by linarith [hq.2]
  unfold density cell
  split_ifs <;> field_simp

/-- Absolute continuity is produced from the actual positive ratio. -/
theorem law_absolutelyContinuous (hA : MeasurableSet A)
    (ha : a ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) :
    law μ A a p ≪ law μ A a q := by
  rw [law_change_density hA ha hq]
  exact withDensity_absolutelyContinuous _ _

/-- The canonical log-likelihood ratio agrees almost everywhere with the explicit two levels. -/
theorem llr_law [IsProbabilityMeasure μ] (hA : MeasurableSet A)
    (haμ : μ.real A = a) (ha : a ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) :
    llr (law μ A a p) (law μ A a q) =ᵐ[law μ A a p]
      cell A (Real.log (p / q)) (Real.log ((1 - p) / (1 - q))) := by
  let : IsProbabilityMeasure (law μ A a q) := isProbabilityMeasure_law hA haμ ha hq
  apply (law_absolutelyContinuous hA ha hq).ae_le
  filter_upwards [Measure.rnDeriv_withDensity (law μ A a q)
    (measurable_cell hA (p / q) ((1 - p) / (1 - q))).ennreal_ofReal] with x hx
  change Real.log (((law μ A a p).rnDeriv (law μ A a q)) x).toReal = _
  rw [law_change_density hA ha hq, hx]
  have hpos : 0 < cell A (p / q) ((1 - p) / (1 - q)) x := density_pos hq hp x
  rw [ENNReal.toReal_ofReal hpos.le]
  unfold cell
  split_ifs <;> rfl

/-- The actual log-likelihood is integrable, ruling out infinite-KL totalization. -/
theorem integrable_llr_law [IsProbabilityMeasure μ] (hA : MeasurableSet A)
    (haμ : μ.real A = a) (ha : a ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) :
    Integrable (llr (law μ A a p) (law μ A a q)) (law μ A a p) := by
  let : IsProbabilityMeasure (law μ A a p) := isProbabilityMeasure_law hA haμ ha hp
  exact (integrable_cell hA _ _).congr (llr_law hA haμ ha hp hq).symm

/-- The actual extended KL divergence is the finite Bernoulli expression. -/
theorem klDiv_law [IsProbabilityMeasure μ] (hA : MeasurableSet A)
    (haμ : μ.real A = a) (ha : a ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) :
    klDiv (law μ A a p) (law μ A a q) =
      ENNReal.ofReal (p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))) := by
  let : IsProbabilityMeasure (law μ A a p) := isProbabilityMeasure_law hA haμ ha hp
  let : IsProbabilityMeasure (law μ A a q) := isProbabilityMeasure_law hA haμ ha hq
  rw [klDiv_of_ac_of_integrable (law_absolutelyContinuous hA ha hq)
    (integrable_llr_law hA haμ ha hp hq), integral_congr_ae (llr_law hA haμ ha hp hq),
    integral_cell_law hA haμ ha hp]
  simp only [probReal_univ, add_sub_cancel_right]

/-- Exact reference entropy for the actual density. -/
theorem integral_density_log_density [IsProbabilityMeasure μ] (hA : MeasurableSet A)
    (haμ : μ.real A = a) (ha : a ∈ Ioo 0 1) (p : ℝ) :
    (∫ x, density A a p x * Real.log (density A a p x) ∂μ) =
      p * Real.log (p / a) + (1 - p) * Real.log ((1 - p) / (1 - a)) := by
  have he : (fun x => density A a p x * Real.log (density A a p x)) =
      cell A (p / a * Real.log (p / a)) ((1 - p) / (1 - a) * Real.log ((1 - p) / (1 - a))) := by
    funext x
    unfold density cell
    split_ifs <;> rfl
  rw [he, integral_cell hA haμ]
  have ha0 : a ≠ 0 := ne_of_gt ha.1
  have ha1 : 1 - a ≠ 0 := by linarith [ha.2]
  field_simp

/-- Exact total variation under the one-half L1 convention. -/
theorem half_integral_abs_density_sub [IsProbabilityMeasure μ] (hA : MeasurableSet A)
    (haμ : μ.real A = a) (ha : a ∈ Ioo 0 1) (p q : ℝ) :
    (1 / 2: ℝ) * (∫ x, |density A a p x - density A a q x| ∂μ) = |p - q| := by
  have he : (fun x => |density A a p x - density A a q x|) =
      cell A (|p - q| / a) (|p - q| / (1 - a)) := by
    funext x
    unfold density cell
    split_ifs
    · rw [← sub_div, abs_div, abs_of_pos ha.1]
    · have h : 1 - p - (1 - q) = - (p - q) := by ring
      rw [← sub_div, h, abs_div, abs_neg, abs_of_pos (sub_pos.mpr ha.2)]
  rw [he, integral_cell hA haμ]
  have ha0 : a ≠ 0 := ne_of_gt ha.1
  have ha1 : 1 - a ≠ 0 := by linarith [ha.2]
  field_simp
  ring

/-- Any real observable of the two density values is integrable. -/
theorem integrable_comp_density [IsFiniteMeasure μ] (hA : MeasurableSet A)
    (a p : ℝ) (F : ℝ → ℝ) : Integrable (fun x => F (density A a p x)) μ := by
  have he : (fun x => F (density A a p x)) = cell A (F (p / a)) (F ((1 - p) / (1 - a))) := by
    funext x
    unfold density cell
    split_ifs <;> rfl
  rw [he]
  exact integrable_cell hA _ _

/-- Upper KL bound in the increasing-cell-mass direction. -/
theorem klDiv_law_le_forward [IsProbabilityMeasure μ] (hA : MeasurableSet A)
    (haμ : μ.real A = a) (ha : a ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1)
    (hpq : p ≤ q) :
    klDiv (law μ A a q) (law μ A a p) ≤ ENNReal.ofReal (q * Real.log (q / p)) := by
  rw [klDiv_law hA haμ ha hq hp]
  apply ENNReal.ofReal_le_ofReal
  have hlog : Real.log ((1 - q) / (1 - p)) ≤ 0 := Real.log_nonpos
    (div_nonneg (sub_nonneg.mpr hq.2.le) (sub_nonneg.mpr hp.2.le))
    ((div_le_one (sub_pos.mpr hp.2)).mpr (by linarith))
  have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq.2.le) hlog
  linarith

/-- Upper KL bound in the decreasing-cell-mass direction. -/
theorem klDiv_law_le_reverse [IsProbabilityMeasure μ] (hA : MeasurableSet A)
    (haμ : μ.real A = a) (ha : a ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1)
    (hpq : p ≤ q) :
    klDiv (law μ A a p) (law μ A a q) ≤ ENNReal.ofReal ((q - p) / (1 - q)) := by
  rw [klDiv_law hA haμ ha hp hq]
  apply ENNReal.ofReal_le_ofReal
  have hlog : Real.log (p / q) ≤ 0 := Real.log_nonpos (div_nonneg hp.1.le hq.1.le)
    ((div_le_one hq.1).mpr hpq)
  have hfirst := mul_nonpos_of_nonneg_of_nonpos hp.1.le hlog
  have hqn : 1 - q ≠ 0 := by linarith [hq.2]
  have he : (1 - p) / (1 - q) - 1 = (q - p) / (1 - q) := by field_simp; ring
  have hsecond := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2))
  rw [he] at hsecond
  have hmul := mul_le_mul_of_nonneg_left hsecond (sub_nonneg.mpr hp.2.le)
  have hb := mul_le_mul_of_nonneg_right (show 1 - p ≤ 1 by linarith [hp.1])
    (div_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hq.2.le))
  linarith

end MeasureTheory.TwoLevel
