/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitzCombination
import CheegerColdingNaber.MeasureTheory.ContinuousParameter
import CheegerColdingNaber.MeasureTheory.PointwiseLipschitzEnergy
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Simultaneous quadratic pointwise upper-slope energy on a coordinate span. -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal BigOperators

/-- Direction-wise unit upper slopes become simultaneous on one full-measure set.
This legitimately exchanges the uncountable direction quantifier with almost everywhere. -/
theorem LipschitzWith.ae_all_unit_pointwiseLipschitz
    {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [Fintype ι]
    {F : ι → X → ℝ} (hF : ∀ j, LipschitzWith 1 (F j)) (μ : Measure X)
    (hunit : ∀ c : ι → ℝ, (∑ j, c j ^ 2) = 1 →
      ∀ᵐ x ∂μ, pointwiseLipschitz (fun y => ∑ j, c j * F j y) x = 1) :
    ∀ᵐ x ∂μ, ∀ c : ι → ℝ, (∑ j, c j ^ 2) = 1 →
      pointwiseLipschitz (fun y => ∑ j, c j * F j y) x = 1 := by
  let T := {c : ι → ℝ | (∑ j, c j ^ 2) = 1}
  have hc := ae_forall_eq_of_continuous_parameter μ
    (f := fun x (c : T) =>
      (pointwiseLipschitz (fun y => ∑ j, c.val j * F j y) x).toReal)
    (g := fun _ => (1 : ℝ))
    (fun x => (LipschitzWith.pointwiseLipschitz_combination_lipschitz hF x).continuous.comp
      continuous_subtype_val) continuous_const (by
        intro c
        filter_upwards [hunit c.val c.property] with x hx
        simp only [hx, ENNReal.toReal_one])
  filter_upwards [hc] with x hx
  intro c hc
  have hreal := hx ⟨c, hc⟩
  have hfinite : pointwiseLipschitz (fun y => ∑ j, c j * F j y) x ≠ ⊤ :=
    ne_of_lt
      (((LipschitzWith.finset_scalar_combination hF c).pointwiseLipschitz_le x).trans_lt
        ENNReal.coe_lt_top)
  rw [← ENNReal.ofReal_toReal hfinite]
  change ENNReal.ofReal ((pointwiseLipschitz (fun y => ∑ j, c j * F j y) x).toReal) = 1
  rw [show (pointwiseLipschitz (fun y => ∑ j, c j * F j y) x).toReal = 1 from hreal,
    ENNReal.ofReal_one]

/-- Almost-everywhere unit slopes in all unit directions imply the exact
quadratic formula for every coefficient vector, simultaneously almost everywhere. -/
theorem LipschitzWith.ae_all_pointwiseLipschitz_sq_eq_sum
    {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [Fintype ι]
    {F : ι → X → ℝ} (hF : ∀ j, LipschitzWith 1 (F j)) (μ : Measure X)
    (hunit : ∀ c : ι → ℝ, (∑ j, c j ^ 2) = 1 →
      ∀ᵐ x ∂μ, pointwiseLipschitz (fun y => ∑ j, c j * F j y) x = 1) :
    ∀ᵐ x ∂μ, ∀ c : ι → ℝ,
      (pointwiseLipschitz (fun y => ∑ j, c j * F j y) x).toReal ^ 2 = ∑ j, c j ^ 2 := by
  classical
  filter_upwards [LipschitzWith.ae_all_unit_pointwiseLipschitz hF μ hunit] with x hx
  intro c
  by_cases hc : ∀ j, c j = 0
  · have hzero : (fun y => ∑ j, c j * F j y) = fun _ => (0 : ℝ) := by simp [hc]
    rw [hzero]
    have hs : pointwiseLipschitz (fun _ : X => (0 : ℝ)) x = 0 := by
      apply le_antisymm ?_ zero_le
      simpa only [ENNReal.coe_zero] using
        (LipschitzWith.const (0 : ℝ)).pointwiseLipschitz_le x
    simp [hs, hc]
  · push Not at hc
    obtain ⟨j, hj⟩ := hc
    have ht : 0 < ∑ l, c l ^ 2 := by
      apply (sq_pos_of_ne_zero hj).trans_le
      exact Finset.single_le_sum (fun l _ => sq_nonneg (c l)) (Finset.mem_univ j)
    let a := Real.sqrt (∑ l, c l ^ 2)
    have ha : 0 < a := Real.sqrt_pos.mpr ht
    have ha2 : a ^ 2 = ∑ l, c l ^ 2 := Real.sq_sqrt ht.le
    let d := fun j => c j / a
    have hd : (∑ j, d j ^ 2) = 1 := by
      simp only [d, div_pow, ← Finset.sum_div, ← ha2]
      exact div_self (pow_ne_zero 2 ha.ne')
    have heq : (fun y => ∑ j, c j * F j y) = fun y => a * ∑ j, d j * F j y := by
      funext y
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [d]
      field_simp
    rw [heq, pointwiseLipschitz_const_mul, hx d hd, mul_one,
      abs_of_pos ha, ENNReal.toReal_ofReal ha.le]
    exact ha2

/-- The pointwise upper-slope energy of every finite combination is the
coefficient squared norm times the mass, for the original measure. -/
theorem LipschitzWith.integral_pointwiseLipschitz_sq_eq_sum
    {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [Fintype ι]
    {F : ι → X → ℝ} (hF : ∀ j, LipschitzWith 1 (F j)) (μ : Measure X) [IsFiniteMeasure μ]
    (hunit : ∀ c : ι → ℝ, (∑ j, c j ^ 2) = 1 →
      ∀ᵐ x ∂μ, pointwiseLipschitz (fun y => ∑ j, c j * F j y) x = 1)
    (c : ι → ℝ) :
    Integrable (fun x => (pointwiseLipschitz (fun y => ∑ j, c j * F j y) x).toReal ^ 2) μ ∧
    (∫ x, (pointwiseLipschitz (fun y => ∑ j, c j * F j y) x).toReal ^ 2 ∂μ) =
      (∑ j, c j ^ 2) * μ.real univ := by
  have hae : (fun x => (pointwiseLipschitz (fun y => ∑ j, c j * F j y) x).toReal ^ 2)
      =ᵐ[μ] (fun _ => ∑ j, c j ^ 2) :=
    (LipschitzWith.ae_all_pointwiseLipschitz_sq_eq_sum hF μ hunit).mono (fun x hx => hx c)
  refine ⟨(integrable_const _).congr hae.symm, ?_⟩
  calc
    _ = ∫ _x, (∑ j, c j ^ 2) ∂μ := integral_congr_ae
      ((LipschitzWith.ae_all_pointwiseLipschitz_sq_eq_sum hF μ hunit).mono fun x hx => hx c)
    _ = _ := by simp only [integral_const, smul_eq_mul, mul_comm]
