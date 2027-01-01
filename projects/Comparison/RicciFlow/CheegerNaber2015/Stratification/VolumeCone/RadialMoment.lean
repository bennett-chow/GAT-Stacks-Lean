/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The quadratic radial cutoff and second moment from masses of open sublevel sets. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace MeasureTheory

/-- Fubini's radial layer formula on a finite measure space. Only open sublevels of the
normalized radius enter, so the formula also applies to radii with atoms. -/
theorem integral_one_sub_sq_eq_weighted_sublevel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {r : X → ℝ} (hr : Measurable r)
    (hb : ∀ᵐ x ∂μ, r x ∈ Icc 0 1) :
    (∫ x, (1 - r x ^ 2) ∂μ) =
      ∫ t in (0 : ℝ)..1, 2 * t * μ.real {x | r x < t} := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let f := fun (x : X) (t : ℝ) => if r x < t then 2 * max 0 (min 1 t) else 0
  have hm : Measurable (Function.uncurry f) := by
    apply Measurable.ite (measurableSet_lt (hr.comp measurable_fst) measurable_snd)
      (measurable_const.mul (measurable_const.max (measurable_const.min measurable_snd)))
      measurable_const
  have hbnd (x : X) (t : ℝ) : ‖f x t‖ ≤ 2 := by
    have hc : 0 ≤ max 0 (min 1 t) := le_max_left _ _
    have hd : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    simp only [f]
    split_ifs <;> simp only [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 * max 0 (min 1 t)), abs_zero] <;> linarith
  have hi : Integrable (Function.uncurry f) (μ.prod ν) :=
    (integrable_const (μ := μ.prod ν) (2 : ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun z => hbnd z.1 z.2)
  have h1 (x : X) (hx : r x ∈ Icc 0 1) : (∫ t, f x t ∂ν) = 1 - r x ^ 2 := by
    change (∫ t in Ioc (0 : ℝ) 1, (Ioi (r x)).indicator
      (fun s => 2 * max 0 (min 1 s)) t) = _
    rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_eq_right.mpr hx.1]
    calc
      _ = ∫ t in Ioc (r x) 1, 2 * t := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        simp only [min_eq_right ht.2, max_eq_right (hx.1.trans ht.1.le)]
      _ = 1 - r x ^ 2 := by
        rw [← intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_const_mul,
          integral_id]
        ring
  have h2 (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      (∫ x, f x t ∂μ) = 2 * t * μ.real {x | r x < t} := by
    change (∫ x, {x | r x < t}.indicator (fun _ => 2 * max 0 (min 1 t)) x ∂μ) = _
    rw [integral_indicator (measurableSet_lt hr measurable_const), setIntegral_const,
      min_eq_right ht.2, max_eq_right ht.1.le, smul_eq_mul, mul_comm]
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ x, ∫ t, f x t ∂ν ∂μ := integral_congr_ae (hb.mono fun x hx => (h1 x hx).symm)
    _ = ∫ t, ∫ x, f x t ∂μ ∂ν := integral_integral_swap hi
    _ = _ := setIntegral_congr_fun measurableSet_Ioc h2

/-- Pointwise convergence of normalized open-sublevel masses gives the exact second moment
of the limiting n-dimensional radial distribution. -/
theorem tendsto_radial_tent_of_sublevel_profile {F : ℕ → ℝ → ℝ} (n : ℕ)
    (hm : ∀ i, Measurable (F i)) (hb : ∀ i t, t ∈ Ioc (0 : ℝ) 1 → F i t ∈ Icc 0 1)
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, Tendsto (fun i => F i t) atTop (𝓝 (t ^ n))) :
    Tendsto (fun i => ∫ t in (0 : ℝ)..1, 2 * t * F i t) atTop (𝓝 (2 / ((n : ℝ) + 2))) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have H := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => (2 : ℝ))
    (F := fun i t => 2 * t * F i t) (f := fun t => 2 * t * t ^ n)
    (fun i => ((measurable_const.mul measurable_id).mul (hm i)).aestronglyMeasurable)
    (integrable_const _) (fun i => ?_) ?_
  · convert H using 2
    change _ = ∫ t in Ioc (0 : ℝ) 1, 2 * t * t ^ n
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [mul_assoc, mul_comm _ (_ ^ n), ← pow_succ, intervalIntegral.integral_const_mul,
      integral_pow]
    push_cast
    ring
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have hF := hb i t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [ht.1, hF.1])]
    nlinarith only [mul_le_mul_of_nonneg_left hF.2 ht.1.le, ht.2]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact (h t ht).const_mul _

end MeasureTheory
