/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! # Square-root Cauchy-Schwarz and normalized time estimates

Actual integrability and nonnegativity remain explicit. Zero energies and zero
index budgets require no cancellation.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace MeasureTheory
/-- Cauchy-Schwarz for square roots of two nonnegative integrable functions. -/
theorem integral_sqrt_mul_sqrt_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    (∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ) ≤
      Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, g x ∂μ) := by
  have hfm : MemLp (fun x => Real.sqrt (f x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr
    simpa only [Real.sq_sqrt (hf0 _)] using hf
  have hgm : MemLp (fun x => Real.sqrt (g x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable)).mpr
    simpa only [Real.sq_sqrt (hg0 _)] using hg
  have hb := integral_mul_le_Lp_mul_Lq_of_nonneg (Real.HolderConjugate.two_two)
    (Eventually.of_forall (fun x => Real.sqrt_nonneg (f x)))
    (Eventually.of_forall (fun x => Real.sqrt_nonneg (g x)))
    (by simpa using hfm) (by simpa using hgm)
  simpa only [Real.rpow_two, Real.sq_sqrt (hf0 _), Real.sq_sqrt (hg0 _),
    ← Real.sqrt_eq_rpow] using hb
end MeasureTheory
namespace intervalIntegral
/-- An integrated energy budget controls the normalized remaining-time weighted product. -/
theorem normalized_integral_sqrt_time_mul_le {s t k : ℝ} {a b : ℝ → ℝ}
    (hst : s < t) (hk : 0 ≤ k) (ha : ContinuousOn a (Icc s t))
    (hb : ContinuousOn b (Icc s t)) (ha0 : ∀ r, 0 ≤ a r) (hb0 : ∀ r, 0 ≤ b r)
    (henergy : (∫ r in s..t, b r) ≤ k * (t - s)) :
    (1/(t-s)) * (∫ r in s..t, Real.sqrt (t-r)*Real.sqrt (a r)*Real.sqrt (b r)) ≤
      Real.sqrt (k * ∫ r in s..t, a r) := by
  have hτ := sub_pos.mpr hst
  have hAc := ha.sqrt
  have hBc := hb.sqrt
  have hw : ContinuousOn (fun r => Real.sqrt (t-r)*Real.sqrt (a r)*Real.sqrt (b r))
      (Icc s t) := ((continuousOn_const.sub continuousOn_id).sqrt.mul hAc).mul hBc
  have hc : ContinuousOn (fun r => Real.sqrt (a r)*Real.sqrt (b r)) (Icc s t) := hAc.mul hBc
  have hwi : IntervalIntegrable (fun r => Real.sqrt (t-r)*Real.sqrt (a r)*Real.sqrt (b r))
      volume s t := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hst.le] using hw
  have hci : IntervalIntegrable (fun r => Real.sqrt (t-s)*(Real.sqrt (a r)*Real.sqrt (b r)))
      volume s t := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hst.le] using hc.const_mul (Real.sqrt (t-s))
  have hcs := MeasureTheory.integral_sqrt_mul_sqrt_le (μ := volume.restrict (Icc s t))
    ha.integrableOn_Icc hb.integrableOn_Icc ha0 hb0
  simp only [integral_Icc_eq_integral_Ioc, ← integral_of_le hst.le] at hcs
  have hbound : (∫ r in s..t, Real.sqrt (t-r)*Real.sqrt (a r)*Real.sqrt (b r)) ≤
      Real.sqrt (t-s)*(Real.sqrt (∫ r in s..t, a r)*Real.sqrt (∫ r in s..t, b r)) := by
    calc
      _ ≤ ∫ r in s..t, Real.sqrt (t-s)*(Real.sqrt (a r)*Real.sqrt (b r)) := by
        apply integral_mono_on hst.le hwi hci
        intro r hr
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_sub_left hr.1 t))
          (by positivity)
      _ = Real.sqrt (t-s) * ∫ r in s..t, Real.sqrt (a r)*Real.sqrt (b r) :=
        integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
  have hfinal : Real.sqrt (t-s)*(Real.sqrt (∫ r in s..t, a r)*Real.sqrt (∫ r in s..t, b r)) ≤
      Real.sqrt (t-s)*(Real.sqrt (∫ r in s..t, a r)*Real.sqrt (k*(t-s))) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  calc
    _ ≤ (1/(t-s)) * (Real.sqrt (t-s)*
        (Real.sqrt (∫ r in s..t, a r)*Real.sqrt (k*(t-s)))) :=
      mul_le_mul_of_nonneg_left (hbound.trans hfinal) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul hk, Real.sqrt_mul hk]
      calc
        _ = ((Real.sqrt (t-s)*Real.sqrt (t-s))/(t-s)) *
            (Real.sqrt k * Real.sqrt (∫ r in s..t, a r)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hτ.le, div_self hτ.ne', one_mul]
end intervalIntegral
