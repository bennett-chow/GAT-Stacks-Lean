/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Covering.Vitali
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactAnchor

/-! # Chart power estimates from a lower line trace -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Correct a uniform lower line trace on the large ball.
One controlled value of the power suffices for a local integral
bound. The power may be any positive real number. -/
def nativeChartPowerContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ],
    (∀ B : ℝ, 0 ≤ B → ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      ∀ (u : E → ℝ) (c y : E) (b : ℝ), 0 < b → ContinuousOn u (closedBall c (10 * b)) →
      nativeStrictLines u (ball c (10 * b)) → (∀ p ∈ closedBall c (10 * b), u p ≤ 0) →
      y ∈ closedBall c b → -B ≤ u y →
      (∫ w in ball c b, Real.exp (-u w / K) ∂ρ) ≤ C * ρ.real (ball c b)) →
    ∀ (c : E) (r k L B : ℝ), 0 < r → 0 < k → 0 ≤ L → 0 ≤ B →
      ∃ A : ℝ, ∀ v : E → ℝ, ContinuousOn v (closedBall c (10 * r)) →
        (∀ p ∈ ball c (10 * r), nativeLowerLineTrace v p L) →
        (∀ p ∈ closedBall c (10 * r), v p ≤ 0) →
        (∃ y ∈ ball c r, (-v y) ^ k ≤ B) →
        (∫ w in ball c r, (-v w) ^ k ∂ρ) ≤ A

open private square_trace_shift square_trace_add from
  RicciFlow.Geometry.Flow.RicciFlow.NativeTraceMean

private theorem power_exponential {x k K : ℝ} (hx : 0 ≤ x) (hk : 0 < k) (hK : 0 < K) :
    x ^ k ≤ (K * k) ^ k * Real.exp (x / K) := by
  have ht : x / (K * k) ≤ Real.exp (x / (K * k)) := by
    linarith only [Real.add_one_le_exp (x / (K * k))]
  have h := Real.rpow_le_rpow (by positivity) ht hk.le
  rw [Real.div_rpow hx (by positivity), ← Real.exp_mul,
    show x / (K * k) * k = x / K by field_simp] at h
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp h

/-- Shift by a quadratic which is nonpositive on the whole
comparison ball and uniformly bounded below there. -/
theorem native_chart_power : nativeChartPowerContract := by
  intro E _ _ _ _ _ ρ _ hex c r k L B hr hk hL hB
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let D := (L + 1) * (10 * r) ^ 2
  let A := B ^ (1 / k) + D
  obtain ⟨K, C, hK, _, h⟩ := hex A (by unfold A D; positivity)
  refine ⟨(K * k) ^ k * (C * ρ.real (ball c r)), ?_⟩
  rintro v hc ht hu ⟨y, hy, hb⟩
  let q := fun w : E => ‖w - c‖ ^ 2
  let F := v + (L + 1) • q
  let u := fun w => F w - D
  have hq : Continuous q := by unfold q; fun_prop
  have hF : ContinuousOn F (closedBall c (10 * r)) :=
    hc.add (hq.continuousOn.const_smul _)
  have huc : ContinuousOn u (closedBall c (10 * r)) := hF.sub continuousOn_const
  have hstrict : nativeStrictLines u (ball c (10 * r)) := by
    intro p hp
    obtain ⟨hf, hh⟩ := ht p hp
    obtain ⟨hd, hd'⟩ := square_trace_shift c p
    have hfe : fderiv ℝ u = fderiv ℝ F := funext fun _ => fderiv_sub_const D
    refine ⟨(hf.add (hd.const_smul (L + 1))).sub contDiffAt_const, fun w hw => ?_⟩
    rw [hfe]
    unfold F q
    rw [square_trace_add hf hd]
    simp only [add_apply, smul_apply, smul_eq_mul, hd', norm_smul, Complex.norm_I, one_mul]
    have hw' : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    linarith only [hh w, hw', mul_nonneg hL hw'.le]
  have hlo (w) (hw : w ∈ closedBall c (10 * r)) : u w ≤ v w := by
    rw [mem_closedBall, dist_eq_norm] at hw
    change v w + (L + 1) * ‖w - c‖ ^ 2 - D ≤ v w
    unfold D
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2)
      (show 0 ≤ L + 1 by positivity)]
  have hs : ball c r ⊆ closedBall c (10 * r) :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  have hyv := neg_nonneg.mpr (hu y (hs hy))
  have hya := Real.rpow_le_rpow (Real.rpow_nonneg hyv k) hb
    (show 0 ≤ 1 / k by positivity)
  rw [← Real.rpow_mul hyv, mul_one_div_cancel hk.ne', Real.rpow_one] at hya
  have hyu : -A ≤ u y := by
    change -(B ^ (1 / k) + D) ≤ v y + (L + 1) * ‖y - c‖ ^ 2 - D
    linarith only [hya, show 0 ≤ (L + 1) * ‖y - c‖ ^ 2 by positivity]
  have he := h u c y r hr huc hstrict (fun w hw => (hlo w hw).trans (hu w hw))
    (ball_subset_closedBall hy) hyu
  have hce := Real.continuous_exp.comp_continuousOn (huc.neg.div_const K)
  have hcv := hc.neg.rpow_const (fun _ _ => Or.inr hk.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← integral_const_mul]
  refine setIntegral_mono_on
    ((hcv.integrableOn_compact (isCompact_closedBall _ _)).mono_set hs)
    (((continuousOn_const.mul hce).integrableOn_compact (isCompact_closedBall _ _)).mono_set hs)
    measurableSet_ball ?_
  intro w hw
  refine (power_exponential (neg_nonneg.mpr (hu w (hs hw))) hk hK).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (hlo w (hs hw))) hK.le)) (by positivity)

end DifferentialGeometry.PDE.RicciFlow
end
