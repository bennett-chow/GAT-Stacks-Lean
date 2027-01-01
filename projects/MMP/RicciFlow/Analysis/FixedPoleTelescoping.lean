/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compact soliton action from the fixed-pole trial comparison -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace DifferentialGeometry.PDE.RicciFlow

/-- The loss left after removing the trial. The good lower times may depend
on the upper time, and the auxiliary parameter is fixed before either time. -/
def fixedPoleLocalizedLoss (T : ℝ) (H G K : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᵐ v : ℝ, v ∈ Ioo 0 T → ∀ᵐ u : ℝ, u ∈ Ioo 0 v →
    r * (H v - H u) ≤ r * (G v - G u) +
      (v - u) * (G v - G u) + r ^ 2 * (K v - K u)

/-- At each good upper lag v one trial supplies the nonnegative weighted
gradient error E and the remaining trial action J. The local transfer
bound uses the integral of precisely this error for all good lower lags. -/
def fixedPoleTrialComparison (T : ℝ) (H G K : ℝ → ℝ) : Prop :=
  ∀ᵐ v : ℝ, v ∈ Ioo 0 T → ∃ E J : ℝ → ℝ,
    ∀ᵐ u : ℝ, u ∈ Ioo 0 v →
      0 ≤ E u ∧ 0 ≤ J u ∧ G u + E u + J u ≤ G v ∧ IntegrableOn E (Ioc u v) ∧
      ∀ r : ℝ, 0 < r → r * (H v - H u) ≤
        r * J u + (∫ z in Ioc u v, E z) + r ^ 2 * (K v - K u)

/-- Equal halves telescope even when Q has signed increments and arbitrary jumps. -/
theorem antitoneOn_of_increment_bound :
    ∀ {a b : ℝ} {F Q : ℝ → ℝ},
    (∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      F v - F u ≤ (v - u) * (Q v - Q u)) → AntitoneOn F (Icc a b) := by
  intro a b F Q h
  have hstep (j : ℕ) : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      F v - F u ≤ (1 / 2 : ℝ) ^ j * (v - u) * (Q v - Q u) := by
    induction j with
    | zero => simpa only [pow_zero, one_mul] using h
    | succ j ih =>
      intro u v hu huv hv
      let w := (u + v) / 2
      have huw : u ≤ w := by dsimp [w]; linarith
      have hwv : w ≤ v := by dsimp [w]; linarith
      have hl := ih u w hu huw (hwv.trans hv)
      have hr := ih w v (hu.trans huw) hwv hv
      calc
        _ = (F w - F u) + (F v - F w) := by ring
        _ ≤ _ := add_le_add hl hr
        _ = _ := by dsimp only [w]; rw [pow_succ]; ring
  intro u hu v hv huv
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlim := (ht.mul_const (v - u)).mul_const (Q v - Q u)
  have he := ge_of_tendsto' hlim (fun j => hstep j u v hu.1 huv hv.2)
  simpa only [zero_mul, sub_nonpos] using he

/-- Eliminate each trial using its own intermediate clocks and its single gradient error. -/
theorem localized_loss_of_trial_comparison :
    ∀ {T : ℝ} {H G K : ℝ → ℝ},
    MonotoneOn G (Ioo 0 T) → fixedPoleTrialComparison T H G K →
    fixedPoleLocalizedLoss T H G K := by
  intro T H G K hm ht r hr
  filter_upwards [ht] with v hv
  intro hvT
  obtain ⟨E, J, h⟩ := hv hvT
  filter_upwards [h] with u hu
  intro huv
  obtain ⟨hE, _, hb, hi, hall⟩ := hu huv
  have ht' : J u ≤ G v - G u := by linarith only [hE, hb]
  have hconst : IntegrableOn (fun _ => G v - G u) (Ioc u v) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have herr : (∫ z in Ioc u v, E z) ≤ (v - u) * (G v - G u) := by
    rw [← Real.volume_real_Ioc_of_le huv.2.le, ← smul_eq_mul, ← setIntegral_const]
    apply integral_mono_ae hi hconst
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_of_ae h, self_mem_ae_restrict measurableSet_Ioo] with z hz hmz
    have hzv : z ∈ Ioo 0 v := ⟨huv.1.trans hmz.1, hmz.2⟩
    have hgu := hm (show u ∈ Ioo 0 T from ⟨huv.1, huv.2.trans hvT.2⟩)
      (show z ∈ Ioo 0 T from ⟨hzv.1, hmz.2.trans hvT.2⟩) hmz.1.le
    linarith only [(hz hzv).2.1, (hz hzv).2.2.1, hgu]
  exact (hall r hr).trans
    (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left ht' hr.le) herr) _)

private lemma frequent_right_of_ae {u v : ℝ} (huv : u < v) {P : ℝ → Prop}
    (h : ∀ᵐ z : ℝ, z ∈ Ioo u v → P z) : ∃ᶠ z in 𝓝[>] u, P z := by
  intro hn
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  have he : volume (Ioo u (min v w)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min huv hw))).ne'
  obtain ⟨x, hx, hp⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae he (ae_restrict_of_ae h)
  exact hsub (show x ∈ Ioo u w from ⟨hx.1, (lt_min_iff.mp hx.2).2⟩)
    (hp ⟨hx.1, (lt_min_iff.mp hx.2).1⟩)

private lemma all_endpoints {T : ℝ} {F G : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo 0 T, ContinuousWithinAt F (Ioi x) x)
    (hg : ∀ x ∈ Ioo 0 T, ContinuousWithinAt G (Ioi x) x)
    (h : ∀ᵐ v : ℝ, v ∈ Ioo 0 T → ∀ᵐ u : ℝ, u ∈ Ioo 0 v →
      F v - F u ≤ (v - u) * (G v - G u))
    {a b : ℝ} (ha : 0 < a) (hb : b < T) :
    AntitoneOn F (Icc a b) := by
  apply antitoneOn_of_increment_bound (Q := G)
  intro u v hau huv hvb
  rcases huv.eq_or_lt with rfl | huv
  · simp
  have hu : u ∈ Ioo 0 T := ⟨ha.trans_le hau, huv.trans (hvb.trans_lt hb)⟩
  have hv : v ∈ Ioo 0 T := ⟨hu.1.trans huv, hvb.trans_lt hb⟩
  refine le_of_tendsto_of_tendsto_of_frequently
    ((hf v hv).tendsto.sub_const (F u))
    (((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const u).mul
      ((hg v hv).tendsto.sub_const (G u))) (frequent_right_of_ae hv.2 ?_)
  filter_upwards [h] with y hy
  intro hy'
  have hyu := huv.trans hy'.1
  have hh := hy ⟨hv.1.trans hy'.1, hy'.2⟩
  refine le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.sub (hf u hu).tendsto)
    ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).mul
      (tendsto_const_nhds.sub (hg u hu).tendsto)) (frequent_right_of_ae hyu ?_)
  filter_upwards [hh] with z hz
  exact fun hzu => hz ⟨hu.1.trans hzu.1, hzu.2⟩

/-- Shrink the auxiliary parameter only after the signed bisection bound,
keeping the compact error primitive fixed. -/
theorem interval_budget_of_localized_loss :
    ∀ {T : ℝ} {H G K : ℝ → ℝ},
    (∀ x ∈ Ioo 0 T, ContinuousWithinAt H (Ioi x) x) →
    (∀ x ∈ Ioo 0 T, ContinuousWithinAt G (Ioi x) x) →
    (∀ x ∈ Ioo 0 T, ContinuousWithinAt K (Ioi x) x) →
    fixedPoleLocalizedLoss T H G K →
    ∀ a b : ℝ, 0 < a → a ≤ b → b < T → H b - H a ≤ G b - G a := by
  intro T H G K hH hG hK hl a b ha hab hb
  have hbound (r : ℝ) (hr : 0 < r) : H b - H a ≤ G b - G a + r * (K b - K a) := by
    let F := fun x => r * (H x - G x) - r ^ 2 * K x
    have hf (x) (hx : x ∈ Ioo 0 T) : ContinuousWithinAt F (Ioi x) x :=
      (continuousWithinAt_const.mul ((hH x hx).sub (hG x hx))).sub
        (continuousWithinAt_const.mul (hK x hx))
    have hm : AntitoneOn F (Icc a b) := by
      refine all_endpoints hf hG ?_ ha hb
      filter_upwards [hl r hr] with v hv
      intro hvT
      filter_upwards [hv hvT] with u hu
      intro huv
      dsimp only [F]
      linarith only [hu huv]
    have h := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    dsimp only [F] at h
    apply le_of_mul_le_mul_left _ hr
    linarith only [h]
  have ht : Tendsto (fun r : ℝ => G b - G a + r * (K b - K a)) (𝓝[>] 0)
      (𝓝 (G b - G a + 0 * (K b - K a))) :=
    tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)
  have he := ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin hbound)
  simpa only [zero_mul, add_zero] using he

end DifferentialGeometry.PDE.RicciFlow
end
