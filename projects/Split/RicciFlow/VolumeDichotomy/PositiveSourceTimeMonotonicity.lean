/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceTimeTransition

/-! # Endpoint order from a weak derivative inequality with compact interior tests -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- A continuous scalar with nonnegative distributional derivative on the
open interval has ordered values at the two original endpoints. -/
theorem positiveSource_endpoints_of_distributional_monotonicity
    {l h : ℝ} (hlh : l < h) {F : ℝ → ℝ} (hc : ContinuousOn F (Icc l h))
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo l h → (∀ t, 0 ≤ η t) →
      (∫ t in Icc l h, F t*deriv η t) ≤ 0) : F l ≤ F h := by
  by_contra! hbad
  let e := (F l-F h)/4
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨r,hr,hrF⟩ := Metric.continuousWithinAt_iff.mp (hc l ⟨le_rfl,hlh.le⟩) e he
  obtain ⟨s,hs,hsF⟩ := Metric.continuousWithinAt_iff.mp (hc h ⟨hlh.le,le_rfl⟩) e he
  let δ := min r (min s (h-l))/8
  have hδ : 0 < δ := div_pos (lt_min hr (lt_min hs (sub_pos.mpr hlh))) (by norm_num)
  have hrδ : 8*δ ≤ r := by dsimp [δ]; linarith only [min_le_left r (min s (h-l))]
  have hsδ : 8*δ ≤ s := by
    dsimp [δ]; linarith only [(min_le_right r (min s (h-l))).trans (min_le_left s (h-l))]
  have hhδ : 8*δ ≤ h-l := by
    dsimp [δ]; linarith only [(min_le_right r (min s (h-l))).trans (min_le_right s (h-l))]
  let a := l+δ
  let b := h-2*δ
  have ha : l < a := by dsimp [a]; linarith
  have hb : b+δ < h := by dsimp [b]; linarith
  have hab : a+δ < b := by dsimp [a,b]; linarith
  let T := fun z : ℝ => positiveSourceTimeTransition z δ
  let D := fun z : ℝ => deriv (T z)
  let η := fun t => T a t-T b t
  have hTs (z : ℝ) := positiveSourceTimeTransition_contDiff z δ
  have hd (t : ℝ) : deriv η t = D a t-D b t :=
    deriv_sub ((hTs a).differentiable (by simp) t) ((hTs b).differentiable (by simp) t)
  have hη0 (t : ℝ) : 0 ≤ η t := by
    apply sub_nonneg.mpr
    apply Real.smoothTransition.monotone
    exact div_le_div_of_nonneg_right (by dsimp [a,b]; linarith) hδ.le
  have hηK : tsupport η ⊆ Icc a (b+δ) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra ht'
    apply ht
    rcases lt_or_ge t a with hh | hh
    · simp only [η,T,positiveSourceTimeTransition_zero hδ hh.le,
        positiveSourceTimeTransition_zero hδ (by linarith : t ≤ b),sub_self]
    · have ht' : b+δ < t := lt_of_not_ge fun h' => ht' ⟨hh,h'⟩
      simp only [η,T,positiveSourceTimeTransition_one hδ (by linarith : a+δ ≤ t),
        positiveSourceTimeTransition_one hδ ht'.le,sub_self]
  have hweak := hw η ((hTs a).sub (hTs b))
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) hηK)
    (hηK.trans fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩) hη0
  let μ := volume.restrict (Icc l h)
  have hDc (z : ℝ) : Continuous (D z) := (contDiff_infty_iff_deriv.mp (hTs z)).2.continuous
  have hFi (z : ℝ) : Integrable (fun t => F t*D z t) μ :=
    (hc.mul (hDc z).continuousOn).integrableOn_compact isCompact_Icc
  have hDi (z : ℝ) : Integrable (D z) μ := (hDc z).continuousOn.integrableOn_compact isCompact_Icc
  have hD0 (z t : ℝ) : 0 ≤ D z t := positiveSourceTimeTransition_deriv_nonneg hδ
  have hleft : (F l-e)*(∫ t, D a t ∂μ) ≤ ∫ t, F t*D a t ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae ((hDi a).const_mul _) (hFi a)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    by_cases hx : t ∈ Icc a (a+δ)
    · have hn := hrF ht (show dist t l < r by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
        dsimp [a] at hx
        linarith [hx.2])
      rw [Real.dist_eq,abs_lt] at hn
      exact mul_le_mul_of_nonneg_right (by linarith [hn.1]) (hD0 a t)
    · simp only [D,T,positiveSourceTimeTransition_deriv_zero hδ hx,mul_zero,le_rfl]
  have hright : (∫ t, F t*D b t ∂μ) ≤ (F h+e)*(∫ t, D b t ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hFi b) ((hDi b).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    by_cases hx : t ∈ Icc b (b+δ)
    · have hn := hsF ht (show dist t h < s by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
        dsimp [b] at hx
        linarith [hx.1])
      rw [Real.dist_eq,abs_lt] at hn
      exact mul_le_mul_of_nonneg_right (by linarith [hn.2]) (hD0 b t)
    · simp only [D,T,positiveSourceTimeTransition_deriv_zero hδ hx,mul_zero,le_rfl]
  have ha1 : (∫ t, D a t ∂μ) = 1 :=
    positiveSourceTimeTransition_integral_deriv hδ ha.le (by linarith)
  have hb1 : (∫ t, D b t ∂μ) = 1 :=
    positiveSourceTimeTransition_integral_deriv hδ (by linarith) hb.le
  simp only [ha1,hb1,mul_one] at hleft hright
  simp_rw [hd,mul_sub] at hweak
  rw [integral_sub (hFi a) (hFi b)] at hweak
  dsimp only [e] at hleft hright
  linarith

end RicciFlow.VolumeDichotomy
