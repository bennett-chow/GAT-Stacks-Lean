/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.StarDimensionMinkowski
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # From local parabolic power covers to the star-Minkowski dimension

Bamler III, Theorem `Thm_SS_dimension_bound_limit` (a), supplies a
cover for each exponent above the critical exponent. The constants may
depend on the neighborhood and the exponent. -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow
open scoped ENNReal NNReal Topology
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} {F : MetricFlow I}

/-- An actual finite cover with a power-law cardinality controls the native
logarithmic covering ratio. A cover may be empty. -/
theorem starMinkowskiRatio_le_of_power_cover {S : Set F.SpaceTime} {r d s : ℝ≥0}
    (hr : 0 < r) (hr1 : r < 1) {K : ℝ} (hK : 0 < K)
    (hsmall : Real.log K ≤ ((s : ℝ) - d) * Real.log (1 / (r : ℝ)))
    (C : Finset F.SpaceTime) (ht : ∀ x ∈ C, (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I)
    (hcov : S ⊆ ⋃ x ∈ C, F.starBall x r) (hcount : (C.card : ℝ) ≤ K * (r : ℝ) ^ (-(d : ℝ))) :
    F.starMinkowskiRatio S r ≤ s := by
  have hc := starCoveringNumber_le_card C ht hcov
  have hfinite : F.starCoveringNumber S r ≠ ⊤ := ne_top_of_le_ne_top (by simp) hc
  let m := (F.starCoveringNumber S r).toNat
  have hm : m ≤ C.card := ENat.toNat_le_toNat hc (by simp)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hden := Real.log_pos ((one_lt_div hr').mpr (show (r : ℝ) < 1 by exact_mod_cast hr1))
  simp only [starMinkowskiRatio, hfinite, ite_false]
  change ENNReal.ofReal (Real.log (m : ℝ) / Real.log (1 / (r : ℝ))) ≤ s
  rw [← ENNReal.ofReal_coe_nnreal (p := s), ENNReal.ofReal_le_ofReal_iff s.coe_nonneg]
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · simp [hm0]
  · apply (div_le_iff₀ hden).mpr
    have hN : (m : ℝ) ≤ K * (r : ℝ) ^ (-(d : ℝ)) := (Nat.cast_le.mpr hm).trans hcount
    have hlog := Real.log_le_log (show (0 : ℝ) < m by exact_mod_cast hm0) hN
    rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hr' _).ne', Real.log_rpow hr'] at hlog
    rw [one_div, Real.log_inv] at hsmall ⊢
    linarith only [hsmall, hlog]

/-- Changing the constant in a power-law cover has zero effect on dimension.
Every smaller positive radius is tested on each defined local P-star region. -/
theorem starMinkowskiDim_le_of_local_power_covers {S : Set F.SpaceTime} (n : ℝ≥0)
    (hcover : ∀ (x : F.SpaceTime) (A Tm Tp : ℝ≥0) (hb : (x.time : ℝ) - Tm ∈ I),
      ∀ d : ℝ≥0, n < d → ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ≥0),
        ∃ C : Finset F.SpaceTime, (∀ y ∈ C, (y.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) ∧
          (S ∩ F.parabolicNeighborhood x A Tm Tp hb ⊆ ⋃ y ∈ C, F.starBall y r) ∧
          (C.card : ℝ) ≤ K * (r : ℝ) ^ (-(d : ℝ))) : F.starMinkowskiDim S ≤ n := by
  have hcoe : Tendsto (fun r : ℝ≥0 => (r : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      self_mem_nhdsWithin⟩
  have hlog : Tendsto (fun r : ℝ≥0 => Real.log (1 / (r : ℝ))) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hcoe))
  unfold starMinkowskiDim
  refine iSup_le fun x => iSup_le fun A => iSup_le fun Tm => iSup_le fun Tp => iSup_le fun hb => ?_
  by_contra! hlt
  obtain ⟨s, hns, hsl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hns' : n < s := by exact_mod_cast hns
  obtain ⟨d, hnd, hds⟩ := exists_between hns'
  have hpos : (0 : ℝ) < (s : ℝ) - d := sub_pos.mpr (by exact_mod_cast hds)
  obtain ⟨K, hK, hcovers⟩ := hcover x A Tm Tp hb d hnd
  apply hsl.not_ge
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < 1 from one_pos),
    hlog.eventually_ge_atTop (Real.log K / ((s : ℝ) - d)), hcovers] with r hr hlogr hrC
  obtain ⟨C, ht, hcov, hcount⟩ := hrC
  exact starMinkowskiRatio_le_of_power_cover hr.1 hr.2 hK
    (by simpa only [mul_comm ((s : ℝ) - d)] using (div_le_iff₀ hpos).mp hlogr) C ht hcov hcount

end RicciFlow.VolumeDichotomy
