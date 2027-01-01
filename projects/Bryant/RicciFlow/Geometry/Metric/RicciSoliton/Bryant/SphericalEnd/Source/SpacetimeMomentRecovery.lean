/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalDissipationRows

/-! # Recovery of spacetime curvature energy from compactly supported tests -/
noncomputable section
open Set Filter MeasureTheory Bamler Topology
open scoped ENNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u v
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : MetricFlow.{v} (Iio (0 : ℝ))} (e : SliceCoordinates X G)

/-- A possibly infinite nonnegative moment of an original backward heat row. -/
def pastExtendedMean (r : Iio (0 : ℝ)) (q : X) (U : X → ℝ) (s : ℝ) : ℝ≥0∞ :=
  if hs : s < r then ∫⁻ x, ENNReal.ofReal (U x)
    ∂(backwardProbabilityIn e r q ⟨s,hs⟩ : Measure X) else ENNReal.ofReal (U q)

/-- Two applications of Fatou remove a spatial cutoff, even when finiteness
of the original curvature integral on an individual time slice is unknown. -/
theorem lintegral_pastExtendedMean_le_of_compact_tests [SigmaCompactSpace X]
    (r : Iio (0 : ℝ)) (q : X) {a b C : ℝ} (hab : a ≤ b) (hb : b < r) (U : X → ℝ)
    (h : ∀ n : ℕ, ∃ w : X → ℝ, Continuous w ∧ HasCompactSupport w ∧ (∀ x, 0 ≤ w x) ∧
      EqOn w U (compactCovering X n) ∧ ContinuousOn (pastTestMean e r q w) (Icc a b) ∧
      (∫ s in a..b, pastTestMean e r q w s) ≤ C) :
    (∫⁻ s in Ioc a b, pastExtendedMean e r q U s) ≤ ENNReal.ofReal C := by
  choose w hcont hs hw he htime hbound using h
  let W := fun n s => ENNReal.ofReal (pastTestMean e r q (w n) s)
  have hm (n : ℕ) : AEMeasurable (W n) (volume.restrict (Ioc a b)) :=
    ((htime n).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc |>.ennreal_ofReal
  have hfat := lintegral_liminf_le' (μ := volume.restrict (Ioc a b)) (u := atTop) hm
  apply le_trans (b := ∫⁻ s in Ioc a b, liminf (fun n => W n s) atTop)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs'
    have hsr := hs'.2.trans_lt hb
    let μ := (backwardProbabilityIn e r q ⟨s,hsr⟩ : Measure X)
    have hsp := lintegral_liminf_le (μ := μ) (u := atTop)
      (f := fun n x => ENNReal.ofReal (w n x)) (fun n => (hcont n).measurable.ennreal_ofReal)
    have hlim (x : X) : liminf (fun n => ENNReal.ofReal (w n x)) atTop = ENNReal.ofReal (U x) := by
      obtain ⟨N,hN⟩ := exists_mem_compactCovering x
      apply Tendsto.liminf_eq
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_ge_atTop N] with n hn
      exact congrArg ENNReal.ofReal (he n (compactCovering_subset X hn hN))
    have heq (n : ℕ) : (∫⁻ x, ENNReal.ofReal (w n x) ∂μ) = W n s := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((hcont n).integrable_of_hasCompactSupport (hs n))
        (Eventually.of_forall (hw n))]
      simp only [W,pastTestMean,dite_eq_left hsr,μ]
    simpa only [pastExtendedMean,dite_eq_left hsr,hlim,heq] using hsp
  apply hfat.trans
  apply liminf_le_of_frequently_le' (Frequently.of_forall ?_)
  intro n
  have hi := (htime n).intervalIntegrable_of_Icc (μ := volume) hab
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] pastTestMean e r q (w n) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs'
    rw [pastTestMean,dite_eq_left (hs'.2.trans_lt hb)]
    exact integral_nonneg (hw n)
  have h' := hbound n
  rw [intervalIntegral.integral_of_le hab] at h'
  exact (ofReal_integral_eq_lintegral_ofReal hi.1 hnn).symm.le.trans (ENNReal.ofReal_le_ofReal h')

/-- Continuity of any given compact nonnegative test on a physical closed
strict-past interval, without extending source coordinates beyond their domain. -/
theorem continuousOn_pastTestMean (r : Iio (0 : ℝ)) (q : X) (w : X → ℝ) {a b : ℝ} (hb : b < r)
    (hcont : Continuous (fun s : Iio (r:ℝ) =>
       ∫ x, w x ∂(backwardProbabilityIn e r q s : Measure X))) :
    ContinuousOn (pastTestMean e r q w) (Icc a b) := by
  have hc : Continuous (fun s : Iio (r:ℝ) => pastTestMean e r q w s) := by
    convert hcont using 1
    funext s
    exact dite_eq_left s.property
  have h : ContinuousOn (pastTestMean e r q w) (Iio (r:ℝ)) :=
    continuousOn_iff_continuous_domRestrict.mpr hc
  exact h.mono (fun _ h => h.2.trans_lt hb)

/-- Vanishing of a nonnegative spacetime energy controlled by reciprocal
elapsed time, with no restriction on how the moving poles are chosen. -/
theorem tendsto_zero_of_reciprocal_time_bound {ι : Type*} {l : Filter ι}
    {v : ι → ℝ≥0∞} {τ : ι → ℝ} (ht : Tendsto τ l atTop)
    (h : ∀ᶠ i in l, v i ≤ ENNReal.ofReal (2 / τ i)) : Tendsto v l (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _
    (Eventually.of_forall fun _ => bot_le) h
  change Tendsto (fun i => ENNReal.ofReal (2 / τ i)) l (𝓝 (0 : ℝ≥0∞))
  have hh : Tendsto (fun i => 2 / τ i) l (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop ht
  simpa only [ENNReal.ofReal_zero,Function.comp_def] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh

end BryantBlueprint.SphericalEnd
