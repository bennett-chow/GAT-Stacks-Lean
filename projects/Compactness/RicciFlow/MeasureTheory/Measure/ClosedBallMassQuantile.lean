/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.ThresholdSupremum
import RicciFlow.MeasureTheory.Measure.ClosedBallMass
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.NormNum

/-!
# The normalized closed-ball mass quantile
-/

open MeasureTheory Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u v

namespace MeasureTheory.ProbabilityMeasure
/-- The greatest threshold at most one for which the points with smaller closed-ball
mass have probability at most epsilon. Capping thresholds at one resolves the
epsilon-one endpoint. -/
noncomputable def closedBallMassQuantile {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (r : ℝ) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  sSup {b : ℝ≥0∞ | b ≤ 1 ∧
    (μ : Measure X) {x | (μ : Measure X) (closedBall x r) < b} ≤ ε}
/-- The normalized quantile is at most one. -/
theorem closedBallMassQuantile_le_one
    {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (r : ℝ) (ε : ℝ≥0∞) :
    closedBallMassQuantile μ r ε ≤ 1 :=
  sSup_le (fun _ h => h.1)
/-- The supremum defining the normalized quantile is attained. -/
theorem measure_low_closedBallMassQuantile_le
    {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (r : ℝ) (ε : ℝ≥0∞) :
    (μ : Measure X) {x | (μ : Measure X) (closedBall x r) <
      closedBallMassQuantile μ r ε} ≤ ε := by
  apply measure_lt_sSup_le
  · exact ⟨0, by simp⟩
  · exact fun _ hb => hb.2
/-- A threshold at most one lies below the quantile exactly when its low-mass region
has probability at most epsilon. -/
theorem le_closedBallMassQuantile_iff
    {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (r : ℝ) (ε : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≤ 1) :
    b ≤ closedBallMassQuantile μ r ε ↔
      (μ : Measure X) {x | (μ : Measure X) (closedBall x r) < b} ≤ ε := by
  constructor
  · intro h
    exact (measure_mono (fun _ hx => hx.trans_le h)).trans
      (measure_low_closedBallMassQuantile_le μ r ε)
  · intro h
    exact le_sSup ⟨hb, h⟩
/-- The quantile increases when either the radius or permitted exceptional mass increases. -/
theorem closedBallMassQuantile_mono
    {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) {r R : ℝ} (hr : r ≤ R)
    {ε δ : ℝ≥0∞} (hε : ε ≤ δ) :
    closedBallMassQuantile μ r ε ≤ closedBallMassQuantile μ R δ := by
  apply (le_closedBallMassQuantile_iff μ R δ
    (closedBallMassQuantile_le_one μ r ε)).mpr
  apply (measure_mono (fun x hx => ?_)).trans
    ((measure_low_closedBallMassQuantile_le μ r ε).trans hε)
  exact (measure_mono (closedBall_subset_closedBall hr)).trans_lt hx
/-- The normalized quantile at exceptional mass one equals one. -/
theorem closedBallMassQuantile_one
    {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (r : ℝ) :
    closedBallMassQuantile μ r 1 = 1 := by
  apply le_antisymm (closedBallMassQuantile_le_one μ r 1)
  apply (le_closedBallMassQuantile_iff μ r 1 le_rfl).mpr
  exact prob_le_one
/-- Below exceptional mass one, normalization agrees with the unrestricted positive
threshold supremum. -/
theorem closedBallMassQuantile_eq_unrestricted_of_lt_one
    {X : Type u} [MetricSpace X]
    [MeasurableSpace X] (μ : ProbabilityMeasure X) (r : ℝ)
    {ε : ℝ≥0∞} (hε : ε < 1) :
    closedBallMassQuantile μ r ε =
      sSup {b : ℝ≥0∞ | 0 < b ∧
        (μ : Measure X) {x | (μ : Measure X) (closedBall x r) < b} ≤ ε} := by
  apply le_antisymm
  · apply sSup_le
    intro b hb
    by_cases hb0 : b = 0
    · subst b
      exact bot_le
    · exact le_sSup ⟨pos_iff_ne_zero.mpr hb0,hb.2⟩
  · apply sSup_le
    intro b hb
    apply le_sSup
    refine ⟨?_,hb.2⟩
    by_contra h
    have h1 : 1 < b := lt_of_not_ge h
    have heq : {x : X | (μ : Measure X) (closedBall x r) < b} = univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact prob_le_one.trans_lt h1
    have hm := hb.2
    rw [heq, measure_univ] at hm
    exact (not_le_of_gt hε) hm
/-- Almost every point has positive mass in every fixed positive-radius closed ball. -/
theorem ae_pos_measure_closedBall
    {X : Type u} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂(μ : Measure X), 0 < (μ : Measure X) (closedBall x r) := by
  filter_upwards [(μ : Measure X).support_mem_ae] with x hx
  exact ((Measure.mem_support_iff_forall x).mp hx (ball x r)
    (ball_mem_nhds x hr)).trans_le (measure_mono ball_subset_closedBall)
/-- For a positive radius, the probability of points with ball mass below b tends
to zero as positive b tends to zero. -/
theorem tendsto_measure_low_closedBall_mass_zero
    {X : Type u} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun b : ℝ≥0∞ =>
      (μ : Measure X) {x | (μ : Measure X) (closedBall x r) < b})
      (𝓝[>] 0) (𝓝 0) := by
  have hm (b : ℝ≥0∞) :
      MeasurableSet {x : X | (μ : Measure X) (closedBall x r) < b} :=
    (((upperSemicontinuous_measure_closedBall r).isOpen_preimage b).preimage
      (continuous_const.prodMk continuous_id)).measurableSet
  have ht := tendsto_measure_biInter_gt (μ := (μ : Measure X)) (a := (0 : ℝ≥0∞))
    (s := fun b : ℝ≥0∞ => {x | (μ : Measure X) (closedBall x r) < b})
    (fun b _ => (hm b).nullMeasurableSet)
    (fun i j _ hij x hx => hx.trans_le hij)
    ⟨1, by norm_num, measure_ne_top _ _⟩
  have heq : (⋂ b > (0 : ℝ≥0∞), {x | (μ : Measure X) (closedBall x r) < b}) =
      {x | (μ : Measure X) (closedBall x r) = 0} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      by_contra hn
      exact (lt_irrefl _ (h _ (pos_iff_ne_zero.mpr hn)))
    · intro h b hb
      rwa [h]
  have hz : (μ : Measure X) {x | (μ : Measure X) (closedBall x r) = 0} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_pos_measure_closedBall μ hr] with x hx
    exact hx.ne'
  change Tendsto (fun b : ℝ≥0∞ =>
    (μ : Measure X) {x | (μ : Measure X) (closedBall x r) < b}) (𝓝[>] 0)
    (𝓝 ((μ : Measure X) (⋂ b > (0 : ℝ≥0∞),
      {x | (μ : Measure X) (closedBall x r) < b}))) at ht
  rwa [heq, hz] at ht
/-- A positive radius and positive exceptional mass give a positive quantile. -/
theorem closedBallMassQuantile_pos
    {X : Type u} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) {r : ℝ} (hr : 0 < r) {ε : ℝ≥0∞} (hε : 0 < ε) :
    0 < closedBallMassQuantile μ r ε := by
  have h := (tendsto_measure_low_closedBall_mass_zero μ hr).eventually (isOpen_Iio.mem_nhds hε)
  have hlt : ∀ᶠ b : ℝ≥0∞ in 𝓝[>] 0, b < 1 :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num))
  have hpos : ∀ᶠ b : ℝ≥0∞ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  obtain ⟨b, hbmass, hbpos, hbone⟩ := (h.and (hpos.and hlt)).exists
  exact hbpos.trans_le ((le_closedBallMassQuantile_iff μ r ε hbone.le).mpr hbmass.le)
/-- Isometric pushforward preserves the normalized quantile. -/
theorem closedBallMassQuantile_map_isometry
    {X : Type u} {Y : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) {f : X → Y} (hf : Isometry f) (r : ℝ) (ε : ℝ≥0∞) :
    closedBallMassQuantile (μ.map f) r ε = closedBallMassQuantile μ r ε := by
  unfold closedBallMassQuantile
  congr 1
  ext b
  simp only [mem_ofPred_eq, measure_low_closedBall_mass_map_isometry μ hf]
end MeasureTheory.ProbabilityMeasure
