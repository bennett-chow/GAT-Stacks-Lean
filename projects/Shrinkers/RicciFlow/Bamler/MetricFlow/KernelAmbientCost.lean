/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelAmbient
import RicciFlow.Bamler.MetricFlow.MeanDistance
import RicciFlow.MeasureTheory.Integral.GoodSetTail
import RicciFlow.MeasureTheory.Integral.SecondMomentTail
import RicciFlow.MeasureTheory.MetricVariance.LocalizedCenter
import RicciFlow.MeasureTheory.WassersteinOne.DiracMean
/-! # Quantitative total cost of cross-time metric ambients -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The average cross-distance above a good terminal point is bounded by concentration plus gluing
error. -/
theorem kernel_ambient_cost_le (F : MetricFlow I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t)
    {Z : Type*} [MetricSpace Z] (i : F.Slice s → Z) (j : F.Slice t → Z)
    (y : F.Slice t) {E : ℝ≥0∞}
    (hc : ∀ x, edist (i x) (j y) ≤
      wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability s t hst y) + E) :
    (∫⁻ x, edist (i x) (j y) ∂F.kernel s t hst y) ≤
      ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) + E := by
  have h := lintegral_le_metricMeanDistance_add
    (F.kernelProbability s t hst y) (F.kernelProbability s t hst y)
    (fun x => edist (i x) (j y)) hc
  have hv := hF s t hst y y
  simp only [edist_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] at hv
  exact h.trans (add_le_add ((metricMeanDistance_le_sqrt_metricVariance
    (F.kernel s t hst y) (F.kernel s t hst y)).trans
      (ENNReal.rpow_le_rpow hv (by positivity))) le_rfl)

/-- One good terminal point bounds the cost above every terminal point by cross-mean and terminal
distance. -/
theorem kernel_ambient_cost_le_cross_mean (F : MetricFlow I)
    (s t : I) (hst : s ≤ t) {Z : Type*} [MetricSpace Z]
    (i : F.Slice s → Z) (j : F.Slice t → Z) (hj : Isometry j)
    (y w : F.Slice t) {E : ℝ≥0∞}
    (hc : ∀ x, edist (i x) (j w) ≤
      wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability s t hst w) + E) :
    (∫⁻ x, edist (i x) (j y) ∂F.kernel s t hst y) ≤
      metricMeanDistance (F.kernel s t hst y) (F.kernel s t hst w) + E + edist w y := by
  have h := lintegral_le_metricMeanDistance_add
    (F.kernelProbability s t hst y) (F.kernelProbability s t hst w)
    (fun x => edist (i x) (j y)) (E := E + edist w y) (fun x => ?_)
  · change (∫⁻ x, edist (i x) (j y) ∂F.kernel s t hst y) ≤
      metricMeanDistance (F.kernel s t hst y) (F.kernel s t hst w) + (E + edist w y) at h
    simpa only [add_assoc] using h
  · calc
      _ ≤ edist (i x) (j w) + edist (j w) (j y) := edist_triangle _ _ _
      _ ≤ _ := by rw [hj.edist_eq, ← add_assoc]; exact add_le_add (hc x) le_rfl
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Spatial kernel contraction bounds the cost above a terminal point by twice its distance to a
good point. -/
theorem kernel_ambient_cost_le_twice_edist (F : MetricFlow I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t)
    {Z : Type*} [MetricSpace Z] (i : F.Slice s → Z) (j : F.Slice t → Z)
    (hj : Isometry j) (y w : F.Slice t) {E : ℝ≥0∞}
    (hc : ∀ x, edist (i x) (j w) ≤
      wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability s t hst w) + E) :
    (∫⁻ x, edist (i x) (j y) ∂F.kernel s t hst y) ≤
      ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) + E +
        2 * edist w y := by
  refine (F.kernel_ambient_cost_le_cross_mean s t hst i j hj y w hc).trans ?_
  calc
    _ ≤ (edist y w + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^
        (1 / (2 : ℝ))) + E + edist w y :=
      add_le_add (add_le_add (F.metricMeanDistance_kernel_le_edist_add hF s t hst y w)
        le_rfl) le_rfl
    _ = _ := by rw [edist_comm y w, two_mul]; ac_rfl
end Bamler.MetricFlow
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A good-set center controls the entire ambient cost by its second moment and the square root of
bad mass. -/
theorem kernel_ambient_total_cost_le (F : MetricFlow I) {H : ℝ≥0} {t : I}
    (hF : F.IsHConcentrated H) (μ : ProbabilityMeasure (F.Slice t))
    (s : I) (hst : s ≤ t) {Z : Type*} [MetricSpace Z]
    (i : F.Slice s → Z) (j : F.Slice t → Z) (hj : Isometry j)
    {S : Set (F.Slice t)} (hS : MeasurableSet S) (w : F.Slice t) (hw : w ∈ S)
    {E : ℝ≥0∞} (hc : ∀ x y, y ∈ S → edist (i x) (j y) ≤
      wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability s t hst y) + E) :
    (∫⁻ y, ∫⁻ x, edist (i x) (j y) ∂F.kernel s t hst y ∂(μ : Measure (F.Slice t))) ≤
      ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) + E +
        2 * (metricVariance (Measure.dirac w) μ) ^ (1 / (2 : ℝ)) *
          ((μ : Measure (F.Slice t)) Sᶜ) ^ (1 / (2 : ℝ)) := by
  have hb := lintegral_le_const_add_mul_setLIntegral (μ : Measure (F.Slice t)) hS
    (fun y => ∫⁻ x, edist (i x) (j y) ∂F.kernel s t hst y) (edist w)
    measurable_edist_right (k := 2)
    (fun y hy => F.kernel_ambient_cost_le hF s t hst i j y (fun x => hc x y hy))
    (fun y => F.kernel_ambient_cost_le_twice_edist hF s t hst i j hj y w
      (fun x => hc x w hw))
  refine hb.trans (add_le_add le_rfl ?_)
  rw [mul_assoc, metricVariance_dirac_left]
  exact mul_le_mul le_rfl
    (setLIntegral_le_lintegral_sq_rpow_half_mul (μ : Measure (F.Slice t))
      (f := edist w) measurable_edist_right Sᶜ) bot_le bot_le

/-- A good set of mass at least one half gives a total cost bound using only terminal self-
variance. -/
theorem kernel_ambient_total_cost_le_of_half_mass (F : MetricFlow I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) {s t : I} (hst : s ≤ t)
    (μ : ProbabilityMeasure (F.Slice t)) {Z : Type*} [MetricSpace Z]
    (i : F.Slice s → Z) (j : F.Slice t → Z) (hj : Isometry j)
    {S : Set (F.Slice t)} (hS : MeasurableSet S)
    (hmass : (1 / 2 : ℝ≥0∞) ≤ (μ : Measure (F.Slice t)) S)
    {E V : ℝ≥0∞} (hV : metricVariance (μ : Measure (F.Slice t)) μ ≤ V)
    (hc : ∀ x y, y ∈ S → edist (i x) (j y) ≤
      wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability s t hst y) + E) :
    (∫⁻ y, ∫⁻ x, edist (i x) (j y) ∂F.kernel s t hst y ∂(μ : Measure (F.Slice t))) ≤
      ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) + E +
        2 * (2 * V) ^ (1 / (2 : ℝ)) * ((μ : Measure (F.Slice t)) Sᶜ) ^ (1 / (2 : ℝ)) := by
  obtain ⟨w, hw, hvar⟩ := exists_mem_metricVariance_dirac_le_two_mul
    (μ : Measure (F.Slice t)) hmass
  refine (F.kernel_ambient_total_cost_le hF μ s hst i j hj hS w hw hc).trans ?_
  exact add_le_add le_rfl (mul_le_mul
    (mul_le_mul le_rfl (ENNReal.rpow_le_rpow
      (hvar.trans (mul_le_mul le_rfl hV bot_le bot_le)) (by positivity))
      bot_le bot_le) le_rfl bot_le bot_le)
end Bamler.MetricFlow
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The source neighborhood and variance hypotheses give a quantitative total cost tending to
zero. -/
theorem kernel_ambient_total_cost_thickening_le (F : MetricFlow I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) {s t : I} (hst : s ≤ t)
    (μ : ProbabilityMeasure (F.Slice t)) {Z : Type*} [MetricSpace Z]
    (i : F.Slice s → Z) (j : F.Slice t → Z) (hj : Isometry j)
    {W : Set (F.Slice t)} {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (htime : (t : ℝ) - s ≤ δ)
    (hmass : (μ : Measure (F.Slice t)) (Metric.thickening δ W)ᶜ ≤ ENNReal.ofReal δ)
    {V : ℝ≥0∞} (hV : metricVariance (μ : Measure (F.Slice t)) μ ≤ V)
    (hc : ∀ x y, y ∈ W → ENNReal.ofReal (dist (i x) (j y)) ≤
      wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability s t hst y) + ENNReal.ofReal δ) :
    (∫⁻ y, ∫⁻ x, edist (i x) (j y) ∂F.kernel s t hst y ∂(μ : Measure (F.Slice t))) ≤
      ENNReal.ofReal ((H : ℝ) * δ) ^ (1 / (2 : ℝ)) + ENNReal.ofReal (3 * δ) +
        2 * (2 * V) ^ (1 / (2 : ℝ)) * ENNReal.ofReal δ ^ (1 / (2 : ℝ)) := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ (μ : Measure (F.Slice t)) (Metric.thickening δ W) := by
    apply half_le_measure_of_compl_le_half _ Metric.isOpen_thickening.measurableSet
    exact hmass.trans (by simpa using ENNReal.ofReal_le_ofReal hδ)
  have hb := F.kernel_ambient_total_cost_le_of_half_mass hF hst μ i j hj
    Metric.isOpen_thickening.measurableSet hhalf hV
    (fun x y hy => by simpa only [edist_dist] using
      F.kernel_ambient_bound_on_thickening s t hst i j hj hc x y hy)
  refine hb.trans (add_le_add ?_ ?_)
  · exact add_le_add (ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htime H.coe_nonneg))
      (by positivity)) le_rfl
  · exact mul_le_mul le_rfl (ENNReal.rpow_le_rpow hmass (by positivity)) bot_le bot_le
end Bamler.MetricFlow
