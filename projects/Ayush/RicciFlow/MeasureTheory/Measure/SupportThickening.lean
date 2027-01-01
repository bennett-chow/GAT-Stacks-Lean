/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening
/-! # Full-support transfer for neighborhoods of large sets
A fixed positive thickening eventually contains almost every support point of a
measure whose complementary mass tends to zero. This transfers mass to any finite
measure carried by that support, without absolute continuity.
-/
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory
/-- Vanishing complementary mass transfers after any fixed positive thickening to a finite
measure almost everywhere carried by the reference support. The sets need not be measurable. -/
theorem tendsto_measure_compl_thickening_of_support
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ]
    (hsupport : ∀ᵐ x ∂μ, x ∈ ν.support)
    (l : Filter ι) [l.IsCountablyGenerated] (W : ι → Set X)
    (hW : Tendsto (fun i => ν (W i)ᶜ) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i => μ (Metric.thickening δ (W i))ᶜ) l (𝓝 0) := by
  have hpoint : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∈ Metric.thickening δ (W i) := by
    filter_upwards [hsupport] with x hx
    have hball : 0 < ν (Metric.ball x δ) :=
      (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hδ)
    filter_upwards [hW.eventually_lt_const hball] with i hi
    have hmeet : (Metric.ball x δ ∩ W i).Nonempty := by
      by_contra hempty
      have hsub : Metric.ball x δ ⊆ (W i)ᶜ := by
        intro y hy hW
        exact hempty ⟨y, hy, hW⟩
      exact not_le_of_gt hi (measure_mono hsub)
    obtain ⟨y, hy, hyW⟩ := hmeet
    exact Metric.mem_thickening_iff.mpr
      ⟨y, hyW, by simpa only [Metric.mem_ball, dist_comm] using hy⟩
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := μ)
    (F := fun i => (Metric.thickening δ (W i))ᶜ.indicator (fun _ => (1 : ℝ≥0∞)))
    (f := fun _ => 0) (fun _ => 1)
    (Eventually.of_forall fun _ =>
      measurable_const.indicator (Metric.isOpen_thickening.measurableSet.compl))
    (Eventually.of_forall fun i => Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.thickening δ (W i) <;> simp [hx])
    (by simp)
    (hpoint.mono fun x hx => (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr'
      (hx.mono fun i hi => by simp [hi]))
  simpa only [lintegral_indicator (Metric.isOpen_thickening.measurableSet.compl),
    lintegral_const, Measure.restrict_apply_univ, one_mul, lintegral_zero, zero_mul] using h

/-- Support inclusion supplies the almost-everywhere support condition in a Lindelof space. -/
theorem tendsto_measure_compl_thickening_of_support_subset
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [HereditarilyLindelofSpace X] (μ ν : Measure X) [IsFiniteMeasure μ]
    (hsupport : μ.support ⊆ ν.support)
    (l : Filter ι) [l.IsCountablyGenerated] (W : ι → Set X)
    (hW : Tendsto (fun i => ν (W i)ᶜ) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i => μ (Metric.thickening δ (W i))ᶜ) l (𝓝 0) :=
  tendsto_measure_compl_thickening_of_support μ ν
    ((show ∀ᵐ x ∂μ, x ∈ μ.support from μ.support_mem_ae).mono fun _ hx => hsupport hx) l W hW hδ
end MeasureTheory
