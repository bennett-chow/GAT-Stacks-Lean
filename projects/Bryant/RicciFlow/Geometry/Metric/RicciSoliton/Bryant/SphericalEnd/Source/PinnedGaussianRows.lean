/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EventMassTransfer
import RicciFlow.MeasureTheory.Measure.UniformEventControl

/-! # Transfer between the rows of poles at bounded parabolic distance

The statement allows the terminal and earlier times and slice observations
to vary. In particular the common time gap may shrink to zero.
-/
noncomputable section
open Set Filter MeasureTheory Topology Bamler
open scoped Topology ENNReal
namespace Bamler.MetricFlow
universe u
variable {ι : Type*} {l : Filter ι} {I : ι → Set ℝ} (F : ∀ i, MetricFlow.{u} (I i))
  (s t : ∀ i, I i) (hst : ∀ i, s i < t i)
  {Z : Type*} [MeasurableSpace Z] (f : ∀ i, (F i).Slice (s i) → Z) (hf : ∀ i, Measurable (f i))

include hf

/-- Bounded distance in units of the square root of the time gap gives a
single small-event modulus in an arbitrary observation space. -/
theorem mapped_rows_event_control_of_bounded_parabolic_distance
    (x y : ∀ i, (F i).Slice (t i)) {C : ℝ}
    (hC : ∀ᶠ i in l, dist (x i) (y i) / Real.sqrt ((t i : ℝ) - s i) ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ i in l,
      ∀ A : Set Z, MeasurableSet A →
        (((F i).kernelProbability (s i) (t i) (hst i).le (x i)).map (f i) : Measure Z) A < δ →
        (((F i).kernelProbability (s i) (t i) (hst i).le (y i)).map (f i) : Measure Z) A ≤
          ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨a, ha⟩ := (tendsto_gaussianProfile_atBot.eventually (gt_mem_nhds hε)).exists
  refine ⟨ENNReal.ofReal (gaussianProfile (a - C)),
    ENNReal.ofReal_pos.mpr (gaussianProfile_mem_Ioo _).1, ?_⟩
  filter_upwards [hC] with i hi A hA hsmall
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hf i) hA] at hsmall ⊢
  let E := f i ⁻¹' A
  let K := (F i).kernel (s i) (t i) (hst i).le
  change K (x i) E < _ at hsmall
  change K (y i) E ≤ _
  have hlt : (K (y i)).real E < gaussianProfile a := by
    by_contra! h
    have hb := (F i).gaussianProfile_sub_dist_le_kernel_real
      (s i) (t i) (hst i) (hf i hA) (y i) (x i) h
    rw [dist_comm (y i) (x i)] at hb
    have hh := (strictMono_gaussianProfile.monotone (sub_le_sub_left hi a)).trans hb
    exact not_le_of_gt hsmall ((ENNReal.ofReal_le_ofReal hh).trans_eq
      (ofReal_measureReal (measure_ne_top _ _)))
  simpa only [ofReal_measureReal (measure_ne_top _ _)] using
    ENNReal.ofReal_le_ofReal (hlt.trans ha).le

/-- The limits of two observed kernel rows have precisely the same support,
including when one of the moving terminal poles is absent from the terminal
slice support of the pointed zoom. -/
theorem support_eq_of_bounded_parabolic_distance [MetricSpace Z] [BorelSpace Z] [l.NeBot]
    (x y : ∀ i, (F i).Slice (t i)) {C : ℝ}
    (hC : ∀ᶠ i in l, dist (x i) (y i) / Real.sqrt ((t i : ℝ) - s i) ≤ C)
    {μ ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => ((F i).kernelProbability (s i) (t i) (hst i).le (x i)).map (f i))
      l (𝓝 μ))
    (hν : Tendsto (fun i => ((F i).kernelProbability (s i) (t i) (hst i).le (y i)).map (f i))
      l (𝓝 ν)) : (μ : Measure Z).support = (ν : Measure Z).support := by
  apply Set.Subset.antisymm
  · apply ProbabilityMeasure.support_subset_of_tendsto_of_eventually_uniform_event_control
      _ _ hν hμ
    apply mapped_rows_event_control_of_bounded_parabolic_distance F s t hst f hf y x (C := C)
    simpa only [dist_comm] using hC
  · exact ProbabilityMeasure.support_subset_of_tendsto_of_eventually_uniform_event_control
      _ _ hμ hν (mapped_rows_event_control_of_bounded_parabolic_distance F s t hst f hf x y hC)

end Bamler.MetricFlow
