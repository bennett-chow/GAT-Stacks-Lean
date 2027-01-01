/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftCorrespondence
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftCorrespondenceKernel
import RicciFlow.Bamler.Structure.MetricFlowRescaleFutureContinuous

/-! # Convergence on compacts within the shifted correspondence

Bamler III, arXiv:2009.03243v2, `subsec_setup_limit` (l.4471–4480).

`shiftCorrCompacts` proves `ShiftCorrCompactsStatement`: on `[a, b] ⊆ (-(T_∞ - |T|), 0)` the
distance within `ShiftCorr.corr` is the distance within the rescaled truncation of
`𝔉 ∘ κ (· + N)` of the rescaled pole kernels (`ShiftCorr.row_kernel_eq`,
`ShiftCorr.limit_kernel_eq`), which is the distance of the hypothesis on `[a + T, b + T]`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.Correspondence
open scoped NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

open ShiftCorr SmoothSeq NoncollapsedRFLimit

theorem ShiftCorr.mem_parabolicTimes_one {X : Set ℝ} {s T : ℝ} :
    s ∈ parabolicTimes X 1 (-T) ↔ T + s ∈ X := by
  change (s - -T) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ X ↔ _
  rw [preTime_one]

/-- **`ShiftCorrCompactsStatement`.** -/
theorem shiftCorrCompacts : ShiftCorrCompactsStatement := by
  intro n _ Y₀ τ₀ Tinf L κ hκ T N X₀ hX₀T hNt hT hkern a b hab
  have hT' := T_mem L T X₀ hX₀T
  have hab' : Icc a b ⊆ limitTimes (Tinf - ENNReal.ofReal (-T)) := hab
  have hA : ∀ s, s ∈ limitTimes (Tinf - ENNReal.ofReal (-T)) ↔
      T + s ∈ limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ)) := by
    intro s
    rw [hX₀T]
    constructor
    · intro hs
      obtain ⟨h1, h2⟩ := mem_limitTimes_shift hT' hs
      exact ⟨h1, L.fullyDefined h1, h2⟩
    · rintro ⟨h1, -, h2⟩
      simpa using sub_mem_limitTimes_shift hT' h1 h2
  refine ⟨by rw [sdiff_eq_empty.2 hab']; exact measure_empty, ?_, ?_⟩
  · by_cases hle : a ≤ b
    · have ha := (mem_limitTimes_shift hT' (hab' ⟨le_rfl, hle⟩)).1
      have htend : Tendsto (fun k => L.toSmoothSeq.T (κ (k + N))) atTop (𝓝 Tinf) :=
        L.T_tendsto.comp (hκ.tendsto_atTop.comp (tendsto_add_atTop_nat N))
      filter_upwards [htend.eventually (lt_mem_nhds ha.2)] with k hk
      refine ⟨fun s hs => ?_, fun s hs => by simp at hs⟩
      obtain ⟨h1, h2⟩ := mem_limitTimes_shift hT' (hab' hs)
      refine ((rows L κ T N X₀ hT k).mem_limitTimes_iff s).2 ⟨⟨h1.1, ?_⟩, h2⟩
      exact lt_of_le_of_lt
        (ENNReal.ofReal_le_ofReal (show -(T + s) ≤ -(T + a) by linarith [hs.1])) hk
    · exact Eventually.of_forall fun k =>
        ⟨fun s hs => (hle (hs.1.trans hs.2)).elim, fun s hs => by simp at hs⟩
  · have hsub : Icc (a + T) (b + T) ⊆ limitTimes Tinf := fun u hu => by
      have hu' : u - T ∈ Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have := (mem_limitTimes_shift hT' (hab' hu')).1
      rwa [add_sub_cancel] at this
    refine (hkern (a + T) (b + T) hsub).congr fun k => ?_
    have hm : ((X₀ (some (κ (k + N)))).time : ℝ) = T :=
      hNt _ ((Nat.le_add_left N k).trans (hκ.id_le _))
    have hS : ∀ o : Option ℕ, (newPair L κ T N X₀ hX₀T hT o).times =
        parabolicTimes ((pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (k + N))).times ∩
          Iio ((X₀ (o.map fun k => κ (k + N))).time : ℝ)) 1 (-T) := by
      rintro (_ | k')
      · ext s
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        have h' := mem_parabolicTimes_one.1 h
        exact (hA s).2 ⟨L.limit.subset h'.1, h'⟩
      · ext s
        have hm' : ((X₀ (some (κ (k' + N)))).time : ℝ) = T :=
          hNt _ ((Nat.le_add_left N k').trans (hκ.id_le _))
        rw [show s ∈ (newPair L κ T N X₀ hX₀T hT (some k')).times ↔ _ from
          (rows L κ T N X₀ hT k').mem_limitTimes_iff s, mem_parabolicTimes_one]
        change _ ↔ T + s ∈ limitTimes (L.toSmoothSeq.T (κ (k' + N))) ∩
          Iio ((X₀ (some (κ (k' + N)))).time : ℝ)
        rw [hm']
        rfl
    have hB : limitTimes (Tinf - ENNReal.ofReal (-T)) =
        parabolicTimes (limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ))) 1 (-T) := by
      ext s
      rw [mem_parabolicTimes_one]
      exact hA s
    have hK : limitTimes (Tinf - ENNReal.ofReal (-T)) ∩ Icc a b =
        parabolicTimes ((limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ))) ∩
          Icc (a + T) (b + T)) 1 (-T) := by
      ext s
      rw [mem_parabolicTimes_one, mem_inter_iff, mem_inter_iff, hA s, mem_Icc, mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by linarith, by linarith⟩
    symm
    rw [empty_inter, corr, fDistanceWithin_restrictTime_transportFlowIsometry]
    refine (fDistanceWithin_truncate_congr (rescaled L κ T N)
      (newPair_times_subset L κ T N X₀ hX₀T hT)
      (fun o => parabolicTimes_mono (inter_subset_left :
        (pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (k + N))).times ∩
          Iio ((X₀ (o.map fun k => κ (k + N))).time : ℝ) ⊆ _))
      (limitTimes_shift_subset hT')
      (parabolicTimes_mono (inter_subset_left :
        limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ)) ⊆ limitTimes Tinf))
      inter_subset_left
      (parabolicTimes_mono (inter_subset_left :
        (limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ))) ∩ Icc (a + T) (b + T) ⊆
          limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ))))
      hS hB hK (some k) none _ _
      (((pairFamily L.toSmoothSeq Tinf L.limit (some (κ (k + N)))).flow.kernelFlowFrom
        (X₀ (some (κ (k + N)))).time (X₀ (some (κ (k + N)))).point inter_subset_left
        fun _ hs => hs.2.le).parabolicRescale _ 1 (-T))
      ((L.limit.flow.kernelFlowFrom (X₀ none).time (X₀ none).point inter_subset_left
        fun _ hs => hs.2.le).parabolicRescale _ 1 (-T))
      (fun t h₁ h₂ => row_kernel_eq L κ T N X₀ hX₀T hT k hm t h₁ h₂)
      (fun t h₁ h₂ => limit_kernel_eq L κ T N X₀ hX₀T hT t h₁ h₂)).trans ?_
    refine (fDistanceWithin_rescale_truncate 1 (-T) (L.C.reindex (Option.map fun k => κ (k + N)))
      (fun o => (pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (k + N))).times ∩
        Iio ((X₀ (o.map fun k => κ (k + N))).time : ℝ))
      (fun _ => inter_subset_left)
      (inter_subset_left : limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ)) ⊆
        limitTimes Tinf)
      (inter_subset_left : (limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ))) ∩
        Icc (a + T) (b + T) ⊆ limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ)))
      (some k) none _ _).trans ?_
    rw [ENNReal.coe_one, one_mul]

/-- **`NoncollapsedRFLimitShiftCorrespondenceStatement` over the transfer child.** -/
theorem noncollapsedRFLimitShiftCorrespondence_of_transfer (htr : ShiftCorrTransferStatement) :
    NoncollapsedRFLimitShiftCorrespondenceStatement :=
  noncollapsedRFLimitShiftCorrespondence_of_children shiftCorrCompacts htr

/-- **`NoncollapsedRFLimitShiftLimitStatement` over the transfer child.** -/
theorem noncollapsedRFLimitShiftLimit_of_transfer (htr : ShiftCorrTransferStatement) :
    NoncollapsedRFLimitShiftLimitStatement :=
  noncollapsedRFLimitShiftLimit_of_children metricFlowRescaleFutureContinuous
    (noncollapsedRFLimitShiftCorrespondence_of_transfer htr)

end RicciFlow.Bamler.Structure
