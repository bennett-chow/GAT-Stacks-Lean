/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftCorrespondenceCore

/-! # The pole kernels under the slice identifications

Bamler III, arXiv:2009.03243v2, `subsec_setup_limit` (l.4471–4480).

`ShiftCorr.isos` pushes the distinguished conjugate heat flows of the shifted family to the
rescalings of the backward kernels of the poles in `𝔉 ∘ κ (· + N)`:

* `ShiftCorr.row_kernel_eq`: for the rows, both are `K(y, T; ·, T + t) dg_{T + t}`;
* `ShiftCorr.limit_kernel_eq`: for the limit, both are `ν_{x₁; T + t}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.Correspondence
open scoped NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure.ShiftCorr

open SmoothSeq NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
  (κ : ℕ → ℕ) (T : ℝ) (N : ℕ)
  (X₀ : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
  (hX₀T : ((X₀ none).time : ℝ) = T)
  (hT : ∀ k, T ∈ limitTimes (L.toSmoothSeq.T (κ (k + N))))

omit [NeZero n] in
theorem parabolicRescaleEquiv_symm_apply' {I : Set ℝ} (F : MetricFlow.{0} I) (c : ℝ≥0) [NeZero c]
    (t₀ : ℝ) (t' : parabolicTimes I c t₀) (z : (F.parabolicRescale c t₀).Slice t') :
    (F.parabolicRescaleEquiv c t₀ t').symm z = z.val :=
  rfl

theorem isos_some_slice (k : ℕ) (s : (newPair L κ T N X₀ hX₀T hT (some k)).times)
    (x : (newPair L κ T N X₀ hX₀T hT (some k)).flow.Slice s) :
    (isos L κ T N X₀ hX₀T hT (some k)).slice s x =
      (rowIso (rows L κ T N X₀ hT k) (newPair_times_subset L κ T N X₀ hX₀T hT (some k))).slice
        s x :=
  rfl

include hX₀T in
/-- **The row pole kernels under `isos`.** -/
theorem row_kernel_eq (k : ℕ) (hm : ((X₀ (some (κ (k + N)))).time : ℝ) = T) (t : ℝ)
    (h₁ : t ∈ (newPair L κ T N X₀ hX₀T hT (some k)).times)
    (h₂ : t ∈ parabolicTimes ((pairFamily L.toSmoothSeq Tinf L.limit (some (κ (k + N)))).times ∩
      Iio ((X₀ (some (κ (k + N)))).time : ℝ)) 1 (-T)) :
    @Eq (Measure (((pairFamily L.toSmoothSeq Tinf L.limit (some (κ (k + N)))).flow.parabolicRescale
        1 (-T)).Slice ⟨t, newPair_times_subset L κ T N X₀ hX₀T hT (some k) h₁⟩))
      (((isos L κ T N X₀ hX₀T hT (some k)).mapConjugateHeatFlow
        (newPair L κ T N X₀ hX₀T hT (some k)).conjugate).probability ⟨t, h₁⟩).toMeasure
      ((((pairFamily L.toSmoothSeq Tinf L.limit (some (κ (k + N)))).flow.kernelFlowFrom
        (X₀ (some (κ (k + N)))).time (X₀ (some (κ (k + N)))).point inter_subset_left
        fun _ hs => hs.2.le).parabolicRescale _ 1 (-T)).probability ⟨t, h₂⟩).toMeasure := by
  set m := κ (k + N)
  set F := (pairFamily L.toSmoothSeq Tinf L.limit (some m)).flow
  set t' : parabolicTimes (pairFamily L.toSmoothSeq Tinf L.limit (some m)).times 1 (-T) :=
    ⟨t, newPair_times_subset L κ T N X₀ hX₀T hT (some k) h₁⟩
  have hemb := (ConjugateHeatFlow.restrictSupport_measurableEmbedding (L.toSmoothSeq.μ m)
      (parabolicPreTime t')).comp (F.parabolicRescaleEquiv 1 (-T) t').symm.measurableEmbedding
  apply hemb.map_injective
  have hle : parabolicPreTime t' ≤ (X₀ (some m)).time := by
    change (t - -T) / ((1 : ℝ≥0) : ℝ) ^ 2 ≤ ((X₀ (some m)).time : ℝ)
    have := h₂.2
    change (t - -T) / ((1 : ℝ≥0) : ℝ) ^ 2 < ((X₀ (some m)).time : ℝ) at this
    exact this.le
  have hk2 := metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected (L.toSmoothSeq.T m))
    (L.toSmoothSeq.isRicciFlowOn m) (L.toSmoothSeq.isKernel m) (s := parabolicPreTime t')
    (t := (X₀ (some m)).time) hle (X₀ (some m)).point.val
  have hle' : parabolicPreTime t' ≤ (⟨T, hT k⟩ : limitTimes (L.toSmoothSeq.T m)) := by
    exact (show (parabolicPreTime t' : ℝ) ≤ ((X₀ (some m)).time : ℝ) from hle).trans_eq hm
  have hkT := metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected (L.toSmoothSeq.T m))
    (L.toSmoothSeq.isRicciFlowOn m) (L.toSmoothSeq.isKernel m) (s := parabolicPreTime t')
    (t := ⟨T, hT k⟩) hle' (X₀ (some m)).point.val
  have hmid : conjugateKernelMeasure (L.toSmoothSeq.g m) (L.toSmoothSeq.K m)
      ((⟨T, hT k⟩ : limitTimes (L.toSmoothSeq.T m)) : ℝ) (X₀ (some m)).point.val
        ((parabolicPreTime t' : ℝ)) =
      conjugateKernelMeasure (L.toSmoothSeq.g m) (L.toSmoothSeq.K m)
      ((X₀ (some m)).time : ℝ) (X₀ (some m)).point.val ((parabolicPreTime t' : ℝ)) := by
    rw [hm]
  refine Eq.trans (b := (L.toSmoothSeq.rowFlow m).kernel (parabolicPreTime t') (X₀ (some m)).time
    hle (X₀ (some m)).point.val) ?_ (Eq.symm ?_)
  · have e2 := rowIso_map_conjugate (rows L κ T N X₀ hT k)
      (newPair_times_subset L κ T N X₀ hX₀T hT (some k)) ⟨t, h₁⟩
    have e := coreVal_map_mu (rows L κ T N X₀ hT k)
      (newPair_times_subset L κ T N X₀ hX₀T hT (some k)) ⟨t, h₁⟩ hle'
    exact (e2.trans e).trans (hkT.trans (hmid.trans hk2.symm))
  · rw [ConjugateHeatFlow.parabolicRescale_probability, ProbabilityMeasure.toMeasure_map]
    refine (Measure.map_map hemb.measurable (MeasurableEquiv.measurable _)).trans ?_
    exact ofConjugateHeatFlowSupport_map_kernel (L.toSmoothSeq.μ m) (parabolicPreTime t')
      (X₀ (some m)).time hle (X₀ (some m)).point

include hX₀T in
/-- **The limit pole kernel under `isos`.** -/
theorem limit_kernel_eq (t : ℝ) (h₁ : t ∈ (newPair L κ T N X₀ hX₀T hT none).times)
    (h₂ : t ∈ parabolicTimes ((pairFamily L.toSmoothSeq Tinf L.limit none).times ∩
      Iio ((X₀ none).time : ℝ)) 1 (-T)) :
    @Eq (Measure (((pairFamily L.toSmoothSeq Tinf L.limit none).flow.parabolicRescale
        1 (-T)).Slice ⟨t, newPair_times_subset L κ T N X₀ hX₀T hT none h₁⟩))
      (((isos L κ T N X₀ hX₀T hT none).mapConjugateHeatFlow
        (newPair L κ T N X₀ hX₀T hT none).conjugate).probability ⟨t, h₁⟩).toMeasure
      ((((pairFamily L.toSmoothSeq Tinf L.limit none).flow.kernelFlowFrom
        (X₀ none).time (X₀ none).point inter_subset_left
        fun _ hs => hs.2.le).parabolicRescale _ 1 (-T)).probability ⟨t, h₂⟩).toMeasure := by
  set F := L.limit.flow
  set t' : parabolicTimes L.limit.times 1 (-T) :=
    ⟨t, newPair_times_subset L κ T N X₀ hX₀T hT none h₁⟩
  have hemb := (F.parabolicRescaleEquiv 1 (-T) t').symm.measurableEmbedding
  apply hemb.map_injective
  have hle : parabolicPreTime t' ≤ (X₀ none).time := by
    have := h₂.2
    change (t - -T) / ((1 : ℝ≥0) : ℝ) ^ 2 < ((X₀ none).time : ℝ) at this
    exact this.le
  refine Eq.trans (b := F.kernel (parabolicPreTime t') (X₀ none).time hle (X₀ none).point) ?_
    (Eq.symm ?_)
  · rw [FlowIsometry.mapConjugateHeatFlow_probability]
    refine (Measure.map_map hemb.measurable
      ((isos L κ T N X₀ hX₀T hT none).measurable_slice _)).trans ?_
    let Q := L.limit.pointedPast (X₀ none).time (X₀ none).point
    let s : Q.times := ⟨parabolicPreTime t', h₂⟩
    change Measure.map _ ((Q.conjugate.probability s).toMeasure.map
          (Q.flow.parabolicRescaleEquiv 1 (-T) ⟨t, h₁.2⟩)) = _
    refine (Measure.map_map
      (hemb.measurable.comp ((isos L κ T N X₀ hX₀T hT none).measurable_slice _))
      (MeasurableEquiv.measurable _)).trans ?_
    exact L.limit.map_pointedPast_probability (X₀ none).time (X₀ none).point s
  · rw [ConjugateHeatFlow.parabolicRescale_probability, ProbabilityMeasure.toMeasure_map]
    refine (Measure.map_map hemb.measurable (MeasurableEquiv.measurable _)).trans ?_
    exact Measure.map_id

end RicciFlow.Bamler.Structure.ShiftCorr
