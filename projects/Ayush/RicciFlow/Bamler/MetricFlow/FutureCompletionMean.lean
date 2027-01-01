/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateCompletionVariance
import RicciFlow.Bamler.MetricFlow.ConjugateMeanDistance
/-!
# Mean distances of the extended conjugate flow on a future completion

For an actual future completion `C` of a metric flow `F` over `L` and an actual
conjugate probability flow `μ` on `F`, the extension `C.extendConjugate μ` has:

* exactly the old real mean distance at every old time;
* finite variance at every completed time when the old variances are finite;
* a completed mean that is continuous from the future at every newly added time
  (this is the future-continuity contract of Definition 4.15);
* consequently, at a new time where a prescribed function `D` agreeing with the old
  means is continuous, the completed mean is exactly `D`.

The declarations `extendConjugate_meanDistance_old`, `extendConjugate_variance_ne_top`,
`tendsto_extendConjugate_meanDistance_of_old_times`,
`extendConjugate_meanDistance_eq_of_continuousAt` and
`extendConjugate_meanDistance_eq_on_ambient` were promoted from main Codex's Section 7
WIP handoff (project notes), originally unaccepted;
independently re-elaborated and gated here. The within-the-future continuity
statement `continuousWithinAt_extendConjugate_meanDistance` is a strengthening of the
WIP sequence statement over old times, which is now derived from it.
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.FutureCompletion
universe u
variable {L I : Set ℝ} {F : MetricFlow.{u} L}

/-- The completed conjugate flow has exactly the old real mean distance at every old time. -/
theorem extendConjugate_meanDistance_old (C : FutureCompletion F)
    (μ : F.ConjugateHeatFlow) (t : L) :
    (C.extendConjugate μ).meanDistance ⟨t, subset_rightLimitClosure L t.2⟩ =
      μ.meanDistance t := by
  let e : F.Slice t ≃ᵢ C.flow.Slice ⟨t, subset_rightLimitClosure L t.2⟩ := C.embedding.slice t
  have hp : ((C.extendConjugate μ).probability ⟨t, subset_rightLimitClosure L t.2⟩ :
      Measure (C.flow.Slice ⟨t, subset_rightLimitClosure L t.2⟩)) =
      (μ.probability t : Measure (F.Slice t)).map e := C.extendConjugate_probability_old μ t
  unfold ConjugateHeatFlow.meanDistance
  rw [hp]
  exact congrArg ENNReal.toReal (metricMeanDistance_map_isometry _ _ e.isometry)

/-- Finite old variances give finite variance at EVERY completed time, using the
completion's own finite concentration constant and an old time in the future. -/
theorem extendConjugate_variance_ne_top (C : FutureCompletion F)
    (μ : F.ConjugateHeatFlow) (hfin : ∀ t, μ.variance t ≠ ∞)
    (s : rightLimitClosure L) : (C.extendConjugate μ).variance s ≠ ∞ := by
  obtain ⟨t, hst⟩ := exists_ge_of_mem_rightLimitClosure s.2
  let tC : rightLimitClosure L := ⟨t, subset_rightLimitClosure L t.2⟩
  have h := C.flow.variance_le C.concentrated (C.extendConjugate μ) (C.extendConjugate μ) s tC hst
  change (C.extendConjugate μ).variance s ≤ (C.extendConjugate μ).variance tC + _ at h
  rw [C.extendConjugate_variance_old μ t] at h
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin t, ENNReal.ofReal_ne_top⟩) h

/-- At a newly added time, the completed real mean distance is continuous from the
future, as a function on the whole completed time domain. This is the actual
future-continuity contract tested against the completed conjugate flow. -/
theorem continuousWithinAt_extendConjugate_meanDistance (C : FutureCompletion F)
    (μ : F.ConjugateHeatFlow) (hfin : ∀ t, μ.variance t ≠ ∞)
    (s : rightLimitClosure L) (hs : (s : ℝ) ∉ L) :
    ContinuousWithinAt (fun t => (C.extendConjugate μ).meanDistance t) (Ici s) s := by
  let J : Set ℝ := rightLimitClosure L ∩ Ici (s : ℝ)
  have hJ : J ⊆ rightLimitClosure L := inter_subset_left
  have hs₀ : (s : ℝ) ∈ J := ⟨s.2, mem_Ici.mpr le_rfl⟩
  let ν := (C.extendConjugate μ).restrict C.flow hJ
  have hc := C.futureContinuous s hs J Subset.rfl hs₀ ν
    (fun t => C.extendConjugate_variance_ne_top μ hfin ⟨t, t.2.1⟩)
  let ι : J → rightLimitClosure L := inclusion hJ
  have hrange : range ι = Ici s := by
    rw [range_inclusion]
    ext t
    exact ⟨fun h => h.2, fun h => ⟨t.2, h⟩⟩
  have hcomp : ContinuousAt (fun t => (C.extendConjugate μ).meanDistance (ι t)) ⟨s, hs₀⟩ := hc
  have hmap := (IsEmbedding.inclusion hJ).isInducing.map_nhds_eq (⟨s, hs₀⟩ : J)
  change Tendsto (fun t => (C.extendConjugate μ).meanDistance t) (𝓝[Ici s] (ι ⟨s, hs₀⟩))
    (𝓝 ((C.extendConjugate μ).meanDistance (ι ⟨s, hs₀⟩)))
  rw [← hrange, ← hmap]
  exact tendsto_map'_iff.mpr hcomp

/-- Old times approaching a NEW completed time from its future have real means
converging to the completed mean, using the actual future-continuity contract. -/
theorem tendsto_extendConjugate_meanDistance_of_old_times
    (C : FutureCompletion F) (μ : F.ConjugateHeatFlow) (hfin : ∀ t, μ.variance t ≠ ∞)
    (s : rightLimitClosure L) (hs : (s : ℝ) ∉ L)
    (t : ℕ → L) (hge : ∀ n, (s : ℝ) ≤ t n)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun n => μ.meanDistance (t n)) atTop
      (𝓝 ((C.extendConjugate μ).meanDistance s)) := by
  let tC : ℕ → rightLimitClosure L := fun n => ⟨t n, subset_rightLimitClosure L (t n).2⟩
  have hseq : Tendsto tC atTop (𝓝[Ici s] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr ht, Eventually.of_forall hge⟩
  have hlim := (C.continuousWithinAt_extendConjugate_meanDistance μ hfin s hs).tendsto.comp hseq
  simpa only [Function.comp_def, tC, C.extendConjugate_meanDistance_old μ] using hlim

/-- At a new completed time where a function `D` agreeing with all old means is
continuous, the completed real mean equals `D`. -/
theorem extendConjugate_meanDistance_eq_of_continuousAt
    (C : FutureCompletion F) (μ : F.ConjugateHeatFlow) (hfin : ∀ t, μ.variance t ≠ ∞)
    (hLI : L ⊆ I) (D : I → ℝ)
    (hDold : ∀ t : L, μ.meanDistance t = D ⟨t, hLI t.2⟩)
    (s : I) (hs : (s : ℝ) ∈ rightLimitClosure L) (hsnew : (s : ℝ) ∉ L)
    (hD : ContinuousAt D s) :
    (C.extendConjugate μ).meanDistance ⟨s, hs⟩ = D s := by
  obtain ⟨t, ht, hanti, hge, hlim⟩ := hs
  have hμlim := C.tendsto_extendConjugate_meanDistance_of_old_times μ hfin
    ⟨s, ⟨t, ht, hanti, hge, hlim⟩⟩ hsnew (fun n => ⟨t n, ht n⟩) hge hlim
  have hDlim := hD.tendsto.comp
    (show Tendsto (fun n => (⟨t n, hLI (ht n)⟩ : I)) atTop (𝓝 s) from
      tendsto_subtype_rng.mpr hlim)
  have hnewlim : Tendsto (fun n => D ⟨t n, hLI (ht n)⟩) atTop
      (𝓝 ((C.extendConjugate μ).meanDistance ⟨s, ⟨t, ht, hanti, hge, hlim⟩⟩)) := by
    simpa only [hDold] using hμlim
  exact tendsto_nhds_unique hnewlim hDlim

/-- If `D` agrees with every old mean, is continuous at every new ambient time, and
the ambient domain lies in the right-limit closure, the completed mean is `D`
at EVERY ambient time. -/
theorem extendConjugate_meanDistance_eq_on_ambient
    (C : FutureCompletion F) (μ : F.ConjugateHeatFlow) (hfin : ∀ t, μ.variance t ≠ ∞)
    (hLI : L ⊆ I) (hIC : I ⊆ rightLimitClosure L) (D : I → ℝ)
    (hDold : ∀ t : L, μ.meanDistance t = D ⟨t, hLI t.2⟩)
    (hDnew : ∀ s : I, (s : ℝ) ∉ L → ContinuousAt D s) (s : I) :
    (C.extendConjugate μ).meanDistance ⟨s, hIC s.2⟩ = D s := by
  by_cases hs : (s : ℝ) ∈ L
  · exact (C.extendConjugate_meanDistance_old μ ⟨s, hs⟩).trans (hDold ⟨s, hs⟩)
  · exact C.extendConjugate_meanDistance_eq_of_continuousAt μ hfin hLI D hDold
      s (hIC s.2) hs (hDnew s hs)
end Bamler.MetricFlow.FutureCompletion
