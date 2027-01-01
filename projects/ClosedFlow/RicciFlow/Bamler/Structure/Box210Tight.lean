/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210Intrinsic
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport

/-! # Inner regularity at the null condition (`Box210IntrinsicTightStatement`)

Bamler III, arXiv:2009.03243v2, proof of `Thm_NN_in_limit` (a) (l.5276–5302). The proof needs
no openness of `R*_s`: the null hypothesis puts the complement of `R*_s` inside a measurable
`ν`-null set `N` (`toMeasurable`); the slice is Polish (complete, separable, Borel), so the finite
measure `ν` is inner regular by compacts (`instInnerRegularCompactLTTopOf…`) and
`MeasurableSet.exists_isCompact_sdiff_lt` gives a compact `G ⊆ Nᶜ ⊆ R*_s` with `ν(Nᶜ ∖ G) < ε`.
Pointwise `R* ⊆ R` below a later time (`lemma923_chart_uniform_bounded`, since `s = t - τ < t`)
gives `G ⊆ R_s`, and `ν|_{R_s}(Gᶜ) ≤ ν(Gᶜ) ≤ ν(N) + ν(Nᶜ ∖ G) ≤ ε`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Inner regularity at the null condition**: `Box210IntrinsicTightStatement` holds. -/
theorem box210IntrinsicTight : Box210IntrinsicTightStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn t x τ hτ hbase hnull ε hε
  set ν := L.flow.kernel ⟨_, hbase⟩ t (sub_le_self _ hτ.le) x with hν
  set S : Set (L.flow.Slice ⟨_, hbase⟩) :=
    {y | (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∉
      smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} with hSdef
  set N := toMeasurable ν S with hN
  have hN0 : ν N = 0 := by rw [hN, measure_toMeasurable]; exact hnull
  have hSN : S ⊆ N := subset_toMeasurable ν S
  have hNm : MeasurableSet N := measurableSet_toMeasurable ν S
  have hε' : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  obtain ⟨G, hGN, hGc, hGμ⟩ :=
    hNm.compl.exists_isCompact_sdiff_lt (μ := ν) (measure_ne_top ν _) hε'
  have hGs : ∀ y ∈ G, (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∈
      smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible' := by
    intro y hy
    by_contra h
    exact hGN hy (hSN h)
  refine ⟨G, hGc, fun y hy => ?_, hGs, ?_⟩
  · exact (lemma923_chart_uniform_bounded hS hS.ordConnected_times hIn
      hS.regularPartsCompatible' _ (hGs y hy) ⟨t, L.limit.subset t.2, by simp; linarith⟩).1
  · calc nashBaseMeasure L.flow ⟨t, x⟩ τ ⟨hτ, hbase⟩ Gᶜ ≤ ν Gᶜ :=
          Measure.restrict_le_self _
      _ ≤ ν (N ∪ Nᶜ \ G) := measure_mono fun y hy => by
          by_cases h : y ∈ N
          · exact Or.inl h
          · exact Or.inr ⟨h, hy⟩
      _ ≤ ν N + ν (Nᶜ \ G) := measure_union_le _ _
      _ ≤ ENNReal.ofReal ε := by rw [hN0, zero_add]; exact hGμ.le

end RicciFlow.Bamler.Structure
