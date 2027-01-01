/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentProductWasserstein
import RicciFlow.Bamler.MetricFlow.CorrespondenceRetainedSliceBound
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact

/-! Retained-time native flow convergence gives genuine static slice convergence.
No conclusion is asserted at an unretained time of an F-distance limit. -/
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal Topology
universe u v w
namespace RicciFlow.VolumeDichotomy

/-- A retained intrinsic slice is bounded by the actual within-correspondence
comparison distance, without restricting the ambient comparison universe. -/
theorem tangentSlice_gromovWassersteinOne_le_fDistanceWithin
    {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, Bamler.MetricFlow.{u} (I i)}
    {A J : Set ℝ} (C : Bamler.MetricFlow.Correspondence.{u, v} F A) (i j : ι)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow)
    (t : C.commonTimes i j) (htJ : (t : ℝ) ∈ J) :
    gromovWassersteinOne (μ.probability (C.leftTime i j t))
      (ν.probability (C.rightTime i j t)) ≤ C.fDistanceWithin i j μ ν J := by
  apply Bamler.MetricFlow.Correspondence.le_fDistanceWithin
  intro r B
  exact B.gromovWassersteinOne_le ⟨t, B.retained htJ⟩

/-- A retained time in a genuine native convergence has actual source slices
on a tail and their distinguished probabilities converge intrinsically. The
finite omitted prefix need not have that time in its domain. -/
theorem exists_tangentSlice_convergence_of_convergesWithin
    {I : Option ℕ → Set ℝ} {A J : Set ℝ}
    (P : ∀ o, Bamler.MetricFlowPair.{u} (I o))
    (C : Bamler.MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (h : Bamler.MetricFlowPair.ConvergesWithin P C J) (t : (P none).times)
    (htJ : (t : ℝ) ∈ J) :
    ∃ N : ℕ, ∃ ht : ∀ n : ℕ, (t : ℝ) ∈ (P (some (n + N))).times,
      Tendsto (fun n => gromovWassersteinOne
        ((P (some (n + N))).conjugate.probability ⟨t, ht n⟩)
        ((P none).conjugate.probability t)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h.2.1
  have hc (n : ℕ) : (t : ℝ) ∈ C.commonTimes (some (n + N)) none :=
    hN (n + N) (Nat.le_add_left N n) htJ
  refine ⟨N, fun n => C.subset_domain _ (hc n).1, ?_⟩
  have hlim := h.2.2.comp (tendsto_add_atTop_nat N)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le)
  intro n
  exact tangentSlice_gromovWassersteinOne_le_fDistanceWithin C _ _ _ _
    ⟨t, hc n⟩ htJ

/-- Compact-interval native convergence supplies the static slice comparison
at every retained time, including temporal endpoints of the compact window. -/
theorem exists_tangentSlice_convergence_of_convergesWithinOnCompacts
    {I : Option ℕ → Set ℝ} {A J : Set ℝ}
    (P : ∀ o, Bamler.MetricFlowPair.{u} (I o))
    (C : Bamler.MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (h : Bamler.MetricFlowPair.ConvergesWithinOnCompacts P C J) (t : (P none).times)
    (htJ : (t : ℝ) ∈ J) :
    ∃ N : ℕ, ∃ ht : ∀ n : ℕ, (t : ℝ) ∈ (P (some (n + N))).times,
      Tendsto (fun n => gromovWassersteinOne
        ((P (some (n + N))).conjugate.probability ⟨t, ht n⟩)
        ((P none).conjugate.probability t)) atTop (𝓝 0) := by
  have hwin := h t t (by
    simpa only [Icc_self, singleton_subset_iff] using (P none).subset t.2)
  let C' := C.restrictTime (inter_subset_left : A ∩ Icc (t : ℝ) t ⊆ A)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hwin.2.1
  have hc (n : ℕ) : (t : ℝ) ∈ C'.commonTimes (some (n + N)) none := by
    have hg := (hN (n + N) (Nat.le_add_left N n)).2 ⟨htJ, by simp⟩
    have ha := C.subset_ambient _ hg.1
    exact ⟨⟨hg.1, ha, by simp⟩, ⟨hg.2, ha, by simp⟩⟩
  refine ⟨N, fun n => C'.subset_domain _ (hc n).1, ?_⟩
  have hlim := hwin.2.2.comp (tendsto_add_atTop_nat N)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le)
  intro n
  exact tangentSlice_gromovWassersteinOne_le_fDistanceWithin C' _ _ _ _
    ⟨t, hc n⟩ ⟨htJ, by simp⟩

end RicciFlow.VolumeDichotomy
