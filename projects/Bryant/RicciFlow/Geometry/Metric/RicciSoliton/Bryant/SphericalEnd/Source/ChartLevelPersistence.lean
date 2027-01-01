/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartMovingTransitions
import RicciFlow.Geometry.Manifold.CompactLevelPersistence
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel

/-! # Persistence of compact levels under smooth metric-flow convergence -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology
namespace Bamler.MetricFlow.SmoothConvergence
universe u v w
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- The map of a converging regular chart to an actual common stage slice.
Before the stage chart contains the prescribed time, choose any slice point. -/
def ConvergenceChart.stageSliceAt (K : ConvergenceChart P C J) {t : ℝ}
    (ht : ∀ o, t ∈ (P o).times) (n : ℕ) (p : K.lim.Carrier) :
    (P (some n)).flow.Slice ⟨t, ht _⟩ := by
  classical
  exact if h : t ∈ (K.chart n).times then (K.chart n).slice ⟨t, h⟩ (K.toCarrier n p)
    else (@nonempty_of_isProbabilityMeasure _ ((P (some n)).flow.measurableSpace _)
      _ ((P (some n)).conjugate.probability ⟨t, ht _⟩).property).some

theorem ConvergenceChart.stageSliceAt_of_mem (K : ConvergenceChart P C J) {t : ℝ}
    (ht : ∀ o, t ∈ (P o).times) {n : ℕ} (h : t ∈ (K.chart n).times) (p : K.lim.Carrier) :
    K.stageSliceAt ht n p = (K.chart n).slice ⟨t, h⟩ (K.toCarrier n p) := by
  simp only [stageSliceAt, dite_eq_left h]

/-- The metric-flow convergence axioms give compactness of the entire component
of the *actual stage level through the marked point*, provided its limiting level
is compact and chart-covered and the marked heights converge in the regular charts. -/
theorem eventually_compact_level_component_of_convergenceCharts
    {t : ℝ} (ht : ∀ o, t ∈ (P o).times) (ha : ∀ o, IsLeftAccumulationTime (P o).times t)
    {ι : Type w} (K : ι → ConvergenceChart P C J) (hK : ∀ i, t ∈ (K i).lim.times)
    (h : (P none).flow.Slice ⟨t, ht _⟩ → ℝ)
    (H : ∀ n : ℕ, (P (some n)).flow.Slice ⟨t, ht _⟩ → ℝ) (hH : ∀ n, Continuous (H n))
    (i₀ : ι) (p₀ : (K i₀).lim.Carrier)
    (hc : IsCompact {z | h z = h ((K i₀).lim.slice ⟨t, hK i₀⟩ p₀)})
    (hcov : ∀ z, h z = h ((K i₀).lim.slice ⟨t, hK i₀⟩ p₀) →
      ∃ i, ∃ p : (K i).lim.Carrier, (K i).lim.slice ⟨t, hK i⟩ p = z)
    (hh : ∀ i, ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {p : (K i).lim.Carrier} {ps},
      Tendsto ps atTop (𝓝 p) →
        Tendsto (fun n => H (σ n) ((K i).stageSliceAt ht (σ n) (ps n))) atTop
          (𝓝 (h ((K i).lim.slice ⟨t, hK i⟩ p)))) :
    ∀ᶠ n in atTop, IsCompact (connectedComponent
      (⟨(K i₀).stageSliceAt ht n p₀, rfl⟩ :
        {y | H n y = H n ((K i₀).stageSliceAt ht n p₀)})) := by
  classical
  let _ (i : ι) : SecondCountableTopology (K i).lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (K i).lim.dim)) _
  let _ (i : ι) : LocallyCompactSpace (K i).lim.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (K i).lim.dim)) _
  have hemb (i : ι) : ∀ᶠ n in atTop, IsOpenEmbedding ((K i).stageSliceAt ht n) := by
    filter_upwards [(K i).eventually_embedding] with n hn
    let φ := (K i).chart n
    let r : φ.times := ⟨t, hn.1 (hK i)⟩
    have e : (K i).stageSliceAt ht n = φ.slice r ∘ (K i).toCarrier n :=
      funext fun p => (K i).stageSliceAt_of_mem ht r.2 p
    rw [e]
    exact (φ.isOpenEmbedding_slice_of_leftAccumulation r (ha _)).comp
      (hn.2.2.isLocalHomeomorph.isOpenEmbedding_of_injective hn.2.1)
  apply Topology.eventually_isCompact_level_component_of_marked_charts
    (fun i => (K i).lim.slice ⟨t, hK i⟩)
    (fun i => ((K i).lim.isOpenEmbedding_slice_of_leftAccumulation ⟨t, hK i⟩ (ha none)).isOpenMap)
    (fun n i => (K i).stageSliceAt ht n) (fun i => (hemb i).mono fun _ e => e.isOpenMap)
    (fun i => (hemb i).mono fun _ e => e.continuous) h H hH i₀ p₀ hc hcov hh
  intro i j p q hpq σ hσ ps hps
  let zs (n : ℕ) : (P (some (σ n))).flow.SpaceTime :=
    ⟨⟨t, ht _⟩, (K i).stageSliceAt ht (σ n) (ps n)⟩
  have hrep : ∀ᶠ n in atTop, ∃ h : ((zs n).time : ℝ) ∈ ((K i).chart (σ n)).times,
      ((zs n).time : ℝ) ∈ (K i).lim.times ∧ ((K i).chart (σ n)).toSpaceTime
        ((K i).toCarrier (σ n) (ps n), ⟨(zs n).time, h⟩) = zs n := by
    filter_upwards [hσ.tendsto_atTop.eventually (K i).eventually_embedding] with n hn
    let hi := hn.1 (hK i)
    exact ⟨hi, hK i, congrArg (SpaceTime.mk _) ((K i).stageSliceAt_of_mem ht hi (ps n)).symm⟩
  obtain ⟨qs, hqs, he⟩ := (K i).exists_transition_at_moving_times (K j) hσ (hK i) (hK j)
    p q (congrArg (SpaceTime.mk _) hpq) zs ps hps tendsto_const_nhds hrep
  refine ⟨qs, hqs, ?_⟩
  filter_upwards [he] with n hn
  obtain ⟨hj, _, heq⟩ := hn
  rw [(K j).stageSliceAt_of_mem ht hj]
  exact (((K j).chart (σ n)).eq_slice_of_toSpaceTime_eq
    (t := ⟨t, hj⟩) (y := (K i).stageSliceAt ht (σ n) (ps n)) heq).2

end Bamler.MetricFlow.SmoothConvergence
