/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartEquicontinuity
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq
/-! # Universal original-radius convergence inside a convergence chart
An actual supported source sequence converging within a chart has converging
chart coordinates. Derived equicontinuity transfers the radius limit at the
fixed limiting coordinates to this moving sequence, including infinite limits.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v
namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
theorem original_radius_tendsto_of_convergenceChart
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {A J : Set ℝ} (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
      (Q : ConvergenceChart P C J),
      ∀ (N : ℕ) (hadm : ∀ k, N ≤ k → interior Q.lim.times ⊆ (Q.chart k).openTimes)
        (z : ↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) (L : ℝ≥0∞),
        let F : ℕ → (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → ℝ≥0∞ :=
          fun k w => if hk : N ≤ k then
            curvatureRadius (S k)
              ((Q.chart k).slice ⟨w.1, (hadm k hk w.1.2.1).1⟩ (Q.toCarrier k w.2)).val w.1
            else 0
        Tendsto (fun k => F k z) atTop (𝓝 L) →
        ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
          C.PointConvergesWithin
            (fun o => (extend (Q.lim.toSpaceTime
              (z.2, ⟨z.1, interior_subset z.1.2.1⟩)) xs o).time)
            (fun o => (extend (Q.lim.toSpaceTime
              (z.2, ⟨z.1, interior_subset z.1.2.1⟩)) xs o).point) J →
          Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
            atTop (𝓝 L) := by
  classical
  intro sources domains P A J C Q N hadm z L F hL xs hx
  obtain ⟨N₀, hadm₀, _hc, hE⟩ := exists_equicontinuous_original_convergence_chart_radius
    S hi hleft hreg hf hK hT pole Pinf C Q
  let F₀ : ℕ → (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → ℝ≥0∞ :=
    fun k w => if hk : N₀ ≤ k then
      curvatureRadius (S k)
        ((Q.chart k).slice ⟨w.1, (hadm₀ k hk w.1.2.1).1⟩ (Q.toCarrier k w.2)).val w.1
      else 0
  let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
  have hL₀ : Tendsto (fun k => F₀ k z) atTop (𝓝 L) := by
    apply hL.congr'
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop N₀] with k hk hk₀
    dsimp only [F, F₀]
    rw [dite_eq_left hk, dite_eq_left hk₀]
  obtain ⟨q, hstage, hq⟩ :=
    (Q.convergesIff_self z.2 ⟨z.1, interior_subset z.1.2.1⟩ xs).mp hx
  have hqΩ : ∀ᶠ k in atTop, (q k).2 ∈ interior Q.lim.times ∩ Iio T :=
    hq.snd_nhds ((isOpen_interior.inter isOpen_Iio).mem_nhds z.1.property)
  let w : ℕ → ↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier := fun k =>
    if hk : (q k).2 ∈ interior Q.lim.times ∩ Iio T then (⟨(q k).2, hk⟩, (q k).1) else z
  have ht : Tendsto (fun k => ((w k).1 : ℝ)) atTop (𝓝 (z.1 : ℝ)) := by
    apply hq.snd_nhds.congr'
    filter_upwards [hqΩ] with k hk
    simp only [w, dite_eq_left hk]
  have hp : Tendsto (fun k => (w k).2) atTop (𝓝 z.2) := by
    apply hq.fst_nhds.congr'
    filter_upwards [hqΩ] with k hk
    simp only [w, dite_eq_left hk]
  have hw : Tendsto w atTop (𝓝 z) := (tendsto_subtype_rng.mpr ht).prodMk_nhds hp
  have hmove : Tendsto (fun k => F₀ k (w k)) atTop (𝓝 L) := by
    apply hL₀.congr_uniformity
    rw [Filter.tendsto_def]
    intro U hU
    filter_upwards [hw (hE z U hU)] with k hk
    exact hk k
  apply hmove.congr'
  filter_upwards [hstage, hqΩ, eventually_ge_atTop N₀] with k hk hΩ hk₀
  obtain ⟨htk, _hlim, hpoint⟩ := hk
  have hwk : w k = (⟨(q k).2, hΩ⟩, (q k).1) := by
    dsimp only [w]
    rw [dite_eq_left hΩ]
  rw [hwk]
  dsimp only [F₀]
  rw [dite_eq_left hk₀, ← hpoint]
  rfl
end Bamler.SmoothFlow
