/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalContinuousWholeChartHeat
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientFixedSubsequenceCharts
import RicciFlow.VolumeDichotomy.ClosedLineCompactHeatSeed
import RicciFlow.VolumeDichotomy.ClosedPresentationSmoothBalls

/-! # Continuous compact heat on arbitrary prescribed maps of the same rows -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The whole-chart continuous heat adapter also applies to any supplied
physical maps which eventually equal the prescribed chart maps. Thus no new
embedding or pole is chosen when a compact varying test is later inserted. -/
theorem original_heat_of_prescribed_continuous_chart_seed (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {J : Type*} [Finite J]
    (K : J → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let C := P.originalOpenComparison.reindex (Option.map σ)
    ∃ off : ℕ, ∀ (θ : ℕ → ℕ), StrictMono θ →
      let row i := θ (i + off)
      ∀ j s (hs : s ∈ interior (K j).lim.times) (_ : Nonempty (K j).lim.Carrier)
        (a : ℕ → (K j).lim.Carrier → N),
        (∀ᶠ i in atTop, ∃ hi : s ∈ ((K j).chart (row i)).times, ∀ x,
          a i x = (((K j).chart (row i)).slice ⟨s,hi⟩ ((K j).toCarrier (row i) x)).val) →
        ∀ (g : (K j).lim.Carrier → ℝ), Continuous g → HasCompactSupport g →
        let τ : (R none).times := ⟨s,(K j).lim.times_subset (interior_subset hs)⟩
        ∀ (x : (R none).flow.SpaceTime) (xs : ∀ i, (R (some i)).flow.SpaceTime) (S : Set ℝ),
          C.PointConvergesWithin (fun o => (extend x xs o).time)
            (fun o => (extend x xs o).point) S → ∀ bt : s < (x.time : ℝ),
            Tendsto (fun i => ∫ z, (a i).extend g 0 z ∂conjugateKernelMeasure
              (P.metric (σ (row i))) (P.originalKernel (σ (row i)))
              (xs (row i)).time (xs (row i)).point.val s) atTop
              (𝓝 (∫ z, ((K j).lim.slice ⟨s,interior_subset hs⟩).extend g 0 z
                ∂(R none).flow.kernel τ x.time bt.le x.point)) := by
  intro R C
  obtain ⟨off,transport⟩ := P.original_heat_of_continuous_whole_chart_seeds_on_one_tail
    full conc σ hσ K
  refine ⟨off,?_⟩
  intro θ hθ row j s hs ne a arow g cg compact τ x xs S conv bt
  obtain ⟨ψ,maps,heat⟩ := transport θ hθ j s hs ne g cg compact
  apply (heat x xs S conv bt).congr'
  filter_upwards [arow] with i hi
  obtain ⟨ha,ea⟩ := hi
  obtain ⟨hb,eb⟩ := maps i
  have eqn : (fun y : (K j).lim.Carrier =>
      (((K j).chart (row i)).slice ⟨s,hb⟩ ((K j).toCarrier (row i) y)).val) = a i :=
    funext fun y => (ea y).symm
  rw [eb,eqn]
  rfl

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
