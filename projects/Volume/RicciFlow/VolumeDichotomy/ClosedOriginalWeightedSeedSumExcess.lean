/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalFullChartSeedJets
import RicciFlow.VolumeDichotomy.ClosedFiniteScalarJetSum
import RicciFlow.VolumeDichotomy.ClosedWeightedChartExcessTransport

/-! # Ordinary excess of an actual finite chart sum on each weighted piece -/

noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open MeasureTheory DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- For a finite sum of physical compact chart tests, the weighted ordinary
gradient excess converges to that of the corresponding limiting sum. Terms
may overlap each other and the comparison chart. -/
theorem original_weighted_excess_of_prescribed_chart_sum (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ θ : ℕ → ℕ) (hσ : StrictMono σ) (hθ : StrictMono θ) {J : Type*} [Fintype J]
    (A : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (B : J → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (s : ℝ) (ha : s ∈ interior A.lim.times) (hb : ∀ j, s ∈ interior (B j).lim.times)
    (x₀ : A.lim.Carrier) (q : ∀ j, (B j).lim.Carrier)
    (a : ℕ → A.lim.Carrier → N) (b : ∀ j : J, ℕ → (B j).lim.Carrier → N)
    (arow : ∀ᶠ i in atTop, ∃ hi : s ∈ (A.chart (θ i)).times, ∀ x,
      a i x = ((A.chart (θ i)).slice ⟨s, hi⟩ (A.toCarrier (θ i) x)).val)
    (brow : ∀ j, ∀ᶠ i in atTop, ∃ hi : s ∈ ((B j).chart (θ i)).times, ∀ x,
      b j i x = (((B j).chart (θ i)).slice ⟨s, hi⟩ ((B j).toCarrier (θ i) x)).val)
    (da : ∀ i, IsLocalDiffeomorph (𝓡 A.lim.dim) 𝓘(ℝ, E) ∞ (a i)) (ia : ∀ i, Injective (a i))
    (db : ∀ j i, IsLocalDiffeomorph (𝓡 (B j).lim.dim) 𝓘(ℝ, E) ∞ (b j i))
    (ib : ∀ j i, Injective (b j i))
    (metric : MetricCInfConvergenceOnCompacts (fun i =>
      localPullMetric (P.metric (σ (θ i)) s) (a i) (da i)) (A.lim.metric s) (A.lim.metric s))
    (w : A.lim.Carrier → ℝ) (cw : Continuous w) (hw : HasCompactSupport w)
    (f : ∀ j, (B j).lim.Carrier → ℝ) (sf : ∀ j, ContMDiff (𝓡 (B j).lim.dim) 𝓘(ℝ) ∞ (f j))
    (cf : ∀ j, HasCompactSupport (f j)) (l : ℝ) :
    let G i := P.metric (σ (θ i)) s
    let A₀ := A.lim.slice ⟨s, interior_subset ha⟩
    let B₀ j := (B j).lim.slice ⟨s, interior_subset (hb j)⟩
    let F (i : ℕ) (y : N) := ∑ j, (b j i).extend (f j) 0 y
    let v (y : A.lim.Carrier) := ∑ j, (B₀ j).extend (f j) 0 (A₀ y)
    let excess n := max (Real.sqrt n - l) 0
    Tendsto (fun i => ∫ y, (a i).extend w 0 y * excess (normGradSqFun (G i) (F i) y)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (G i)) atTop
      (𝓝 (∫ y, w y * excess (normGradSqFun (A.lim.metric s) v y)
        ∂riemannianVolumeMeasure (𝓡 A.lim.dim) A.lim.Carrier (A.lim.metric s))) := by
  classical
  intro G A₀ B₀ F v excess
  let u j i := (b j i).extend (f j) 0
  let vj j := (B₀ j).extend (f j) 0 ∘ A₀
  have su j i : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u j i) :=
    closedLine_compact_chart_seed_smooth _ (db j i) (ib j i) (sf j) (cf j)
  have sv j : ContMDiff (𝓡 A.lim.dim) 𝓘(ℝ) ∞ (vj j) :=
    (P.original_chart_seed_smooth_and_open_overlap σ A (B j) s ha (hb j) x₀ (q j)
      (f j) (sf j) (cf j)).1
  apply closedChart_weighted_gradient_excess_tendsto G (A.lim.metric s) a da ia metric w cw hw
    F v (fun i => contMDiff_finsetSum (fun j _ => su j i)) (contMDiff_finsetSum (fun j _ => sv j))
  intro x
  let C (g : A.lim.Carrier → ℝ) := scalarOnE (I := 𝓡 A.lim.dim) x g
  exact closedChart_finite_sum_of_local_scalar_jets (isOpen_extChartAt_target x)
    (fun j i => C (u j i ∘ a i)) (fun j => C (vj j))
    (fun j i => scalarOnE_contDiffOn x ((su j i).comp (da i).contMDiff))
    (fun j => scalarOnE_contDiffOn x (sv j)) (fun j =>
      P.original_compact_seed_jets_on_entire_physical_chart full conc σ θ hσ hθ A (B j)
        s ha (hb j) a (b j) arow (brow j) (fun i => (da i).contMDiff) (db j) (ib j)
        (q j) (f j) (sf j) (cf j) x)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
