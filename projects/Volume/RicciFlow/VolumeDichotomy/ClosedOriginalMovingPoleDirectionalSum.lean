/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalFiniteDirectionalHeat
import RicciFlow.VolumeDichotomy.ClosedOriginalPrescribedContinuousHeat
import RicciFlow.VolumeDichotomy.ClosedOriginalUniformChartWeight
import RicciFlow.VolumeDichotomy.ClosedExcessSupportPartition
import RicciFlow.VolumeDichotomy.ClosedOriginalCompactTestHeat
import RicciFlow.VolumeDichotomy.ClosedMovingMeasureCompactSeed
import RicciFlow.VolumeDichotomy.ClosedFiniteChartDirectionalSupport
import RicciFlow.VolumeDichotomy.ClosedLineLaterDirectionalPairing

/-! # Absolute directional derivative of the summed physical seed -/

noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open MeasureTheory DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

set_option maxHeartbeats 650000 in
-- Keep the same physical rows, pole sequence and two finite chart families.
/-- The integral of the absolute derivative of the actual summed physical
seed converges against the literal original moving-pole transition kernels.
All compact-test heat and probability premises are discharged from the
original presentation on one common tail. -/
theorem original_moving_pole_absolute_directional_chart_sum (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    {J K : Type*} [Fintype J] [Fintype K]
    (A : J → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (B : K → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let C := P.originalOpenComparison.reindex (Option.map σ)
    ∃ off : ℕ, ∀ (θ : ℕ → ℕ), StrictMono θ →
      let row i := θ (i + off)
      ∀ (τ : (R none).times) (ha : ∀ j, τ.val ∈ interior (A j).lim.times)
    (hb : ∀ k, τ.val ∈ interior (B k).lim.times)
    (_p : ∀ j, (A j).lim.Carrier) (_q : ∀ k, (B k).lim.Carrier)
    (a : ∀ j : J, ℕ → (A j).lim.Carrier → N) (b : ∀ k : K, ℕ → (B k).lim.Carrier → N)
    (_arow : ∀ j, ∀ᶠ i in atTop, ∃ hi : τ.val ∈ ((A j).chart (row i)).times, ∀ x,
      a j i x = (((A j).chart (row i)).slice ⟨τ.val, hi⟩ ((A j).toCarrier (row i) x)).val)
    (_brow : ∀ k, ∀ᶠ i in atTop, ∃ hi : τ.val ∈ ((B k).chart (row i)).times, ∀ x,
      b k i x = (((B k).chart (row i)).slice ⟨τ.val, hi⟩ ((B k).toCarrier (row i) x)).val)
    (da : ∀ j i, IsLocalDiffeomorph (𝓡 (A j).lim.dim) 𝓘(ℝ, E) ∞ (a j i))
    (_ia : ∀ j i, Injective (a j i))
    (_db : ∀ k i, IsLocalDiffeomorph (𝓡 (B k).lim.dim) 𝓘(ℝ, E) ∞ (b k i))
    (_ib : ∀ k i, Injective (b k i))
    (_metric : ∀ j, MetricCInfConvergenceOnCompacts (fun i =>
      localPullMetric (P.metric (σ (row i)) τ.val) (a j i) (da j i)) ((A j).lim.metric τ.val)
        ((A j).lim.metric τ.val))
    (w : ∀ j, (A j).lim.Carrier → ℝ) (_sw : ∀ j, ContMDiff (𝓡 (A j).lim.dim) 𝓘(ℝ) ∞ (w j))
    (_hw : ∀ j, HasCompactSupport (w j))
    (f : ∀ k, (B k).lim.Carrier → ℝ) (_sf : ∀ k, ContMDiff (𝓡 (B k).lim.dim) 𝓘(ℝ) ∞ (f k))
    (_cf : ∀ k, HasCompactSupport (f k))
    (Y : ℕ → N → ℝ) (_sY : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Y i))
    (u : ∀ j, (A j).lim.Carrier → ℝ)
    (_su : ∀ j, ContMDiff (𝓡 (A j).lim.dim) 𝓘(ℝ) ∞ (u j))
    (_Yjets : ∀ j x, MapCInfConvergenceOnCompacts (extChartAt (𝓡 (A j).lim.dim) x).target
      (fun i => scalarOnE (I := 𝓡 (A j).lim.dim) x (Y i ∘ a j i))
      (scalarOnE (I := 𝓡 (A j).lim.dim) x (u j)))
    (x : (R none).flow.SpaceTime) (xs : ∀ i, (R (some i)).flow.SpaceTime) (S : Set ℝ),
    C.PointConvergesWithin (fun o => (extend x xs o).time)
      (fun o => (extend x xs o).point) S → ∀ bt : τ.val < (x.time : ℝ),
    let μ := (R none).flow.kernel τ x.time bt.le x.point
    let ν i := conjugateKernelMeasure (P.metric (σ (row i)))
      (P.originalKernel (σ (row i))) (xs (row i)).time (xs (row i)).point.val τ.val
    let A₀ j := (A j).lim.slice ⟨τ.val, interior_subset (ha j)⟩
    let B₀ k := (B k).lim.slice ⟨τ.val, interior_subset (hb k)⟩
    (∀ k x, x ∈ tsupport (f k) → ∑ j, (A₀ j).extend (w j) 0 (B₀ k x) = 1) →
    let G i := P.metric (σ (row i)) τ.val
    let F (i : ℕ) (y : N) := ∑ k, (b k i).extend (f k) 0 y
    let v j (y : (A j).lim.Carrier) := ∑ k, (B₀ k).extend (f k) 0 (A₀ j y)
    let D i y := (G i).inner y (gradientFun (G i) (Y i) y) (gradientFun (G i) (F i) y)
    let d j y := ((A j).lim.metric τ.val).inner y
      (gradientFun ((A j).lim.metric τ.val) (u j) y) (gradientFun ((A j).lim.metric τ.val) (v j) y)
    Tendsto (fun i => ∫ y, |D i y| ∂ν i) atTop
      (𝓝 (∑ j, ∫ z, (A₀ j).extend (fun y => w j y * |d j y|) 0 z ∂μ)) := by
  classical
  intro R C
  obtain ⟨off,heat⟩ := P.original_heat_of_prescribed_continuous_chart_seed full conc σ hσ A
  refine ⟨off,?_⟩
  intro θ hθ row τ ha hb p q a b arow brow da ia db ib metric w sw hw f sf cf
    Y sY u su jets x xs S conv bt μ ν A₀ B₀ partition G F v D d
  let strict : StrictMono row := hθ.comp fun _ _ lt => Nat.add_lt_add_right lt off
  have prob : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i) := by
    have depth : Tendsto (fun i => (P.depth (σ (row i)) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp (hσ.comp strict).tendsto_atTop)
    have tc := ((C.pointConvergesWithin_iff _ _ _).mp conv).1
    filter_upwards [depth.eventually (eventually_ge_atTop (-τ.val)),
      strict.tendsto_atTop.eventually (tc.eventually (Ioi_mem_nhds bt))] with i hd later
    let k := σ (row i)
    have hs : τ.val ∈ (closedPoleSlab (P.depth k) h hh).carrier :=
      ⟨by dsimp [k]; linarith, τ.property.1.le⟩
    have hp : ((xs (row i)).time : ℝ) ∈ (closedPoleSlab (P.depth k) h hh).carrier :=
      (xs (row i)).time.2.2
    have ev :=
      RicciFlow.Analysis.Heat.Evolving.forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth
      (P.metric k) ordConnected_Icc (P.ricciFlow k).locallySmooth τ hs (xs (row i)).time hp later.le
    exact ev.isProbabilityMeasure_conjugate le_rfl later.le le_rfl _
  exact P.original_absolute_directional_integral_of_prescribed_chart_sum full conc σ row hσ strict
    A B τ.val ha hb p q a b arow brow da ia db ib metric w sw hw f sf cf Y sY u su jets
    ν prob (fun j z => ∫ y, (A₀ j).extend z 0 y ∂μ)
    (fun j z cz hz => heat θ hθ j τ.val (ha j) ⟨p j⟩ (a j) (arow j) z cz hz x xs S conv bt)
    partition

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
