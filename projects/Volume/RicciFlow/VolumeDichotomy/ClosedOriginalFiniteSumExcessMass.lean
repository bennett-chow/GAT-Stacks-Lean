/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWeightedSeedSumExcess
import RicciFlow.VolumeDichotomy.ClosedOriginalUniformChartWeight
import RicciFlow.VolumeDichotomy.ClosedExcessSupportPartition

/-! # Total ordinary gradient excess of a finite sum on physical closed rows -/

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

/-- A second compact chart partition on the limiting seed cores recovers the
whole ordinary excess integral on the original closed rows. There is no
assumption on their total volumes or on the volume of chart boundaries. -/
theorem original_excess_integral_of_prescribed_chart_sum (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ θ : ℕ → ℕ) (hσ : StrictMono σ) (hθ : StrictMono θ)
    {J K : Type*} [Fintype J] [Fintype K]
    (A : J → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (B : K → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (s : ℝ) (ha : ∀ j, s ∈ interior (A j).lim.times) (hb : ∀ k, s ∈ interior (B k).lim.times)
    (p : ∀ j, (A j).lim.Carrier) (q : ∀ k, (B k).lim.Carrier)
    (a : ∀ j : J, ℕ → (A j).lim.Carrier → N) (b : ∀ k : K, ℕ → (B k).lim.Carrier → N)
    (arow : ∀ j, ∀ᶠ i in atTop, ∃ hi : s ∈ ((A j).chart (θ i)).times, ∀ x,
      a j i x = (((A j).chart (θ i)).slice ⟨s, hi⟩ ((A j).toCarrier (θ i) x)).val)
    (brow : ∀ k, ∀ᶠ i in atTop, ∃ hi : s ∈ ((B k).chart (θ i)).times, ∀ x,
      b k i x = (((B k).chart (θ i)).slice ⟨s, hi⟩ ((B k).toCarrier (θ i) x)).val)
    (da : ∀ j i, IsLocalDiffeomorph (𝓡 (A j).lim.dim) 𝓘(ℝ, E) ∞ (a j i))
    (ia : ∀ j i, Injective (a j i))
    (db : ∀ k i, IsLocalDiffeomorph (𝓡 (B k).lim.dim) 𝓘(ℝ, E) ∞ (b k i))
    (ib : ∀ k i, Injective (b k i))
    (metric : ∀ j, MetricCInfConvergenceOnCompacts (fun i =>
      localPullMetric (P.metric (σ (θ i)) s) (a j i) (da j i)) ((A j).lim.metric s)
        ((A j).lim.metric s))
    (w : ∀ j, (A j).lim.Carrier → ℝ) (sw : ∀ j, ContMDiff (𝓡 (A j).lim.dim) 𝓘(ℝ) ∞ (w j))
    (hw : ∀ j, HasCompactSupport (w j))
    (f : ∀ k, (B k).lim.Carrier → ℝ) (sf : ∀ k, ContMDiff (𝓡 (B k).lim.dim) 𝓘(ℝ) ∞ (f k))
    (cf : ∀ k, HasCompactSupport (f k)) (l : ℝ) (hl : 0 ≤ l) :
    let A₀ j := (A j).lim.slice ⟨s, interior_subset (ha j)⟩
    let B₀ k := (B k).lim.slice ⟨s, interior_subset (hb k)⟩
    (∀ k x, x ∈ tsupport (f k) → ∑ j, (A₀ j).extend (w j) 0 (B₀ k x) = 1) →
    let G i := P.metric (σ (θ i)) s
    let F (i : ℕ) (y : N) := ∑ k, (b k i).extend (f k) 0 y
    let v j (y : (A j).lim.Carrier) := ∑ k, (B₀ k).extend (f k) 0 (A₀ j y)
    let excess n := max (Real.sqrt n - l) 0
    Tendsto (fun i => ∫ y, excess (normGradSqFun (G i) (F i) y)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (G i)) atTop
      (𝓝 (∑ j, ∫ y, w j y * excess (normGradSqFun ((A j).lim.metric s) (v j) y)
        ∂riemannianVolumeMeasure (𝓡 (A j).lim.dim) (A j).lim.Carrier ((A j).lim.metric s))) := by
  classical
  intro A₀ B₀ part G F v excess
  let : BorelSpace N := ⟨rfl⟩
  let (i : ℕ) : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure 𝓘(ℝ, E) N (G i)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  let U i := fun y => excess (normGradSqFun (G i) (F i) y)
  let W j i := (a j i).extend (w j) 0
  let W₀ k j := (A₀ j).extend (w j) 0 ∘ B₀ k
  have su (i : ℕ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (F i) := contMDiff_finsetSum fun k _ =>
    closedLine_compact_chart_seed_smooth _ (db k i) (ib k i) (sf k) (cf k)
  have cw j i : Continuous (W j i) :=
    (closedLine_compact_chart_seed_smooth _ (da j i) (ia j i) (sw j) (hw j)).continuous
  have cu i : Continuous (U i) :=
    ((Real.continuous_sqrt.comp (normGradSqFun_contMDiff (G i) (su i)).continuous).sub
      continuous_const).max continuous_const
  have close k j (δ : ℝ) (hd : 0 < δ) : ∀ᶠ i in atTop, ∀ x ∈ tsupport (f k),
      |W j i (b k i x) - W₀ k j x| < δ :=
    P.original_uniform_chart_weight_on_compact_core full conc σ θ hσ hθ (B k) (A j) s
      (hb k) (ha j) (b k) (a j) (brow k) (arow j) (w j) (sw j).continuous (hw j) (W₀ k j)
      (P.original_chart_seed_smooth_and_open_overlap σ (B k) (A j) s (hb k) (ha j) (q k)
        (p j) (w j) (sw j) (hw j)).1.continuous (tsupport (f k)) (cf k) (fun _ _ => rfl) δ hd
  apply closedSlice_integral_of_finite_chart_weights _ U W _
    (fun _ _ => le_max_right _ _) (.of_forall fun i =>
      (cu i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun j => .of_forall fun i =>
      ((cw j i).mul (cu i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun j => P.original_weighted_excess_of_prescribed_chart_sum full conc σ θ hσ hθ (A j) B
      s (ha j) hb (p j) q (a j) b (arow j) brow (da j) (ia j) db ib (metric j) (w j)
      (sw j).continuous (hw j) f sf cf l)
  exact closedChart_partition_on_moving_support (fun k => tsupport (f k)) b W W₀
    (fun i => support (U i)) (fun i => closedChart_gradient_excess_support_of_finite_sum
      (G i) (fun k => b k i) (fun k => (db k i).contMDiff.continuous) (fun k => ib k i) f cf l hl)
    part close

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
