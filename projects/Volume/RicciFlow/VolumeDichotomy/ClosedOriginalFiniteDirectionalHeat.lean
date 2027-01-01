/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWeightedSeedSumExcess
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
open Manifold DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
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

set_option maxHeartbeats 650000 in
-- The finite family of chart domains and two actual scalar jets share dependent models.
/-- Fixed compact continuous heat convergence on each prescribed comparison
upgrades to convergence of the absolute derivative of the entire physical sum.
The same moving measures are used throughout; no derivative of a partition
weight is estimated separately. The moving measures may in particular be the
actual moving-pole transition kernels on these original rows. -/
theorem original_absolute_directional_integral_of_prescribed_chart_sum (full : Q.times = Iic h)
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
    (cf : ∀ k, HasCompactSupport (f k))
    (Y : ℕ → N → ℝ) (sY : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Y i))
    (u : ∀ j, (A j).lim.Carrier → ℝ)
    (su : ∀ j, ContMDiff (𝓡 (A j).lim.dim) 𝓘(ℝ) ∞ (u j))
    (Yjets : ∀ j x, MapCInfConvergenceOnCompacts (extChartAt (𝓡 (A j).lim.dim) x).target
      (fun i => scalarOnE (I := 𝓡 (A j).lim.dim) x (Y i ∘ a j i))
      (scalarOnE (I := 𝓡 (A j).lim.dim) x (u j)))
    (ν : ℕ → Measure N) (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i))
    (Λ : ∀ j, ((A j).lim.Carrier → ℝ) → ℝ)
    (heat : ∀ j (v : (A j).lim.Carrier → ℝ), Continuous v → HasCompactSupport v →
      Tendsto (fun i => ∫ y, (a j i).extend v 0 y ∂ν i) atTop (𝓝 (Λ j v))) :
    let A₀ j := (A j).lim.slice ⟨s, interior_subset (ha j)⟩
    let B₀ k := (B k).lim.slice ⟨s, interior_subset (hb k)⟩
    (∀ k x, x ∈ tsupport (f k) → ∑ j, (A₀ j).extend (w j) 0 (B₀ k x) = 1) →
    let G i := P.metric (σ (θ i)) s
    let F (i : ℕ) (y : N) := ∑ k, (b k i).extend (f k) 0 y
    let v j (y : (A j).lim.Carrier) := ∑ k, (B₀ k).extend (f k) 0 (A₀ j y)
    let D i y := (G i).inner y (gradientFun (G i) (Y i) y) (gradientFun (G i) (F i) y)
    let d j y := ((A j).lim.metric s).inner y
      (gradientFun ((A j).lim.metric s) (u j) y) (gradientFun ((A j).lim.metric s) (v j) y)
    Tendsto (fun i => ∫ y, |D i y| ∂ν i) atTop
      (𝓝 (∑ j, Λ j (fun y => w j y * |d j y|))) := by
  classical
  intro A₀ B₀ part G F v D d
  let : BorelSpace N := ⟨rfl⟩
  let W j i := (a j i).extend (w j) 0
  let W₀ k j := (A₀ j).extend (w j) 0 ∘ B₀ k
  have sF i : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (F i) := contMDiff_finsetSum fun k _ =>
    closedLine_compact_chart_seed_smooth _ (db k i) (ib k i) (sf k) (cf k)
  have sv j : ContMDiff (𝓡 (A j).lim.dim) 𝓘(ℝ) ∞ (v j) := contMDiff_finsetSum fun k _ =>
    (P.original_chart_seed_smooth_and_open_overlap σ (A j) (B k) s (ha j) (hb k)
      (p j) (q k) (f k) (sf k) (cf k)).1
  have sd j : Continuous (d j) := (contMDiff_g_inner_of_smooth_sections ((A j).lim.metric s)
    ⟨_,gradientFun_smooth _ (su j)⟩ ⟨_,gradientFun_smooth _ (sv j)⟩).continuous
  have sD : ∀ᶠ i in atTop, Continuous (D i) := sY.mono fun i si =>
    (contMDiff_g_inner_of_smooth_sections (G i)
      ⟨_,gradientFun_smooth _ si⟩ ⟨_,gradientFun_smooth _ (sF i)⟩).continuous
  have cW j i : Continuous (W j i) :=
    (closedLine_compact_chart_seed_smooth _ (da j i) (ia j i) (sw j) (hw j)).continuous
  have jets j x : MapCInfConvergenceOnCompacts (extChartAt (𝓡 (A j).lim.dim) x).target
      (fun i => scalarOnE (I := 𝓡 (A j).lim.dim) x (F i ∘ a j i))
      (scalarOnE (I := 𝓡 (A j).lim.dim) x (v j)) := by
    let C (g : (A j).lim.Carrier → ℝ) := scalarOnE (I := 𝓡 (A j).lim.dim) x g
    exact closedChart_finite_sum_of_local_scalar_jets (isOpen_extChartAt_target x)
      (fun k i => C ((b k i).extend (f k) 0 ∘ a j i))
      (fun k => C ((B₀ k).extend (f k) 0 ∘ A₀ j))
      (fun k i => scalarOnE_contDiffOn x
        ((closedLine_compact_chart_seed_smooth _ (db k i) (ib k i) (sf k) (cf k)).comp
          (da j i).contMDiff))
      (fun k => scalarOnE_contDiffOn x
        (P.original_chart_seed_smooth_and_open_overlap σ (A j) (B k) s (ha j) (hb k)
          (p j) (q k) (f k) (sf k) (cf k)).1)
      (fun k => P.original_compact_seed_jets_on_entire_physical_chart full conc σ θ hσ hθ
        (A j) (B k) s (ha j) (hb k) (a j) (b k) (arow j) (brow k)
        (fun i => (da j i).contMDiff) (db k) (ib k) (q k) (f k) (sf k) (cf k) x)
  have pairing j : TendstoLocallyUniformly (fun i => D i ∘ a j i) (d j) atTop := by
    apply closedLine_actual_later_gradient_pairing G ((A j).lim.metric s) (a j) (da j)
      (metric j) ![Y,F] ![u j,v j]
    · filter_upwards [sY] with i si k
      fin_cases k <;> first | exact si | exact sF i
    · intro k
      fin_cases k <;> first | exact su j | exact sv j
    · intro k x
      fin_cases k
      · exact Yjets j x
      · exact jets j x
  have pieces j : Tendsto (fun i => ∫ y, W j i y * |D i y| ∂ν i) atTop
      (𝓝 (Λ j (fun y => w j y * |d j y|))) := by
    let : BorelSpace (A j).lim.Carrier := ⟨rfl⟩
    let ψ i y := w j y * |D i (a j i y)|
    let z y := w j y * |d j y|
    have cz : Continuous z := (sw j).continuous.mul (sd j).abs
    have hz : HasCompactSupport z := (hw j).mul_right
    have fixed := heat j z cz hz
    have identity i : (a j i).extend (ψ i) 0 = fun y => W j i y * |D i y| := by
      funext y
      by_cases hit : y ∈ range (a j i)
      · obtain ⟨x,rfl⟩ := hit
        simp only [(ia j i).extend_apply,ψ,W]
      · simp only [extend_apply' _ (0 : N → ℝ) _ hit,Pi.zero_apply,W,zero_mul]
    have fixedWeight : TendstoLocallyUniformly (fun _ : ℕ => w j) (w j) atTop :=
      fun U hU _ => ⟨univ,univ_mem,.of_forall fun _ _ _ => refl_mem_uniformity hU⟩
    have cv : TendstoLocallyUniformly ψ z atTop := fixedWeight.mul₀
      (Real.uniformContinuous_abs.comp_tendstoLocallyUniformly (pairing j))
      (sw j).continuous (sd j).abs
    have error := closedSeed_uniform_error_of_compact_support ψ z (hw j) cv
      (.of_forall fun i x hx => by
        dsimp only [ψ]
        rw [show w j x = 0 from image_eq_zero_of_notMem_tsupport hx,zero_mul])
      (fun x hx => by
        dsimp only [z]
        rw [show w j x = 0 from image_eq_zero_of_notMem_tsupport hx,zero_mul])
    have intψ : ∀ᶠ i in atTop, Integrable ((a j i).extend (ψ i) 0) (ν i) := by
      filter_upwards [prob,sD] with i hp ci
      let : IsProbabilityMeasure (ν i) := hp
      rw [identity]
      exact ((cW j i).mul ci.abs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have intz : ∀ᶠ i in atTop, Integrable ((a j i).extend z 0) (ν i) := by
      filter_upwards [prob] with i hp
      let : IsProbabilityMeasure (ν i) := hp
      exact closedKernel_integrable_extended_compact_seed (a j i)
        (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
          (da j i).contMDiff.continuous (ia j i) (da j i).isOpenMap).measurableEmbedding
        z cz hz (ν i)
    have result := closedKernel_varying_seed_integral_of_uniform_error
      (a j) (ia j) ν ψ z (Λ j z) prob intψ intz error fixed
    simpa only [identity] using result
  apply closedSlice_integral_of_finite_chart_weights ν (fun i y => |D i y|) W
    (fun j => Λ j (fun y => w j y * |d j y|)) (fun _ _ => abs_nonneg _)
  · filter_upwards [prob,sD] with i hp ci
    let : IsProbabilityMeasure (ν i) := hp
    exact ci.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro j
    filter_upwards [prob,sD] with i hp ci
    let : IsProbabilityMeasure (ν i) := hp
    exact ((cW j i).mul ci.abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact pieces
  · apply closedChart_partition_on_moving_support (fun k => tsupport (f k)) b W W₀
      (fun i => support (fun y => |D i y|))
    · intro i
      exact closedChart_absolute_directional_support_of_finite_sum (G i) (fun k => b k i)
        (fun k => (db k i).contMDiff.continuous) (fun k => ib k i) f cf (Y i)
    · exact part
    · intro k j δ pos
      exact P.original_uniform_chart_weight_on_compact_core full conc σ θ hσ hθ (B k) (A j) s
        (hb k) (ha j) (b k) (a j) (brow k) (arow j) (w j) (sw j).continuous (hw j) (W₀ k j)
        (P.original_chart_seed_smooth_and_open_overlap σ (B k) (A j) s (hb k) (ha j)
          (q k) (p j) (w j) (sw j) (hw j)).1.continuous (tsupport (f k)) (cf k)
        (fun _ _ => rfl) δ pos

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
