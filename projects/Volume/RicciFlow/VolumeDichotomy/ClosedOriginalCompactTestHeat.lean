/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalFiniteWholeChartHeat
import RicciFlow.VolumeDichotomy.ClosedOriginalFiniteChartSeeds
import RicciFlow.VolumeDichotomy.ClosedHeatSeedFiniteCover

/-! # Physical heat approximations of a compact test on the entire selected slice -/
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

/-- The physical test is the sum of the specified chart zero extensions on each
row. Its integrals converge simultaneously for every convergent sequence of poles.
Keeping the summands on their prescribed maps also identifies their spatial jets. -/
theorem original_heat_of_prescribed_finite_chart_sum (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {J : Type*} [Fintype J]
    (K : J → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (τ : (P.originalOpenPairs none).times) (ht : ∀ j, τ.val ∈ interior (K j).lim.times)
    (g : ∀ j, (K j).lim.Carrier → ℝ)
    (sg : ∀ j, Nonempty (K j).lim.Carrier ∧
      ContMDiff (𝓡 (K j).lim.dim) 𝓘(ℝ) ∞ (g j) ∧ HasCompactSupport (g j)) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let C := P.originalOpenComparison.reindex (Option.map σ)
    let b (j : J) := (K j).lim.slice ⟨τ,interior_subset (ht j)⟩
    ∃ off : ℕ, ∀ (θ : ℕ → ℕ), StrictMono θ →
      let row i := θ (i + off)
      ∃ u : J → ℕ → N → ℝ, (∀ j i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u j i)) ∧
        (∀ j i, ∃ hi : τ.val ∈ ((K j).chart (row i)).times,
          let a (y : (K j).lim.Carrier) :=
            (((K j).chart (row i)).slice ⟨τ,hi⟩ ((K j).toCarrier (row i) y)).val
          u j i = a.extend (g j) 0) ∧
        ∀ (x : (R none).flow.SpaceTime) (xs : ∀ i, (R (some i)).flow.SpaceTime) (S : Set ℝ),
          C.PointConvergesWithin (fun o => (extend x xs o).time)
            (fun o => (extend x xs o).point) S → ∀ bt : τ.val < (x.time : ℝ),
            Tendsto (fun i => ∫ z, ∑ j, u j i z ∂conjugateKernelMeasure (P.metric (σ (row i)))
              (P.originalKernel (σ (row i))) (xs (row i)).time (xs (row i)).point.val τ) atTop
              (𝓝 (∫ z, ∑ j, (b j).extend (g j) 0 z
                ∂(R none).flow.kernel τ x.time bt.le x.point)) := by
  classical
  intro R C b
  obtain ⟨off,transport⟩ := P.original_heat_of_finite_whole_chart_seeds_on_one_tail
    full conc σ hσ K
  refine ⟨off,?_⟩
  intro θ hθ row
  choose u sm maps heat using fun j =>
    transport θ hθ j τ (ht j) (sg j).1 (g j) (sg j).2.1 (sg j).2.2
  refine ⟨u,sm,maps,?_⟩
  intro x xs S conv bt
  let μ := (R none).flow.kernel τ x.time bt.le x.point
  let ν i := conjugateKernelMeasure (P.metric (σ (row i))) (P.originalKernel (σ (row i)))
    (xs (row i)).time (xs (row i)).point.val τ
  have one (j : J) : Tendsto (fun i => ∫ z, u j i z ∂ν i) atTop
      (𝓝 (∫ z, (b j).extend (g j) 0 z ∂μ)) := heat j x xs S conv bt
  have total := tendsto_finsetSum Finset.univ fun j _ => one j
  have itg (j : J) : Integrable ((b j).extend (g j) 0) μ := by
    let : BorelSpace (K j).lim.Carrier := ⟨rfl⟩
    exact closedKernel_integrable_extended_compact_seed (b j)
      ((K j).lim.measurableEmbedding_slice_of_sigmaCompact (interior_subset (ht j)))
      (g j) (sg j).2.1.continuous (sg j).2.2 μ
  rw [integral_finsetSum _ (fun j _ => itg j)]
  apply total.congr'
  have strict : StrictMono row := hθ.comp fun _ _ lt => Nat.add_lt_add_right lt off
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
  have ev := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric k)
    ordConnected_Icc (P.ricciFlow k).locallySmooth τ hs (xs (row i)).time hp later.le
  let : IsProbabilityMeasure (ν i) := ev.isProbabilityMeasure_conjugate le_rfl later.le le_rfl _
  let : BorelSpace N := ⟨rfl⟩
  exact (integral_finsetSum _ (fun j _ => (sm j i).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace (u j i)))).symm

/-- A single smooth physical test sequence realizes the heat of the given compact
smooth earlier test against every convergent sequence of actual later poles. -/
theorem original_heat_of_compact_test_on_selected_slice (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (τ : (P.originalOpenPairs none).times) (n : ℕ) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let C := P.originalOpenComparison.reindex (Option.map σ)
    let V := P.originalAtlasSliceDomain σ K τ n
    let e (x : V) := SliceManifold.toSlice (F := (R none).flow) τ.2 x.val
    ∀ [SigmaCompactSpace V] (f : V → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f → HasCompactSupport f →
      ∃ off : ℕ, ∀ (θ : ℕ → ℕ), StrictMono θ →
        let row i := θ (i + off)
        ∃ ψ : ℕ → N → ℝ, (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ i)) ∧
          ∀ (x : (R none).flow.SpaceTime) (xs : ∀ i, (R (some i)).flow.SpaceTime) (S : Set ℝ),
            C.PointConvergesWithin (fun o => (extend x xs o).time)
              (fun o => (extend x xs o).point) S → ∀ bt : τ.val < (x.time : ℝ),
              Tendsto (fun i => ∫ z, ψ i z ∂conjugateKernelMeasure (P.metric (σ (row i)))
                (P.originalKernel (σ (row i))) (xs (row i)).time (xs (row i)).point.val τ) atTop
                (𝓝 (∫ z, e.extend f 0 z ∂(R none).flow.kernel τ x.time bt.le x.point)) := by
  classical
  intro R C V e _ f smooth compact
  obtain ⟨J,hJ,idx,ht,g,sg,assemble⟩ :=
    P.original_compact_seed_is_sum_of_prescribed_chart_seeds σ K τ n f smooth compact
  obtain ⟨off,transport⟩ := P.original_heat_of_prescribed_finite_chart_sum
    full conc σ hσ (fun j => K (idx j)) τ ht g sg
  refine ⟨off,?_⟩
  intro θ hθ row
  obtain ⟨u,sm,_,heat⟩ := transport θ hθ
  refine ⟨fun i z => ∑ j, u j i z,fun i => contMDiff_finsetSum (fun j _ => sm j i),?_⟩
  intro x xs S conv bt
  have ident : (fun z => ∑ j, ((K (idx j)).lim.slice ⟨τ,interior_subset (ht j)⟩).extend (g j) 0 z)
      = e.extend f 0 := funext assemble
  simpa only [← ident] using heat x xs S conv bt

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
