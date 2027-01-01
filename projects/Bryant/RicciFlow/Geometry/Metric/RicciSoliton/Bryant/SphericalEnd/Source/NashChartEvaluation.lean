/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDerived
import RicciFlow.Bamler.MetricFlow.ConvergenceChartTimewise
import RicciFlow.Bamler.MetricFlow.StrictConvergenceTheorems
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashVaryingMeasure

/-! # Recentered heat density at moving spatial evaluation points

The limit pole may be outside the regular chart. At a fixed interior earlier time,
convergence of spatial evaluations follows from the inverse charts and locally uniform
heat-density convergence (Bamler II, journal Theorem 9.21(c),(e)).
-/
open Set Filter MeasureTheory Topology Bamler
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair
open scoped ENNReal NNReal
noncomputable section
universe u v
namespace BryantBlueprint
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {H : ℝ≥0}

/-- Evaluation of actual two-point heat kernels along a moving subsequence in a fixed past
slice. Only the evaluation point is required to belong to an original-radius chart. -/
theorem tendsto_recentered_heat_density_on_chart
    (hS : Setting P C J H) (K : ConvergenceChart P C J) (x : (P none).flow.SpaceTime)
    (xs : ∀ i, (P (some i)).flow.SpaceTime) {J₀ : Set ℝ}
    (hx : C.PointConvergesWithin (fun o => (extend x xs o).time)
      (fun o => (extend x xs o).point) J₀)
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (p : K.lim.Carrier) {s : ℝ}
    (hs : s ∈ interior K.lim.times) (hsx : s < x.time)
    (ys : ∀ i, (P (some (κ i))).flow.SpaceTime) (hys : ∀ i, (ys i).time.val = s)
    (hy : (C.reindex (Option.map κ)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map κ))
        (K.lim.toSpaceTime (p, ⟨s, interior_subset hs⟩)) ys o).time)
      (fun o => (extend (P := fun o => P (o.map κ))
        (K.lim.toSpaceTime (p, ⟨s, interior_subset hs⟩)) ys o).point) J) :
    Tendsto (fun i => (P (some (κ i))).flow.regularPartHeatKernel (xs (κ i)) (ys i)) atTop
      (𝓝 ((P none).flow.regularPartHeatKernel x
      (K.lim.toSpaceTime (p, ⟨s, interior_subset hs⟩)))) := by
  obtain ⟨q,hqev,hq⟩ := (K.converges_iff κ hκ p ⟨s,interior_subset hs⟩ ys).mp hy
  let v := fun i => (P (some i)).flow.regularPartHeatKernel (xs i)
  let u := (P none).flow.regularPartHeatKernel x
  let F := fun i => SmoothConvergence.pullFun (K.chart i) (K.toCarrier i) (v i)
  let f := SmoothConvergence.pullFun K.lim id u
  let ι := fun y : K.lim.Carrier => (s,y)
  have hloc : TendstoLocallyUniformlyOn (fun i => F i ∘ ι) (f ∘ ι) atTop univ :=
    (K.heatKernel_tendsto hS x xs J₀ hx).1.comp ι (fun _ _ => ⟨hs,hsx⟩)
      (continuous_const.prodMk continuous_id).continuousOn
  have hloc' : TendstoLocallyUniformlyOn (fun i => F (κ i) ∘ ι) (f ∘ ι) atTop univ := by
    intro V hV y hy
    obtain ⟨U,hU,h⟩ := hloc V hV y hy
    exact ⟨U,hU,hκ.tendsto_atTop.eventually h⟩
  have hi := hS.ordConnected_leftOpen_times none
  have hop : s ∈ K.lim.openTimes := ⟨interior_subset hs, mem_nhdsWithin_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp hs)⟩
  have hcont : Continuous (f ∘ ι) := by
    simpa [f,ι,SmoothConvergence.pullFun,interior_subset hs,u,Function.comp_def] using
      (isChartDensityBefore_regularPartHeatKernel hi.1 hi.2 x K.lim s hop hsx).1
  have hdiag := hloc'.tendsto_comp hcont.continuousAt.continuousWithinAt (mem_univ p)
    (show Tendsto (fun i => (q i).1) atTop (𝓝[univ] p) by
      rw [nhdsWithin_univ]
      exact continuous_fst.continuousAt.tendsto.comp hq)
  have hhlim : (f ∘ ι) p = (P none).flow.regularPartHeatKernel x
      (K.lim.toSpaceTime (p, ⟨s, interior_subset hs⟩)) := by
    simp [f,ι,u,SmoothConvergence.pullFun,interior_subset hs]
  rw [← hhlim]
  apply Tendsto.congr' _ hdiag
  filter_upwards [hqev] with i hi'
  obtain ⟨h,_,hh⟩ := hi'
  have he : (q i).2 = s := (congrArg (fun z => z.time.val) hh).trans (hys i)
  change SmoothConvergence.pullFun (K.chart (κ i)) (K.toCarrier (κ i)) (v (κ i)) (s,(q i).1) = _
  rw [← he]
  simpa [SmoothConvergence.pullFun,h,v] using congrArg (v (κ i)) hh

end BryantBlueprint
