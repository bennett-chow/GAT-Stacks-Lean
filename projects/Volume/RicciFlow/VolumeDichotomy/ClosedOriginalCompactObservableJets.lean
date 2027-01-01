/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalFullChartSeedJets
import RicciFlow.VolumeDichotomy.ClosedFiniteScalarJetSum
import RicciFlow.VolumeDichotomy.ClosedOriginalFiniteChartSeeds
import RicciFlow.VolumeDichotomy.ClosedOriginalWholeCarrierMetric

/-! # Lifting compact smooth observables through every comparison chart at once

For the inverse maps in the proof of Bamler II, arXiv v2, `Thm_smooth_convergence`,
apply this to the coordinates of a localized embedding of a neighborhood of the compact set.
The resulting function on each closed manifold is fixed before inspecting any test chart.
-/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- One smooth function on each physical row approximates a compact smooth observable
in every spatial derivative on every prescribed chart along the same row sequence. -/
theorem original_compact_observable_jets_in_all_charts (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) :
    let n := Module.finrank ℝ E
    let V := P.originalAtlasSliceDomain σ K t n
    let e (x : V) := SliceManifold.toSlice (F := (P.originalOpenPairs none).flow) t.2 x.val
    ∀ [SigmaCompactSpace V] (f : V → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f → HasCompactSupport f →
      ∃ off : ℕ, ∀ θ : ℕ → ℕ, StrictMono θ → (∀ i, off ≤ θ i) →
      ∃ u : ℕ → N → ℝ, (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u i)) ∧
      ∀ (A : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
          (P.originalOpenComparison.reindex (Option.map σ)) ∅)
        (ha : t.val ∈ interior A.lim.times) (a : ℕ → A.lim.Carrier → N),
        (∀ᶠ i in atTop, ∃ hi : t.val ∈ (A.chart (θ i)).times, ∀ x,
          a i x = ((A.chart (θ i)).slice ⟨t,hi⟩ (A.toCarrier (θ i) x)).val) →
        (∀ i, ContMDiff (𝓡 A.lim.dim) 𝓘(ℝ, E) ∞ (a i)) → ∀ x : A.lim.Carrier,
        MapCInfConvergenceOnCompacts (extChartAt (𝓡 A.lim.dim) x).target
          (fun i => scalarOnE (I := 𝓡 A.lim.dim) x (u i ∘ a i))
          (scalarOnE (I := 𝓡 A.lim.dim) x
            (e.extend f 0 ∘ A.lim.slice ⟨t,interior_subset ha⟩)) := by
  classical
  intro n V e _ f sf cf
  obtain ⟨J,hJ,idx,ht,g,sg,recover⟩ :=
    P.original_compact_seed_is_sum_of_prescribed_chart_seeds σ K t n f sf cf
  let _ := hJ
  obtain ⟨off,maps⟩ := P.original_whole_metric_on_finite_charts σ (fun j => K (idx j))
  refine ⟨off,?_⟩
  intro θ hθ deep
  choose b db ib physical _ using fun j =>
    maps θ hθ deep j t (interior_subset (ht j)) (sg j).1.some
  let w j i := (b j i).extend (g j) 0
  have smooth j i : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (w j i) :=
    closedLine_compact_chart_seed_smooth _ (db j i) (ib j i) (sg j).2.1 (sg j).2.2
  refine ⟨fun i y => ∑ j, w j i y, fun i => contMDiff_finsetSum (fun j _ => smooth j i),?_⟩
  intro A ha a ar sa x
  let a₀ := A.lim.slice ⟨t,interior_subset ha⟩
  let b₀ j := (K (idx j)).lim.slice ⟨t,interior_subset (ht j)⟩
  let v j := (b₀ j).extend (g j) 0 ∘ a₀
  have sv j : ContMDiff (𝓡 A.lim.dim) 𝓘(ℝ) ∞ (v j) :=
    (P.original_chart_seed_smooth_and_open_overlap σ A (K (idx j)) t ha (ht j) x
      (sg j).1.some (g j) (sg j).2.1 (sg j).2.2).1
  have same : e.extend f 0 ∘ a₀ = fun z => ∑ j, v j z := by
    funext z
    exact (recover (a₀ z)).symm
  change MapCInfConvergenceOnCompacts _ _ (scalarOnE (I := 𝓡 A.lim.dim) x (e.extend f 0 ∘ a₀))
  rw [same]
  let C (F : A.lim.Carrier → ℝ) := scalarOnE (I := 𝓡 A.lim.dim) x F
  exact closedChart_finite_sum_of_local_scalar_jets (isOpen_extChartAt_target x)
    (fun j i => C (w j i ∘ a i)) (fun j => C (v j))
    (fun j i => scalarOnE_contDiffOn x ((smooth j i).comp (sa i)))
    (fun j => scalarOnE_contDiffOn x (sv j))
    (fun j => P.original_compact_seed_jets_on_entire_physical_chart full conc σ θ hσ hθ
      A (K (idx j)) t ha (ht j) a (b j) ar (.of_forall (physical j))
      sa (db j) (ib j) (sg j).1.some (g j) (sg j).2.1 (sg j).2.2 x)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
