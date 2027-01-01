/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlasNash
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartRadius
import RicciFlow.VolumeDichotomy.ClosedOriginalPointedEntropyRadius

/-! # A physical chart-radius floor from the limiting potential mean

The limiting density is evaluated on the same atlas as the representative
sequence. Only one earlier slice is needed to keep a fixed-time trajectory
away from the zero-radius locus.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy Bamler Bamler.MetricFlow
open MeasureTheory Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy

local notation "physicalRows[" P "," σ "]" =>
  (fun o : Option ℕ => ClosedNoncollapsedLimitPresentation.originalOpenPairs P (Option.map σ o))
local notation "physicalMaps[" P "," σ "]" =>
  Correspondence.reindex (ClosedNoncollapsedLimitPresentation.originalOpenComparison P)
    (Option.map σ)


/-- Choose the entropy threshold before the pole, the time, and the
presentation. On the atlas the ensuing lower bound is uniform at every pole
whose earlier transition has full chart mass and meets the entropy threshold. -/
theorem exists_original_chart_radius_floor_of_actual_potential_mean
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] (N : Type u) [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
      (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
      (_ : Q.times = Iic h) (_ : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
      (_ : Q.HasSingletonSlice h) (σ : ℕ → ℕ), StrictMono σ → ∀ {ι : Type*}
      (K : ι → ConvergenceChart (physicalRows[P,σ]) (physicalMaps[P,σ]) ∅)
      (s : (P.originalOpenPairs none).times)
      (φ : ConvergenceChart (physicalRows[P,σ]) (physicalMaps[P,σ]) ∅)
      (p : φ.lim.Carrier) (d : φ.lim.times) (before : (s : ℝ) < d),
      let F := (P.originalOpenPairs none).flow
      let x := φ.lim.toSpaceTime (p,d)
      let μ := F.kernel s x.time before.le x.point
      let U := ⋃ i : {i // s.val ∈ interior (K i).lim.times},
        range ((K i.val).lim.slice ⟨s,interior_subset i.property⟩)
      let n := (Module.finrank ℝ E : ℝ)
      let A := n/2 * Real.log (4 * Real.pi * ((d : ℝ) - s.val))
      let f (y : F.Slice s) := -Real.log (F.regularPartHeatKernel x ⟨s,y⟩) - A
      μ U = 1 → -ε/2 ≤ (∫ y, f y ∂μ) - n/2 →
        ENNReal.ofReal (ε * (Real.sqrt ((d : ℝ)-s.val)/2)) ≤
          P.originalAncientChartRadius σ φ d p := by
  obtain ⟨ε,hε,reg⟩ := exists_original_radius_floor_of_pointed_nash_limit E N
  refine ⟨ε,hε,?_⟩
  intro h L hh Q P full conc pole σ hσ ι K s φ p d before F x μ U n A f mass threshold
  obtain ⟨xs,hxs,times,rad⟩ := P.original_chart_radius_open_representatives full σ hσ φ p d
  let js := {i : ι // s.val ∈ interior (K i).lim.times}
  have limit := (P.original_nash_limit_on_full_mass_ancient_atlas full conc σ hσ
    (fun i : js => K i.val) s (fun i => i.property) x xs ∅ hxs before pole mass).1.2
  let T (i : ℕ) : ℝ := (xs i).time
  have time : Tendsto T atTop (𝓝 (d : ℝ)) :=
    tendsto_const_nhds.congr' (times.mono fun i hi => hi.symm)
  have top : ∀ᶠ i in atTop, T i ≤ h := .of_forall fun i => (xs i).time.2.1.2.le
  have floor := reg P σ hσ.tendsto_atTop T (fun i => (xs i).point.val)
    time before top threshold limit
  rw [← rad]
  exact le_limsup_of_frequently_le floor.frequently

end RicciFlow.VolumeDichotomy
