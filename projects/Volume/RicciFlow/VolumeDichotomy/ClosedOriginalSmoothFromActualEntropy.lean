/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalJointPoleRepresentatives
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlasNash
import RicciFlow.VolumeDichotomy.ClosedOriginalPointedEntropyRadius
import RicciFlow.VolumeDichotomy.ClosedOriginalSmoothRadiusExtraction

/-! # An intrinsic heat criterion for smooth convergence on the prescribed rows

Only the earlier atlas is given. The tested pole in the strict past need not
be represented by a chart. Its actual transition measure supplies the
limiting entropy used on the original closed slabs.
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


set_option maxHeartbeats 650000 in
-- The Nash limit and radius floor use two dependent presentations of the same physical poles.
/-- High limiting pointed entropy at a single positive age gives smooth
convergence at the specified pole on the original selected rows. -/
theorem exists_original_smooth_locus_threshold_of_actual_potential_mean
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] (N : Type u) [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
      (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
      (full : Q.times = Iic h) (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
      (_ : Q.HasSingletonSlice h) (σ : ℕ → ℕ), StrictMono σ → ∀ {ι : Type*}
      (K : ι → ConvergenceChart (physicalRows[P,σ]) (physicalMaps[P,σ]) ∅)
      (s : (P.originalOpenPairs none).times) (z : (P.originalOpenPairs none).flow.SpaceTime)
      (before : (s : ℝ) < z.time),
      let F := (P.originalOpenPairs none).flow
      let μ := F.kernel s z.time before.le z.point
      let U := ⋃ i : {i // s.val ∈ interior (K i).lim.times},
        range ((K i.val).lim.slice ⟨s,interior_subset i.property⟩)
      let n := (Module.finrank ℝ E : ℝ)
      let A := n/2 * Real.log (4 * Real.pi * ((z.time : ℝ) - s.val))
      let f (y : F.Slice s) := -Real.log (F.regularPartHeatKernel z ⟨s,y⟩) - A
      μ U = 1 → -ε/2 ≤ (∫ y, f y ∂μ) - n/2 → z ∈ P.originalSelectedSmoothLocus full conc σ := by
  obtain ⟨ε,hε,reg⟩ := exists_original_radius_floor_of_pointed_nash_limit E N
  refine ⟨ε,hε,?_⟩
  intro h L hh Q P full conc pole σ hσ ι K s z before F μ U n A f mass threshold
  obtain ⟨X,xs,base,hX,conv,eventual⟩ :=
    P.original_joint_representatives_on_prescribed_rows conc σ hσ z
  let indices := {i : ι // s.val ∈ interior (K i).lim.times}
  have limit := (P.original_nash_limit_on_full_mass_ancient_atlas full conc σ hσ
    (fun i : indices => K i.val) s (fun i => i.property) z xs ∅ conv before pole mass).1.2
  let T (i : ℕ) : ℝ := (xs i).time
  have time : Tendsto T atTop (𝓝 (z.time : ℝ)) :=
    ((physicalMaps[P,σ]).pointConvergesWithin_iff _ _ _).mp conv |>.1
  have upper : ∀ᶠ i in atTop, T i ≤ h := .of_forall fun i => (xs i).time.2.1.2.le
  have floor := reg P σ hσ.tendsto_atTop T (fun i => (xs i).point.val)
    time before upper threshold limit
  apply P.original_selected_smooth_of_positive_original_subsequence full conc pole z X base hX
    σ hσ (mul_pos hε (half_pos (Real.sqrt_pos.mpr (sub_pos.mpr before))))
  filter_upwards [floor,eventual] with i radius eq
  let R (y : (P.poleRows (some (σ i))).flow.SpaceTime) := curvatureRadius
    (toSolutionOn (P.metric (σ i)) (closedPoleSlab (P.depth (σ i)) h hh)) y.point.val y.time
  exact radius.trans_eq (congrArg R eq)

end RicciFlow.VolumeDichotomy
