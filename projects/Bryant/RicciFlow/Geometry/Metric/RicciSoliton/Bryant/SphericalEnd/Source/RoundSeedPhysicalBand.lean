/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedBandTracking
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedSynchronousNeighborhood

/-! # Finite synchronized original convergence charts on compact connected round bands -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry
open scoped Topology
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "V" => ofConjugateHeatFlowSupport μ
variable {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

private theorem RadiusAtlas.exists_trackPatch (D : B.RadiusAtlas p)
    (hround : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry (V)) {T : ℝ}
    (θ : RoundSliceMarking (V) T) (x : RoundCylinder) :
    ∃ W : RoundTrackPatch (V) T, (∃ j, W.chart = (D.chart j).lim) ∧ x ∈ W.patch θ := by
  let z : (V).flow.SpaceTime := ⟨⟨T, θ.mem⟩, θ.equiv.symm x⟩
  have hrad := D.radius_pos_of_round_seed hround e z θ.neg
  obtain ⟨j, ⟨q, t⟩, he⟩ := D.mem_chart_of_positive_radius z θ.neg hrad
  have ht : (t : ℝ) = T := congrArg (fun w : (V).flow.SpaceTime => (w.time : ℝ)) he
  obtain ⟨t, hmem⟩ := t
  dsimp at ht
  subst t
  have hnh := D.chart_times_mem_nhds j (q, ⟨T, hmem⟩) θ.neg (he ▸ hrad)
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnh
  obtain ⟨a', haa, ha'⟩ := exists_between ha
  obtain ⟨b', hb', hbb⟩ := exists_between (lt_min hb θ.neg)
  let W : RoundTrackPatch (V) T :=
    { chart := (D.chart j).lim
      center := q
      left := a'
      right := b'
      interior := ⟨ha', hb'⟩
      neg := (lt_min_iff.mp hbb).2.le
      in_chart := fun s hs => (D.chart j).lim.mem_openTimes_of_mem_nhds
        (mem_of_superset (Ioo_mem_nhds (haa.trans_le hs.1)
          (hs.2.trans_lt (lt_min_iff.mp hbb).1)) hsub) }
  refine ⟨W, ⟨j, rfl⟩, q, mem_connectedComponent, ?_⟩
  change θ.equiv ((D.chart j).lim.slice ⟨T, hmem⟩ q) = x
  have hc : (D.chart j).lim.slice ⟨T, hmem⟩ q = θ.equiv.symm x :=
    eq_of_heq (MetricFlow.SpaceTime.mk.inj he).2
  rw [hc, θ.equiv.apply_symm_apply]

/-- At a marked reference time choose genuine original convergence charts covering
the compact band. At every sufficiently close marked slice the entire family has
one synchronous spatial placement, independent of the chart and the point. -/
theorem RadiusAtlas.exists_synchronous_physical_band (D : B.RadiusAtlas p)
    (hround : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry (V))
    {T : ℝ} (θ : RoundSliceMarking (V) T) (K : Set RoundCylinder)
    (hK : IsCompact K) (hc : IsPreconnected K) :
    ∃ (W : RoundCylinder → RoundTrackPatch (V) T) (J : Finset RoundCylinder),
    (∀ i ∈ J, ∃ j : D.chartIndex, (W i).chart = (D.chart j).lim) ∧
    K ⊆ ⋃ i ∈ J, (W i).patch θ ∧
    ∀ᶠ s in 𝓝 T, ∀ η : RoundSliceMarking (V) s, ∃ A : RoundMotion,
      ∀ i ∈ J, (K ∩ (W i).patch θ).Nonempty →
        ∃ hs : s ∈ Ioo (W i).left (W i).right, ∀ q ∈ connectedComponent (W i).center,
          A.map ((W i).mark (W i).interior θ q) = (W i).mark hs η q := by
  classical
  choose W hi hw using D.exists_trackPatch hround e θ
  have hTI : (V).flow.TransitionsTimeIndependent :=
    transitionsTimeIndependent_of_isHConcentrated RicciFlow.Analysis.Heat.localInitialRegularity
      (D.setting.hConcentrated none)
  obtain ⟨J, hJ, hsyn⟩ := exists_common_roundMotion_on_compact hround e hTI θ W K hK hc
    (fun x _ => mem_iUnion.mpr ⟨x, hw x⟩)
  exact ⟨W, J, fun i _ => hi i, hJ, hsyn⟩

end BryantBlueprint.PhysicalSourceSlabs
