/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedRegularity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedSynchronousCarrier
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper

/-! # Synchronous round spatial charts around every point of the original seed -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "V" => ofConjugateHeatFlowSupport μ
variable {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- Transfer the actual original-radius smoothness witness to the
terminal correspondence to get an open-time regular point. -/
theorem RadiusAtlas.isRegularPoint_of_positive_radius (D : B.RadiusAtlas p)
    (z : (V).flow.SpaceTime) (hz : (z.time : ℝ) < 0) (hr : 0 < D.radius z) :
    (V).flow.IsRegularPoint z := by
  have hmem : IsSmoothAt D.correspondence ∅ D.ordConnected D.nontrivial D.compatible z :=
    Classical.not_not.mp (fun hn => hr.ne' ((D.zero_iff z hz).mpr hn))
  obtain ⟨W⟩ := hmem
  have hiff := D.point_iff id
  rw [Option.map_id] at hiff
  have hW : IsSmoothAt D.terminalCorrespondence {0} D.ordConnected D.nontrivial D.compatible z :=
    ⟨{ scale := W.scale, scale_pos := W.scale_pos, point := W.point,
       converges := (hiff _ _).2 W.converges, regular := W.regular, unscathed := W.unscathed,
       curvature := W.curvature, volume := W.volume, terminal := W.terminal }⟩
  exact (lemma923_chart_uniform_bounded D.setting D.ordConnected D.nontrivial D.compatible z hW
    ⟨0, mem_Iic.mpr le_rfl, hz⟩).1

/-- Every original convergence chart containing a strict-past point of positive
radius is defined on a genuine two-sided real time neighborhood of that point. -/
theorem RadiusAtlas.chart_times_mem_nhds (D : B.RadiusAtlas p) (j : D.chartIndex)
    (q : (D.chart j).lim.Carrier × (D.chart j).lim.times) (ht : (q.2 : ℝ) < 0)
    (hr : 0 < D.radius ((D.chart j).lim.toSpaceTime q)) : (D.chart j).lim.times ∈ 𝓝 (q.2 : ℝ) := by
  let φ := (D.chart j).lim
  have hopen := φ.mem_openTimes_of_isRegularPoint q
    (D.isRegularPoint_of_positive_radius (φ.toSpaceTime q) ht hr)
  have htime := φ.openTimes_mem_nhdsWithin (q.2 : ℝ) hopen
  change φ.openTimes ∈ 𝓝[(V).times] (q.2 : ℝ) at htime
  rw [show 𝓝[(V).times] (q.2 : ℝ) = 𝓝 (q.2 : ℝ) from
    nhdsWithin_eq_nhds.mpr (Iic_mem_nhds ht)] at htime
  exact mem_of_superset htime (fun _ h => h.1)

/-- On the *original* chart of any strict-past point, including at an exceptional
time for the seed isometry, there is one fixed spatial coordinate map into the
round cylinder pulling back its shrinking metric throughout a two-sided time window. -/
theorem RadiusAtlas.exists_synchronous_chart_at (D : B.RadiusAtlas p)
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hround : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry (V)) (z : (V).flow.SpaceTime) (hz : (z.time : ℝ) < 0) :
    ∃ (j : D.chartIndex) (q : (D.chart j).lim.Carrier × (D.chart j).lim.times),
      (D.chart j).lim.toSpaceTime q = z ∧ ∃ (a b : ℝ), a < z.time ∧ (z.time : ℝ) < b ∧
      ∃ hb₀ : b < 0, Icc a b ⊆ (D.chart j).lim.times ∧
      ∃ χ : (D.chart j).lim.Carrier → RoundCylinder,
      Function.Injective χ ∧ IsLocalDiffeomorph (𝓡 (D.chart j).lim.dim) Cyl ∞ χ ∧
      ∀ (s : ℝ) (hs : s ∈ Ioo a b) (x : (D.chart j).lim.Carrier)
        (v w : TangentSpace (𝓡 (D.chart j).lim.dim) x),
        ((D.chart j).lim.metric s).inner x v w = (cylinderSliceMetric ⟨s, hs.2.trans hb₀⟩).inner
          (χ x) (mfderiv (𝓡 (D.chart j).lim.dim) Cyl χ x v)
          (mfderiv (𝓡 (D.chart j).lim.dim) Cyl χ x w) := by
  have hr := D.radius_pos_of_round_seed hround e z hz
  obtain ⟨j, q, hq⟩ := D.mem_chart_of_positive_radius z hz hr
  have ht : (q.2 : ℝ) = z.time := congrArg (fun w : (V).flow.SpaceTime => (w.time : ℝ)) hq
  have hw := D.chart_times_mem_nhds j q (ht ▸ hz) (hq ▸ hr)
  rw [ht] at hw
  obtain ⟨u, v, ⟨hu, hv⟩, huv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hw
  obtain ⟨a, hua, ha⟩ := exists_between hu
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min hv hz)
  have hb₀ := (lt_min_iff.mp hb').2
  have hsub : Icc a b ⊆ (D.chart j).lim.times := fun s hs =>
    huv ⟨hua.trans_le hs.1, hs.2.trans_lt (lt_min_iff.mp hb').1⟩
  have hvol : volume (Ioo a b) ≠ 0 := by simp [Real.volume_Ioo, ha.trans hb]
  obtain ⟨T, hT, hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (ae_restrict_of_ae (ae_round_coordinates_of_seed hround e))
  obtain ⟨θ, hθ⟩ := hh (hT.2.trans hb₀)
  let χ := θ ∘ (D.chart j).lim.slice ⟨T, hsub (Ioo_subset_Icc_self hT)⟩
  obtain ⟨hχ, hm⟩ := regularChart_synchronous_cylinder_metric hround e (D.chart j).lim
    hb₀.le hsub hT θ hθ
  exact ⟨j, q, hq, a, b, ha, hb, hb₀, hsub, χ,
    θ.injective.comp ((D.chart j).lim.injective_slice _), hχ, hm⟩

end BryantBlueprint.PhysicalSourceSlabs
