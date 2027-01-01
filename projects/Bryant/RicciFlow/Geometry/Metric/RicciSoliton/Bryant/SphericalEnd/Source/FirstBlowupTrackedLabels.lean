/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupBallGeometry
import RicciFlow.Bamler.MetricFlow.OriginalSupportChartContinuity

/-! # Tracking closed spatial labels under convergence in a first-blowup chart -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology NNReal
namespace BryantBlueprint.FirstBlowupSlab
universe u v
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)
  {F : MetricFlow.{u} (Ioc a b)} {ν : F.ConjugateHeatFlow}
  {ρ : ℕ → ℕ} {U J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (B.nativePairs B.rescaled ν ρ o).flow) U}
local notation "Ps" => B.nativePairs B.rescaled ν ρ
local notation "Q" => ofConjugateHeatFlowSupport ν

/-- Measured-spacetime convergence of a sequence of original spatial labels, at
the specified first-blowup times. The labels can be reused at different times. -/
def SpatialLabelsConverge (κ : ℕ → ℕ) (x : ℕ → S.Space) (r : ℕ → Ioo a b)
    (z : (Q).flow.SpaceTime) : Prop :=
  let zs (n : ℕ) : (Ps (some (κ n))).flow.SpaceTime :=
    ⟨⟨r n, Ioo_subset_Ioc_self (r n).2⟩, B.stageSlicePoint (ρ (κ n)) _ (r n).2.2 (x n)⟩
  let v := extend (P := fun o => Ps (o.map κ)) z zs
  (C.reindex (Option.map κ)).PointConvergesWithin (fun o => (v o).time)
    (fun o => (v o).point) J

/-- If the same original labels converge at one time of a chart, they converge
at every other time throughout the chart window. Both the testing times and
the original spatial labels may vary with the stage. -/
theorem spatialLabelsConverge_on_chart (K : ConvergenceChart (Ps) C J) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) {c d : ℝ} (hw : Icc c d ⊆ interior K.lim.times) (hd : d < b)
    (p₀ : K.lim.Carrier) {r s : Icc c d} {x : ℕ → S.Space} {rs ss : ℕ → Ioo a b}
    (hrs : ∀ᶠ n in atTop, (rs n : ℝ) ∈ Icc c d)
    (hss : ∀ᶠ n in atTop, (ss n : ℝ) ∈ Icc c d)
    (hs : Tendsto (fun n => (ss n : ℝ)) atTop (𝓝 (s : ℝ)))
    (h : B.SpatialLabelsConverge (C := C) (J := J) κ x rs
      (K.lim.toSpaceTime (p₀, ⟨r, interior_subset (hw r.2)⟩))) :
    B.SpatialLabelsConverge (C := C) (J := J) κ x ss
      (K.lim.toSpaceTime (p₀, ⟨s, interior_subset (hw s.2)⟩)) := by
  let Z (v : ℕ → Ioo a b) (n : ℕ) : (Ps (some (κ n))).flow.SpaceTime :=
    ⟨⟨v n, Ioo_subset_Ioc_self (v n).2⟩, B.stageSlicePoint (ρ (κ n)) _ (v n).2.2 (x n)⟩
  obtain ⟨w, hwe, hwc⟩ := (K.converges_iff κ hκ p₀ ⟨r, interior_subset (hw r.2)⟩ (Z rs)).mp h
  apply (K.converges_iff κ hκ p₀ ⟨s, interior_subset (hw s.2)⟩ (Z ss)).mpr
  refine ⟨fun n => ((w n).1,(ss n : ℝ)), ?_, ((continuous_fst.tendsto _).comp hwc).prodMk_nhds hs⟩
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  have hleft (r : ℝ) (hr : r ∈ Ioc a b) : ∃ v ∈ Ioc a b, v < r := by
    obtain ⟨v, hv, hvr⟩ := exists_between hr.1
    exact ⟨v, ⟨hv, hvr.le.trans hr.2⟩, hvr⟩
  filter_upwards [hwe, hrs, hss, hκ.tendsto_atTop.eventually K.eventually_embedding]
    with n hn hrn hsn hE
  obtain ⟨hnw, _, he⟩ := hn
  have htime : (w n).2 = (rs n : ℝ) := congrArg
    (fun z : (Ps (some (κ n))).flow.SpaceTime => (z.time : ℝ)) he
  have hstage : Icc c d ⊆ (K.chart (κ n)).openTimes := fun y hy =>
    ⟨hE.1 (interior_subset (hw hy)), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (isOpen_interior.mem_nhds (hw hy)) (interior_subset.trans hE.1))⟩
  refine ⟨(hstage hsn).1, interior_subset (hw hsn), ?_⟩
  have heq := congrArg (fun z : (Ps (some (κ n))).flow.SpaceTime => z.point.val) he
  let y := K.toCarrier (κ n) (w n).1
  change (((K.chart (κ n)).slice ⟨(w n).2,hnw⟩ y).val : S.Space) = x n at heq
  have hwrs : (⟨(w n).2,hnw⟩ : (K.chart (κ n)).times) = ⟨rs n,(hstage hrn).1⟩ :=
    Subtype.ext htime
  rw [hwrs] at heq
  apply congrArg (SpaceTime.mk _)
  apply Subtype.ext
  exact (SmoothFlow.original_support_worldline ordConnected_Ioc hleft (B.ricci (ρ (κ n)))
    (B.rescaled (ρ (κ n))) B.greatest (B.physicalPole (ρ (κ n))) (K.chart (κ n)) hstage hd y
    ⟨ss n, hsn⟩ ⟨rs n, hrn⟩).trans heq

end BryantBlueprint.FirstBlowupSlab
