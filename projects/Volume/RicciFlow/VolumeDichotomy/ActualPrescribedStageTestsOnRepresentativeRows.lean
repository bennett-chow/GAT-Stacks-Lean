/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedNormalizedCoreForOriginalTerminalMass
import RicciFlow.VolumeDichotomy.CalibratedStageMassInOriginalTerminalBalls
import RicciFlow.VolumeDichotomy.SelectedSourceStageTestsForTheInteriorHeatLaw
import RicciFlow.VolumeDichotomy.SelectedTangentSourceNeighborhoodVolume

/-! # The two heat-center tests on the calibrated closed rows of the selected scalar limit -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance {I : Set ℝ} (Q : MetricFlowPair.{u} I) (t : Q.times) :
    MeasurableSpace (Q.flow.Slice t) := Q.flow.measurableSpace t

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h b L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  {P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q}
  {full : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
  {budget W : ℝ} {ε : ℕ → ℝ} {poles : ℕ → N}
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

set_option maxHeartbeats 2000000 in
-- Reduction tracks both native time indices and the physical metric of each closed stage.
set_option backward.isDefEq.respectTransparency false in
/-- The four-dimensional source sign and source volume propagate to genuine inner
closed rows using the two actual kernel laws. The chart sequences are fixed first.
Each heat threshold then has one positive volume coefficient at all sufficiently
late represented scales, all sufficiently late inner rows and every tested radius. -/
theorem OriginalCalibratedTangentStages.heat_center_tests_on_prescribed_representative_rows
    (C : P.OriginalCalibratedTangentStages full hb z budget ε poles W)
    (dim : Module.finrank ℝ E = 4) (pole : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (radius : BamlerCurvatureRadiusStatement E N)
    (times : ∀ o, b ∈ (P.poleRows o).times) (xs : ∀ o, (P.poleRows o).flow.Slice ⟨b, times o⟩)
    (pts : ∀ i, (xs (some i)).val = poles i)
    (converges : P.comparison.PointConvergesWithin (fun o => ⟨b, times o⟩) xs ∅)
    (ι : ℕ → ℕ) (strict : StrictMono ι) (T : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (S : SelectedInteriorTangentSlices Q full hb z T (fun n => (2 : ℝ≥0) ^ C.exponent (ι n)))
    (hint : ∀ t, (closedLimitStrictPast Q full).IsIntrinsicAt t)
    (ric : ∀ φ : (closedLimitStrictPast Q full).RegularChart,
      ∀ t ∈ φ.openTimes, ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x, 0 ≤ ricciTensor (φ.metric t) x v v)
    {q : T.flow.Slice ⟨S.time, S.mem_times none⟩} (V : S.SourceCentersWithVolume hint q)
    (err : ℕ → ℝ) (positive : ∀ k, 0 < err k)
    (B : ∀ k, RetainedSliceProbabilityRows (C.stage k).poleRows (C.stage k).comparison S.time)
    (old : ∀ k, RetainedSliceProbabilityRows P.poleRows P.comparison
      (b + S.time / (((2 : ℝ≥0) ^ C.exponent k : ℝ≥0) : ℝ)^2))
    (aligned : ∀ k, (old k).row = C.row k ∘ (B k).row) :
    ∃ σ : ℕ → ℕ → ℕ, (∀ k, StrictMono (σ k)) ∧ ∀ β > (0 : ℝ),
      ∃ κ > (0 : ℝ), ∀ᶠ n in atTop, ∀ᶠ j in atTop,
        let k := ι (S.subseq (V.rows n))
        let i := (B k).row (σ k j)
        ClosedHeatCenterBoundsAtScale ((C.stage k).metric i S.time)
          ((C.stage k).sliceKernel S.time i) β (err k) κ
          (((2 : ℝ≥0) ^ C.exponent k : ℝ≥0) : ℝ) := by
  classical
  let scale (k : ℕ) := (2 : ℝ≥0) ^ C.exponent k
  have growth : Tendsto (fun n => (scale (ι n) : ℝ)) atTop atTop := by
    simpa only [scale, Function.comp_def, NNReal.coe_pow, NNReal.coe_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).comp
        ((C.growing.comp strict).tendsto_atTop)
  choose σ mono charts using fun k => C.exhaust_physical_source_on_prescribed_rows dim pole conc
    radius k (B k).row (B k).strict
  refine ⟨σ,mono,?_⟩
  intro β hβ
  obtain ⟨D,hD,transfer⟩ := C.terminal_mass_near_all_based_heat_centers pole conc times xs
    pts converges hβ
  obtain ⟨A,hA,core⟩ := V.original_terminal_mass_in_scaled_chart_test_ball S hint growth
    conc pole (β/2) (half_pos hβ)
  obtain ⟨γ,hγ,volume⟩ := S.source_ball_lower_in_growing_neighborhood hint growth ric V
  let cst := 8*(A+D+1)
  have hcst : 0 ≤ cst := by dsimp [cst]; positivity
  let coeff := γ/(cst+2)^4
  have coeffPos : 0 < coeff := by dsimp [coeff]; positivity
  refine ⟨coeff / (4 * 3^4), by positivity, ?_⟩
  filter_upwards [core,volume cst hcst] with n mass lower
  let l := V.rows n
  let k := ι (S.subseq l)
  let c := scale k
  let oldTime := S.physicalTime l
  let source := S.normalized hint l
  let oldModel := S.original hint l
  let law := (closedOriginalStrictPastPair Q full).conjugate.probability oldTime
  let row := (B k).row
  let original := P.subsequence (C.row k ∘ row) ((C.strict k).comp (B k).strict).tendsto_atTop
  let g (i : ℕ) := (C.stage k).metric (row i) S.time
  let based := fun i => (C.stage k).sliceKernel S.time (row i)
  have hscale : 1 ≤ (c : ℝ) := by
    change 1 ≤ (((2 : ℝ≥0) ^ C.exponent k : ℝ≥0) : ℝ)
    norm_cast
    exact one_le_pow₀ (by norm_num)
  apply eventually_interior_heat_center_bounds_from_physical_source source.model.metric (V.point n)
    (source.riemannianMetricComplete.closedEBall_isCompact _) g (original.sliceKernel oldTime)
    based (original.eventually_sliceKernel_probability_at_physical_time oldTime oldTime.2.le)
    (fun U => law.toMeasure.real (oldModel.identify '' U))
    hA hD hscale (positive k) coeffPos mass (σ k)
  · exact charts k ⟨S.time,S.native_mem_times l⟩ (S.physical_good l) (hint _) (V.point n)
  · have t := (mono k).tendsto_atTop.eventually
      (transfer k S.time S.negative (B k) (old k) (aligned k))
    have clock : (oldTime : ℝ) = b + S.time / (c : ℝ)^2 :=
      interiorRescaledPhysicalTime_coe Q full hb z c ⟨S.time,S.native_mem_times l⟩
    change ∀ᶠ i in atTop, ∀ y, β ≤ (based (σ k i)).real
      (riemannianClosedBallOf (g (σ k i)) y 3) →
        β/2 ≤ (P.sliceKernel (oldTime : ℝ) (C.row k (row (σ k i)))).real
          (riemannianClosedBallOf (g (σ k i)) y ((c : ℝ)*D))
    rw [clock]
    simpa only [aligned k, Function.comp_apply] using t
  · exact S.normalized_source_ricci_nonnegative hint ric l
  · exact lower

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
