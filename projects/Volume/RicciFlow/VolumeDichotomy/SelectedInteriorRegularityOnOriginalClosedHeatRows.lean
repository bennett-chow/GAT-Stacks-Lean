/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ActualPrescribedStageTestsOnRepresentativeRows
import RicciFlow.VolumeDichotomy.CalibratedPresentedTangentWithHeatCenterTests
import RicciFlow.VolumeDichotomy.SelectedPoleFromClosedHeatCenterGeometry
import RicciFlow.VolumeDichotomy.ClosedTangentPhysicalAndRebasedLawsOnOneSequence
import RicciFlow.VolumeDichotomy.SelectedPresentation
import RicciFlow.VolumeDichotomy.SelectedSlicesOnPresentedCorrespondence
import RicciFlow.VolumeDichotomy.ClosedSelectedTangentNativeEntropy
import RicciFlow.VolumeDichotomy.ClosedOriginalRadiusSingularDimension
import RicciFlow.VolumeDichotomy.ClosedPoleCoversRegularTimes
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius

/-! # All interior poles are regular from pinching and growth on the original closed rows -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Structure
open Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {W : CandidateCanonicalLimitWitness (N := N) g f hn o} {μ : M → ℝ → Measure M}
  {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)}
  {h : ℝ} {hh : 0 < h} {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ}
  {extra : ℕ → Set M → ℕ → Prop}

namespace SelectedScalarLimit
variable (Z : SelectedScalarLimit W μ p hp hh hs R extra)

set_option maxHeartbeats 2400000 in
-- The original pole and its two reindexed physical clocks occur in dependent slice types.
set_option backward.isDefEq.respectTransparency false in
/-- Every strict interior pole of the selected scalar limit is spacetime regular.
The same selected closed tangent carries the pole entropy, the Ricci pinching
and a uniform fourth-power lower bound on balls retaining heat. -/
theorem interior_pole_regular_from_original_closed_heat_centers
    [CompactSpace N] [NeZero (Module.finrank ℝ E)] (dim : Module.finrank ℝ E = 4)
    (radius : BamlerCurvatureRadiusStatement E N)
    (trajectories : ClosedSelfsimilarTrajectoryRegularityStatement E N)
    {b : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Z.limit.limit Z.limit.allTimes hb).Slice ⟨0, by simp⟩) :
    Z.limit.limit.flow.IsRegularPoint
      (closedLimitInteriorPole Z.limit.limit Z.limit.allTimes hb z) := by
  classical
  let Q := Z.limit.limit
  let full := Z.limit.allTimes
  have hH := (Z.limit.bounds _ Subset.rfl).concentrated
  have conc : Q.flow.IsHConcentrated (bamlerHn 4) := by simpa only [dim] using hH
  have chart := futureContinuousClosedLimitRegularSliceExistence_of_pole_covers
    (closedTerminalPoleSingularCoverStatement_of_closed_flow_radius_theorems
      radius.toUnitSplitStatic radius.toClosedPastThreeSplitUnitRegularity)
    dim hh.le Z.entropyFloor Q Z.limit.futureContinuous conc Z.limit.pole ⟨Z.presentation⟩ full hb
  obtain ⟨A⟩ := exists_interiorReferenceChart Q full hb chart
  have hd : Tendsto (fun i => (Z.presentation.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Z.presentation.depth_tendsto
  obtain ⟨j,hj⟩ := eventually_atTop.mp (hd.eventually (eventually_gt_atTop (-b)))
  let tail (i : ℕ) := i+j
  have strict : StrictMono tail := fun _ _ hij => Nat.add_lt_add_right hij j
  let P := Z.presentation.subsequence tail strict.tendsto_atTop
  have mem (i : ℕ) : b ∈ (closedPoleSlab (P.depth i) h hh.le).carrier := by
    refine ⟨?_,hb.le⟩
    change -((Z.presentation.depth (i+j) : ℝ) + 1) ≤ b
    linarith only [hj (i+j) (Nat.le_add_left j i)]
  let B := closedInteriorBasedPole Q full hb z
  let times : ∀ o, (B : ℝ) ∈ (P.poleRows o).times := fun o => match o with
    | none => B.property
    | some i => by
        change (B : ℝ) ∈ (closedPoleSlab (P.depth i) h hh.le).carrier
        simpa only [B,closedInteriorBasedPole,closedLimitInteriorPole,add_zero] using mem i
  obtain ⟨xs,same,conv,budget,_,choose⟩ := P.exists_original_calibrated_tangent_stages dim
    radius.toUnitSplitStatic radius.toClosedPastThreeSplitUnitRegularity hH full
    Z.limit.pole hb z mem
  let ε (k : ℕ) : ℝ := (1 / 2) * (1 / ((k : ℝ) + 1))
  have tol (k : ℕ) : ε k ∈ Ioo (0 : ℝ) 1 := by
    have up : 1 / ((k : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by dsimp [ε]; positivity, by dsimp [ε]; linarith⟩
  have zero : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/2 : ℝ)
  obtain ⟨C⟩ := choose ε tol zero
  let scale k := (2 : ℝ≥0)^C.exponent k
  let F k := closedTangentSourcePair (closedLimitInteriorPast Q full hb) z (scale k)
  obtain ⟨T⟩ := exists_closedTangentSourceLimit F C.stage
  have past := Z.concentrated dim
  obtain ⟨S,_,_,rows,old,_,_,aligned,_⟩ := C.exists_physical_and_rebased_laws_on_one_sequence
    (IsHConcentrated.restrict Q.flow hH _) (fun k => (tol k).1) zero Z.regular_ae T
  let t : T.limit.times := ⟨S.time,S.mem_times none⟩
  obtain ⟨q⟩ := T.limit.nonempty_slice t
  have growth : Tendsto (fun n => (scale (T.seq n) : ℝ)) atTop atTop := by
    simpa only [scale,Function.comp_def,NNReal.coe_pow,NNReal.coe_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).comp
        (C.growing.comp T.strict).tendsto_atTop
  have ric := fun φ s ht x v =>
    ricciTensor_nonnegative_of_curvatureOperator_nonnegative _ _ (Z.cone φ s ht x) v
  obtain ⟨V⟩ := S.exists_retained_centers_with_native_heat_mass_and_ball_volume
    Z.intrinsic growth past ric A q
  have carry (t₀ : ℝ) (eq : t₀ = b) (tm : ∀ o, t₀ ∈ (P.poleRows o).times)
      (pt : ∀ o, (P.poleRows o).flow.Slice ⟨t₀,tm o⟩)
      (cv : P.comparison.PointConvergesWithin (fun o => ⟨t₀,tm o⟩) pt ∅) :
      ∃ (tm' : ∀ o, b ∈ (P.poleRows o).times)
        (pt' : ∀ o, (P.poleRows o).flow.Slice ⟨b,tm' o⟩),
        (∀ i, (pt' (some i)).val = (pt (some i)).val) ∧
          P.comparison.PointConvergesWithin (fun o => ⟨b,tm' o⟩) pt' ∅ := by
    subst t₀
    exact ⟨tm,pt,fun _ => rfl,cv⟩
  have converge : P.comparison.PointConvergesWithin (fun o => ⟨B,times o⟩) xs ∅ := by
    apply conv.pointConvergesWithin
    change Q.times ∩ Iio (B : ℝ) ⊆ Iic h ∩ Iio (B : ℝ)
    exact fun _ ht => ⟨full ▸ ht.1,ht.2⟩
  obtain ⟨tm,pt,pts,cv⟩ := carry B
    (by simp only [B,closedInteriorBasedPole,closedLimitInteriorPole,add_zero]) times xs converge
  obtain ⟨σ,mono,tests⟩ := C.heat_center_tests_on_prescribed_representative_rows
    dim Z.limit.pole conc radius tm pt pts cv T.seq T.strict T.limit S Z.intrinsic ric V
    ε (fun k => (tol k).1) rows old aligned
  let κ := S.subseq ∘ V.rows
  have increasing : StrictMono κ := S.strict.comp V.strict
  obtain ⟨X,_,_,_,similar,anchor,bounds,_⟩ := C.presented_tangent_with_closed_heat_center_tests
    T κ increasing S.time (fun k => (tol k).1) zero (fun k => (rows k).row ∘ σ k)
    (fun k => (rows k).strict.comp (mono k))
    (fun m => tests (1 / ((m : ℝ) + 1)) (by positivity))
  have orig : (⟨⟨B,times none⟩,xs none⟩ : Q.flow.SpaceTime) =
      closedLimitInteriorPole Q full hb z := by
    rw [same]
    rfl
  change Tendsto X.presentation.unitNashAnchor atTop
    (𝓝 (⨆ r, ambientPointedNashBefore Q full ⟨⟨B,times none⟩,xs none⟩ r)) at anchor
  rw [orig] at anchor
  exact Z.regular_interior_pole_of_closed_heat_center_tests_at_time dim radius trajectories hb z X
    (zero.comp (T.strict.comp increasing).tendsto_atTop) similar anchor
    ⟨S.time,X.all_times.ge S.negative.le⟩ S.negative bounds

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
