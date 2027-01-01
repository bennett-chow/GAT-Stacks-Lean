/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCountedSliceBand
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientStarVolume
import RicciFlow.VolumeDichotomy.ClosedOriginalLowRadiusLimitCover
import RicciFlow.VolumeDichotomy.ClosedRegularVolumeFromSlicePacking
import RicciFlow.VolumeDichotomy.ClosedSlicePackingFiniteCover
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientPointConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OpenRestrictionVolume

/-! # Integrated small-radius packing on the single original ancient spacetime -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) :
    MeasurableSpace V := borel V
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) : BorelSpace V := ⟨rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
  (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))

/-- One finite original parabolic cover works for the whole observation band on
the ancient presentation. Integrating the native slice-volume estimate on each ball
retains the squared-radius time factor, with no lower end of the ancient time axis. -/
theorem original_ancient_low_radius_spacetime_packing (hdim : Module.finrank ℝ E = 4)
    (hpole : Q.HasSingletonSlice h) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (A : ℝ≥0) :
    let F := (P.originalOpenPairs none).flow
    let hS := P.original_strict_past_setting full hH
    let reg := regularSpacetime (P := P.originalOpenPairs) hS.ordConnected_times
      (P.originalOpenPairs_nontrivial full) hS.regularPartsCompatible'
    let past (z : F.SpaceTime) : (closedLimitStrictPast Q full).SpaceTime :=
      ⟨⟨z.time,z.time.2.1⟩, z.point⟩
    ∃ B : ℝ, 0 < B ∧ ∃ c : ℝ≥0, 0 < c ∧ ∀ r : ℝ≥0, 0 < r → r < 1 →
      ∀ (T : Set ℝ), MeasurableSet T → T ⊆ Iio h → ∀ S : ℝ → Set F.regularPart,
        (∀ t ∈ T, ∀ z ∈ S t, z.val ∈ P.originalOpenSmoothLocus full hH ∧
          past z.val ∈ closedPastPoleCoverWindow Q full p s A ∧
          ∃ y : ∀ o, (P.poleRows o).flow.SpaceTime, y none = P.originalOpenPoint none z.val ∧
            P.comparison.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
            limsup (fun i => P.rowCurvatureRadius i (y (some i))) atTop < (c * r : ℝ≥0)) →
        (∫⁻ t in T, (reg none).sliceVolume t (S t)) ≤
          ENNReal.ofReal (B * (r : ℝ) ^ 3 * Real.sqrt r) := by
  classical
  intro F hS reg past
  let d : ℝ≥0 := 5 / 2
  obtain ⟨K, hK, c, hc, count⟩ := P.original_window_power_cover_of_small_row_limsup full p
    hpole hdim h17 hthree s A d (by norm_num [d])
  let D := 256 * closedPastCoarseVolumeConstant
  have pos : 0 < D := mul_pos (by norm_num) closedPastCoarseVolumeConstant_pos
  refine ⟨2 * K * D,mul_pos (mul_pos (by norm_num) hK) pos,c,hc,?_⟩
  intro r hr small T meas pastTime S active
  let U := ⋃ t ∈ T, (fun z : F.regularPart => past z.val) '' S t
  obtain ⟨C,card,cover⟩ := count r hr small U (by
    intro y hy
    obtain ⟨t,ht,z,hz,rfl⟩ := mem_iUnion₂.mp hy
    exact (active t ht z hz).2.2)
  let O (j : C) : Set F.regularPart :=
    {z | P.originalOpenPoint none z.val ∈ Q.flow.starBall j.val r}
  have hb (j : C) : (j.val.time : ℝ) - (r^2 : ℝ≥0) ∈ Q.times := full.ge
    (mem_Iic.mpr ((sub_le_self _ (r^2).coe_nonneg).trans (mem_Iic.mp (full.le j.val.time.2))))
  have countC : (Fintype.card C : ℝ) ≤ K * (r : ℝ) ^ (-5 / 2 : ℝ) := by
    rw [Fintype.card_coe]
    simpa [d,neg_div] using card
  apply time_integrated_counted_parabolic_windows_power_le (fun j : C => (j.val.time : ℝ))
    (show 0 < (r : ℝ) from hr) pos.le countC T meas
  intro t ht
  let ts : Iio h := ⟨t,pastTime ht⟩
  apply slice_packing_le_counted_parabolic_windows (reg none) O (fun j => (j.val.time : ℝ))
    (r : ℝ) (D * (r : ℝ) ^ 4) t (S t)
  · intro z hz
    have member := cover ⟨past z.val,⟨mem_iUnion₂.mpr ⟨t,ht,⟨z,hz,rfl⟩⟩,
      (active t ht z hz).2.1⟩,rfl⟩
    obtain ⟨j,hj,inBall⟩ := mem_iUnion₂.mp member
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,inBall⟩
  · rintro _ ⟨φ,rfl⟩ htφ j
    let τ : Q.times := ⟨t,full.ge (mem_Iic.mpr ts.2.le)⟩
    have op := Q.flow.isOpen_parabolicNeighborhood_slice j.val r (r^2) (r^2) (hb j) τ
    change IsOpen {x | P.originalOpenPoint none (φ.toSpaceTime (x,⟨t,htφ.1⟩)) ∈
      Q.flow.starBall j.val r}
    rw [starBall_eq_parabolicBall (hb j)]
    exact op.preimage (φ.continuous_slice_of_lipschitz ⟨t,htφ.1⟩)
  · intro j z hz
    exact time_mem_Icc_of_mem_starBall hz
  · intro j
    have bnd := P.original_ancient_all_center_ball_sliceVolume_le full hH hdim j.val ts r hr
      (S t ∩ O j) (fun z hz _ => (active t ht z hz.1).1) inter_subset_right
    convert bnd using 1
    congr 1
    dsimp only [D]
    push_cast
    ring

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
