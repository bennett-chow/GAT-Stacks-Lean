/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientStarVolume
import RicciFlow.VolumeDichotomy.ClosedOriginalLowRadiusLimitCover
import RicciFlow.VolumeDichotomy.ClosedRegularVolumeFromSlicePacking
import RicciFlow.VolumeDichotomy.ClosedSlicePackingFiniteCover
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientPointConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OpenRestrictionVolume

/-! # Small-radius flux on open pieces of the actual ancient regular slice

The counting estimate and each ordinary slice volume refer to the same closed
presentation. The flux only needs continuity on the open domain on which the
cutoff is constructed. Its support can approach the boundary of that domain.
-/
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

/-- A common comparison fraction and packing constant on each terminal window
work for every earlier time and every observation radius. The support is on the
actual open-past smooth-convergence locus. -/
theorem original_ancient_low_radius_slice_packing (hdim : Module.finrank ℝ E = 4)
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
      ∀ (t : Iio h) (S : Set F.regularPart),
      (∀ z ∈ S, z.val ∈ P.originalOpenSmoothLocus full hH ∧
        past z.val ∈ closedPastPoleCoverWindow Q full p s A ∧
        ∃ y : ∀ o, (P.poleRows o).flow.SpaceTime, y none = P.originalOpenPoint none z.val ∧
          P.comparison.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
          limsup (fun i => P.rowCurvatureRadius i (y (some i))) atTop < (c * r : ℝ≥0)) →
      (reg none).sliceVolume t S ≤ ENNReal.ofReal (B * r * Real.sqrt r) := by
  classical
  intro F hS reg past
  let d : ℝ≥0 := 5 / 2
  obtain ⟨K, hK, c, hc, count⟩ := P.original_window_power_cover_of_small_row_limsup full p
    hpole hdim h17 hthree s A d (by norm_num [d])
  let D := 256 * closedPastCoarseVolumeConstant
  have pos : 0 < D := mul_pos (by norm_num) closedPastCoarseVolumeConstant_pos
  refine ⟨K * D, mul_pos hK pos, c, hc, ?_⟩
  intro r hr small t S active
  let T := (fun z : F.regularPart => past z.val) '' S
  obtain ⟨C, card, cover⟩ := count r hr small T (by
    rintro _ ⟨z,hz,rfl⟩
    exact (active z hz).2.2)
  let O (j : C) : Set F.regularPart :=
    {z | P.originalOpenPoint none z.val ∈ Q.flow.starBall j.val r}
  have hb (j : C) : (j.val.time : ℝ) - (r^2 : ℝ≥0) ∈ Q.times := full.ge
    (mem_Iic.mpr ((sub_le_self _ (r^2).coe_nonneg).trans (mem_Iic.mp (full.le j.val.time.2))))
  apply closedSlice_packing_le_of_counted_open_balls (reg none) t S O _ _ (show 0 < (r : ℝ) from hr)
    pos.le _ _
  · intro z hz
    have member := cover ⟨past z.val, ⟨⟨z,hz,rfl⟩,(active z hz).2.1⟩,rfl⟩
    obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp member
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,mem⟩
  · rintro _ ⟨φ,rfl⟩ ht j
    let τ : Q.times := ⟨t,full.ge (mem_Iic.mpr t.2.le)⟩
    have op := Q.flow.isOpen_parabolicNeighborhood_slice j.val r (r^2) (r^2) (hb j) τ
    change IsOpen {x | P.originalOpenPoint none (φ.toSpaceTime (x,⟨t,ht.1⟩)) ∈
      Q.flow.starBall j.val r}
    rw [starBall_eq_parabolicBall (hb j)]
    exact op.preimage (φ.continuous_slice_of_lipschitz ⟨t,ht.1⟩)
  · rw [Fintype.card_coe]
    simpa [d, neg_div] using card
  · intro j
    have bnd := P.original_ancient_all_center_ball_sliceVolume_le full hH hdim j.val t r hr
      (S ∩ O j) (fun z hz _ => (active z hz.1).1) inter_subset_right
    convert bnd using 1
    congr 1
    dsimp only [D]
    push_cast
    ring

/-- The ordinary flux on any open submanifold of the very same slice costs at
most a constant times the square root of the observation radius. -/
theorem original_ancient_open_slice_flux_of_small_row_limsup (hdim : Module.finrank ℝ E = 4)
    (hpole : Q.HasSingletonSlice h) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (A : ℝ≥0) :
    let F := (P.originalOpenPairs none).flow
    let past (z : F.SpaceTime) : (closedLimitStrictPast Q full).SpaceTime :=
      ⟨⟨z.time,z.time.2.1⟩, z.point⟩
    ∃ B : ℝ, 0 < B ∧ ∃ c : ℝ≥0, 0 < c ∧ ∀ r : ℝ≥0, 0 < r → r < 1 →
      ∀ (t : Iio h) (V : Opens (SliceManifold F t 4)) [SigmaCompactSpace V]
        (f : V → ℝ) (D : ℝ), Continuous f → 0 ≤ D → (∀ z ∈ support f, |f z| ≤ D / (r : ℝ)) →
      (∀ x ∈ support f, let z := (x.val : F.regularPart).val
        z ∈ P.originalOpenSmoothLocus full hH ∧ past z ∈ closedPastPoleCoverWindow Q full p s A ∧
        ∃ y : ∀ o, (P.poleRows o).flow.SpaceTime, y none = P.originalOpenPoint none z ∧
          P.comparison.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
          limsup (fun i => P.rowCurvatureRadius i (y (some i))) atTop < (c * r : ℝ≥0)) →
      let g := (SliceManifold.metric F t 4).restrictOpen V
      let μ := riemannianVolumeMeasure (𝓡 4) V g
      Integrable f μ ∧ |∫ z, f z ∂μ| ≤ (D * B) * Real.sqrt r := by
  intro F past
  let hS := P.original_strict_past_setting full hH
  obtain ⟨B,hB,c,hc,packing⟩ := P.original_ancient_low_radius_slice_packing full hH hdim
    hpole h17 hthree p s A
  refine ⟨B,hB,c,hc,?_⟩
  intro r hr small t V _ f D cont hD bound active g μ
  let : SigmaCompactSpace (SliceManifold F t 4) := SliceManifold.sigmaCompactSpace
    (hS.ordConnected_times none) (P.originalOpenPairs_nontrivial full none)
  let : BorelSpace (SliceManifold F t 4) := borelSpace_borelOf _
  let U := (Subtype.val : V → SliceManifold F t 4) '' support f
  have op : IsOpen U := V.isOpen.isOpenMap_subtype_val _ cont.isOpen_support
  have cost := packing r hr small t (SliceManifold.val '' U) (by
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact active y hy)
  have vol : μ (support f) ≤ ENNReal.ofReal (B * r * Real.sqrt r) := by
    change riemannianVolumeMeasure (𝓡 4) V ((SliceManifold.metric F t 4).restrictOpen V) _ ≤ _
    rw [riemannianVolumeMeasure_restrictOpen_apply]
    exact (closedRegularSlice_metricVolume_le_packing (hS.ordConnected_times none)
      (P.originalOpenPairs_nontrivial full none) (hS.regularPartsCompatible' none) op).trans cost
  have fin := vol.trans_lt ENNReal.ofReal_lt_top
  have norm (z) (hz : z ∈ support f) : ‖f z‖ ≤ D / (r : ℝ) := bound z hz
  have aeBound : ∀ᵐ z ∂μ.restrict (support f), ‖f z‖ ≤ D / (r : ℝ) := by
    filter_upwards [ae_restrict_mem (μ := μ) cont.isOpen_support.measurableSet] with z hz
    exact norm z hz
  refine ⟨(integrableOn_iff_integrable_of_support_subset (Subset.rfl : support f ⊆ support f)).mp
    (Measure.integrableOn_of_bounded fin.ne cont.aestronglyMeasurable aeBound), ?_⟩
  rw [← MeasureTheory.setIntegral_support (F := f), ← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const fin norm).trans
  have pos : 0 < (r : ℝ) := hr
  have realVol := (ENNReal.toReal_mono ENNReal.ofReal_ne_top vol).trans_eq (ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg hB.le pos.le) (Real.sqrt_nonneg _)))
  apply (mul_le_mul_of_nonneg_left realVol (div_nonneg hD pos.le)).trans_eq
  field_simp [pos.ne']

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
