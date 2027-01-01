/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicPartialStageVolume
import RicciFlow.VolumeDichotomy.ClosedCharacteristicSelectedSlicePacking

/-! # Actual selected-slice packing without a uniform forward lifetime

Each center may realize its original radius on a different extraction and
have a different positive forward lifetime. The prescribed spatial scale
and the numerical lower volume bound precede every such choice. The
remaining localization input concerns the whole intrinsic half balls.
-/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- A point-dependent radius-realizing extraction gives a partial tube in
one fixed stable smooth locus. Its spatial radius is prescribed beforehand. -/
theorem selected_partial_tube_of_original_chart_radius
    (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {b l R : ℝ} (positiveFloor : 0 < l) (positiveOuter : 0 < R)
    (small : (Module.finrank ℝ E : ℝ) * R < l)
    (testAge : (R / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2) (cap : b + R ^ 2 < 0)
    (σ : ℕ → ℕ) (strict : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full conc (σ ∘ κ) =
        P.originalSelectedSmoothLocus full conc σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (x : K.lim.Carrier) (t : K.lim.times) (below : (t : ℝ) ≤ b)
    (large : ENNReal.ofReal l < P.originalAncientChartRadius σ K t x) :
    let setting := P.original_strict_past_setting full conc
    let S := regularSpacetime setting.ordConnected_times (P.originalOpenPairs_nontrivial full)
      setting.regularPartsCompatible' none
    let z := K.lim.toSpaceTime (x, t)
    ∃ regular : z ∈ (P.originalOpenPairs none).flow.regularPart,
      ∃ T ∈ Ioc (0 : ℝ) ((R / 2) ^ 2),
      let q := (⟨z, regular⟩ : (P.originalOpenPairs none).flow.regularPart)
      Subtype.val '' S.openParabolicNbhd q (R / 2) ((R / 2) ^ 2) T ⊆
        P.originalSelectedSmoothLocus full conc σ ∧
      S.IsOpenUnscathed q (R / 2) ((R / 2) ^ 2) T := by
  intro setting S z
  obtain ⟨xs, converges, _, identify⟩ := P.original_chart_radius_open_representatives
    full σ strict K x t
  let rad i := P.rowCurvatureRadius (σ i) (P.originalOpenPoint (some (σ i)) (xs i))
  have above : ENNReal.ofReal l < limsup rad atTop := large.trans_eq identify.symm
  obtain ⟨κ, increasing, limit⟩ := (MapClusterPt.limsup (u := rad) (f := atTop)).tendsto_subseq
  have high := (limit.eventually (Ioi_mem_nhds above)).mono fun i hi => le_of_lt hi
  let X := extend (P := fun o => P.originalOpenPairs (o.map (σ ∘ κ))) z
    (fun i => xs (κ i))
  have points := pointConvergesWithin_reindex_comp (C := P.originalOpenComparison)
    increasing converges
  obtain ⟨regular, T, positive, covered, safe, _, _⟩ :=
    P.selected_partial_tube_at_prescribed_original_scale full pole conc positiveFloor
      positiveOuter small testAge cap (σ ∘ κ) (strict.comp increasing) X points below high
  exact ⟨regular, T, positive, (stable κ increasing) ▸ covered, safe⟩

/-- Actual positive original chart radii and one localized terminal window
produce finite covers and compact closure in the original native slice.
Only whole-ball localization remains external; there is no lower-volume,
source-selection, or uniform forward-lifetime premise. -/
theorem original_selected_compact_slice_of_partial_tubes
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (p : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio (0 : ℝ)) (A : ℝ≥0)
    {b l R : ℝ} (positiveFloor : 0 < l) (positiveOuter : 0 < R)
    (small : (Module.finrank ℝ E : ℝ) * R < l)
    (testAge : (R / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2) (cap : b + R ^ 2 < 0) :
    let F := (P.originalOpenPairs none).flow
    let setting := P.original_strict_past_setting full conc
    let S := regularSpacetime setting.ordConnected_times (P.originalOpenPairs_nontrivial full)
      setting.regularPartsCompatible' none
    ∃ β > 0, ∀ (σ : ℕ → ℕ) (_strict : StrictMono σ)
      (_ : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full conc (σ ∘ κ) =
          P.originalSelectedSmoothLocus full conc σ)
      (center : Q.flow.SpaceTime) (B : ℝ≥0), 0 < B →
      ∀ (t : Iio (0 : ℝ)), (t : ℝ) ≤ b → ∀ Z : Set F.regularPart,
      Z ⊆ S.slice t →
      (∀ q ∈ Z, ∃ (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
          (P.originalOpenComparison.reindex (Option.map σ)) ∅)
        (x : K.lim.Carrier) (τ : K.lim.times), K.lim.toSpaceTime (x, τ) = q.val ∧
          ENNReal.ofReal l < P.originalAncientChartRadius σ K τ x) →
      (∀ q ∈ Z, (⟨⟨q.val.time, q.val.time.2.1⟩, q.val.point⟩ :
          (closedLimitStrictPast Q full).SpaceTime) ∈ closedPastPoleCoverWindow Q full p s A) →
      (∀ q ∈ Z, ∀ z ∈ S.sliceBall q (R / 8),
        (Q.flow.restrictSpaceTimeEquiv inter_subset_right z.val).val ∈
          Q.flow.starBall center B) →
      (∀ q ∈ Z, ENNReal.ofReal β ≤ S.sliceVolume t (S.sliceBall q (R / 8))) ∧
      (∃ C : Set F.regularPart, C ⊆ Z ∧ C.Finite ∧ Z ⊆ ⋃ q ∈ C, S.sliceBall q (R / 4)) ∧
      IsCompact (closure (((↑) : S.slice t → F.regularPart) ⁻¹' Z)) := by
  intro F setting S
  have positiveRadius : 0 < R / 8 := div_pos positiveOuter (by norm_num)
  obtain ⟨β, positiveβ, floor⟩ := P.uniform_localized_limit_ball_volume_of_original_radius
    full pole conc p s A positiveFloor positiveOuter small testAge cap positiveRadius (by linarith)
  refine ⟨β, positiveβ, ?_⟩
  intro σ strict stable center B positiveB t below Z sameTime charts localized inside
  have lower (q : F.regularPart) (hq : q ∈ Z) :
      ENNReal.ofReal β ≤ S.sliceVolume t (S.sliceBall q (R / 8)) := by
    obtain ⟨K, x, τ, point, large⟩ := charts q hq
    have atTime : (τ : ℝ) = (t : ℝ) := by
      have eq := congrArg (fun w : F.SpaceTime => (w.time : ℝ)) point
      exact eq.trans (sameTime hq)
    have insidePoint : (⟨⟨(K.lim.toSpaceTime (x, τ)).time,
        (K.lim.toSpaceTime (x, τ)).time.2.1⟩, (K.lim.toSpaceTime (x, τ)).point⟩ :
        (closedLimitStrictPast Q full).SpaceTime) ∈ closedPastPoleCoverWindow Q full p s A := by
      exact (congrArg (fun w : F.SpaceTime =>
        (⟨⟨w.time, w.time.2.1⟩, w.point⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
          closedPastPoleCoverWindow Q full p s A) point).mpr (localized q hq)
    obtain ⟨regular, bound⟩ := floor σ strict K x τ
      (by simpa only [atTime] using below) large insidePoint
    have equal : (⟨K.lim.toSpaceTime (x, τ), regular⟩ : F.regularPart) = q :=
      Subtype.ext point
    simpa only [equal, atTime] using bound
  have geometry (q : F.regularPart) (hq : q ∈ Z) :
      ∃ T > 0, Subtype.val '' S.openParabolicNbhd q (R / 2) ((R / 2) ^ 2) T ⊆
          P.originalSelectedSmoothLocus full conc σ ∧
        S.IsOpenUnscathed q (R / 2) ((R / 2) ^ 2) T := by
    obtain ⟨K, x, τ, point, large⟩ := charts q hq
    have atTime : (τ : ℝ) = (t : ℝ) := by
      have eq := congrArg (fun w : F.SpaceTime => (w.time : ℝ)) point
      exact eq.trans (sameTime hq)
    obtain ⟨regular, T, positive, covered, safe⟩ :=
      P.selected_partial_tube_of_original_chart_radius full pole conc positiveFloor
        positiveOuter small testAge cap σ strict stable K x τ
        (by simpa only [atTime] using below) large
    have equal : (⟨K.lim.toSpaceTime (x, τ), regular⟩ : F.regularPart) = q :=
      Subtype.ext point
    exact ⟨T, positive.1, equal ▸ covered, equal ▸ safe⟩
  have unscathed (q : F.regularPart) (hq : q ∈ Z) :
      ∃ Tm Tp : ℝ, S.IsOpenUnscathed q (2 * (R / 4)) Tm Tp := by
    obtain ⟨T, _, _, safe⟩ := geometry q hq
    refine ⟨(R / 2) ^ 2, T, ?_⟩
    simpa only [show 2 * (R / 4) = R / 2 by ring] using safe
  have contained (q : F.regularPart) (hq : q ∈ Z) (z : F.regularPart)
      (hz : z ∈ S.sliceBall q ((R / 4) / 2)) :
      z.val ∈ P.originalSelectedSmoothLocus full conc σ ∧
        (Q.flow.restrictSpaceTimeEquiv inter_subset_right z.val).val ∈
          Q.flow.starBall center B := by
    obtain ⟨T, positiveT, covered, _⟩ := geometry q hq
    have hzBig : z ∈ S.sliceBall q (R / 2) := S.sliceBall_mono q (by linarith) hz
    have hzTime : S.time z = S.time q := hz.1
    have positivePast : 0 < (R / 2) ^ 2 := sq_pos_of_pos (half_pos positiveOuter)
    have inTube : z ∈ S.openParabolicNbhd q (R / 2) ((R / 2) ^ 2) T := by
      refine ⟨S.mem_parabolicNbhd.mpr ⟨z, hzBig, S.time z, ?_, S.survivesTo_self z⟩, ?_⟩
      · rw [hzTime]
        exact ⟨sub_le_self _ positivePast.le, le_add_of_nonneg_right positiveT.le⟩
      · change S.time z ∈ Ioo (S.time q - (R / 2) ^ 2) (S.time q + T)
        rw [hzTime]
        exact ⟨sub_lt_self _ positivePast, lt_add_of_pos_right _ positiveT⟩
    exact ⟨covered (mem_image_of_mem Subtype.val inTube),
      inside q hq z (by simpa only [div_div, show (4 : ℝ) * 2 = 8 by norm_num] using hz)⟩
  refine ⟨lower, ?_⟩
  apply P.original_selected_finite_cover_and_compact_slice_of_pointwise_volume_floor
    full conc hdim σ strict center t B positiveB (div_pos positiveOuter (by norm_num))
    positiveβ Z sameTime ?_ unscathed contained
  intro q hq
  simpa only [div_div, show (4 : ℝ) * 2 = 8 by norm_num] using lower q hq

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
