/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicStageVolumeFloor
import RicciFlow.VolumeDichotomy.ClosedParabolicStageAtSelectedSourceScale
import RicciFlow.VolumeDichotomy.ClosedLocalizedUniformVolumeChartOnSelectedRows
import RicciFlow.VolumeDichotomy.ClosedOriginalHighRadiusSliceClosure

/-! # Fixed-slice volume from positive, possibly nonuniform future lifetimes

Only the native positive-time B6 neighborhood is needed here. Its lifetime
may depend on the center. The spatial radius and the final numerical volume
floor are fixed before all centers and radius-realizing selections. No
shrinker identity, almost-selfsimilarity or closed splitting theorem is used.
-/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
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

/-- The prescribed spatial radius is retained, with only a positive
point-dependent forward time. All neighborhoods and selected smooth-set
witnesses refer to the given original rows and comparison representatives. -/
theorem selected_partial_tube_at_prescribed_original_scale
    (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {b l R : ℝ} (positiveFloor : 0 < l) (positiveOuter : 0 < R)
    (small : (Module.finrank ℝ E : ℝ) * R < l)
    (testAge : (R / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2) (cap : b + R ^ 2 < 0)
    (σ : ℕ → ℕ) (strict : StrictMono σ)
    (X : ∀ o : Option ℕ, (P.originalOpenPairs (o.map σ)).flow.SpaceTime)
    (converges : (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅)
    (below : ((X none).time : ℝ) ≤ b)
    (radius : ∀ᶠ i in atTop, ENNReal.ofReal l ≤ P.rowCurvatureRadius (σ i)
      (P.originalOpenPoint (some (σ i)) (X (some i)))) :
    let setting := P.original_strict_past_setting full conc
    let S := regularSpacetime setting.ordConnected_times (P.originalOpenPairs_nontrivial full)
      setting.regularPartsCompatible' none
    let D := R / 2
    ∃ regular : X none ∈ (P.originalOpenPairs none).flow.regularPart,
      ∃ T ∈ Ioc (0 : ℝ) (D ^ 2),
      let q := (⟨X none, regular⟩ : (P.originalOpenPairs none).flow.regularPart)
      Subtype.val '' S.openParabolicNbhd q D (D ^ 2) T ⊆
        P.originalSelectedSmoothLocus full conc σ ∧
      S.IsOpenUnscathed q D (D ^ 2) T ∧
      S.RmBoundedOn (S.openParabolicNbhd q D (D ^ 2) T) (D ^ 2)⁻¹ ∧
      (T < D ^ 2 → ∀ d < D, S.SupTendstoZero (S.sliceBall q d) ((X none).time + T)
        (fun w => nonterminalDensity (setting.ordConnected_times none)
          (P.originalOpenPairs none).conjugate w.val)) := by
  intro setting S D
  let Iσ (o : Option ℕ) := setting.ordConnected_times (o.map σ)
  let Nσ (o : Option ℕ) := P.originalOpenPairs_nontrivial full (o.map σ)
  let Cσ (o : Option ℕ) := setting.regularPartsCompatible' (o.map σ)
  let z := X none
  let xs i := X (some i)
  have convergence := converges.congr_eventually (x := X)
    (y := extend (P := fun o => P.originalOpenPairs (o.map σ)) z xs) rfl
    (.of_forall fun _ => rfl)
  obtain ⟨α, positiveα, charts⟩ := P.selected_positive_radius_chart_bounds_at_prescribed_scale
    full conc pole positiveFloor positiveOuter small testAge cap σ strict X converges below
  have positiveD : 0 < D := half_pos positiveOuter
  have squareD : 0 < D ^ 2 := sq_pos_of_pos positiveD
  obtain ⟨u, left, right⟩ := exists_between (show (z.time : ℝ) < 0 from z.time.2.1)
  have top : ∃ v ∈ P.originalOpenTimes none, (z.time : ℝ) < v := ⟨u, right, left⟩
  obtain ⟨regular, _, positiveT, upper, bound, safe, curvature, witness, disappears⟩ :=
    exists_unscathedTime (setting.comp_strictMono strict) Iσ Nσ Cσ z xs convergence top
      D (D ^ 2) (D ^ 2) (D ^ 2)⁻¹ α positiveD squareD squareD positiveα (by
        filter_upwards [charts, radius] with i chart high
        obtain ⟨φ, y, ht, point, bounds, band⟩ := chart high
        obtain ⟨reg, ⟨_, safe⟩, ⟨_, curvature⟩, volume⟩ :=
          regularClauses_of_bounds Iσ Nσ Cσ (o := some i) φ y ht positiveOuter bounds band
        dsimp only [xs]
        rw [← point]
        exact ⟨reg, safe.isOpenUnscathed, curvature.mono (fun _ hz => hz.1), volume⟩)
  let q := (⟨z, regular⟩ : (P.originalOpenPairs none).flow.regularPart)
  let T := S.unscathedTime q D (D ^ 2) (D ^ 2)
  refine ⟨regular, T, ⟨positiveT, upper⟩,
    openParabolicNbhd_subset_smoothSet (setting.comp_strictMono strict) Iσ Nσ Cσ xs q
      bound witness, safe, curvature, ?_⟩
  intro short
  have last : (z.time : ℝ) + T < 0 := by
    have room : (z.time : ℝ) + D ^ 2 < 0 :=
      (add_le_add below (by dsimp only [D]; nlinarith [sq_nonneg R])).trans_lt cap
    exact (add_lt_add_right short _).trans room
  obtain ⟨v, left, right⟩ := exists_between last
  exact (disappears short ⟨v, right, left⟩).2

/-- A common actual limit-ball volume floor from the closed presentation and
localized positive-radius rows. The native forward lifetime may vary with X;
no ordered positive lower bound for it is assumed or used. -/
theorem uniform_localized_limit_ball_volume_of_partial_selected_tubes
    (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (p : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio (0 : ℝ)) (A : ℝ≥0)
    {b l R ρ : ℝ} (positiveFloor : 0 < l) (positiveOuter : 0 < R)
    (small : (Module.finrank ℝ E : ℝ) * R < l)
    (testAge : (R / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2) (cap : b + R ^ 2 < 0)
    (positiveRadius : 0 < ρ) (stageRadius : ρ < 3 * R / 8) :
    let setting := P.original_strict_past_setting full conc
    let S := regularSpacetime setting.ordConnected_times (P.originalOpenPairs_nontrivial full)
      setting.regularPartsCompatible' none
    ∃ β > 0, ∀ (σ : ℕ → ℕ) (_strict : StrictMono σ)
      (X : ∀ o : Option ℕ, (P.originalOpenPairs (o.map σ)).flow.SpaceTime),
      (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) ∅ →
      (⟨⟨(X none).time, (X none).time.2.1⟩, (X none).point⟩ :
        (closedLimitStrictPast Q full).SpaceTime) ∈ closedPastPoleCoverWindow Q full p s A →
      ((X none).time : ℝ) ≤ b →
      (∀ᶠ i in atTop, ENNReal.ofReal l ≤ P.rowCurvatureRadius (σ i)
        (P.originalOpenPoint (some (σ i)) (X (some i)))) →
      ∃ regular : X none ∈ (P.originalOpenPairs none).flow.regularPart,
        ENNReal.ofReal β ≤ S.sliceVolume (X none).time (S.sliceBall ⟨X none, regular⟩ ρ) := by
  intro setting S
  have smaller : ρ / 4 ≤ R := by linarith
  have positiveSmall : 0 < ρ / 4 := div_pos positiveRadius (by norm_num)
  have smallRadius : (Module.finrank ℝ E : ℝ) * (ρ / 4) < l :=
    (mul_le_mul_of_nonneg_left smaller (Nat.cast_nonneg _)).trans_lt small
  have squares := (sq_le_sq₀ positiveSmall.le positiveOuter.le).mpr smaller
  have smallAge : ((ρ / 4) / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
  have smallCap : b + (ρ / 4) ^ 2 < 0 := by linarith
  obtain ⟨α, positiveα, charts⟩ := P.uniform_localized_source_chart_volume_at_prescribed_scale
    full conc pole p s A positiveFloor positiveSmall smallRadius smallAge smallCap
  refine ⟨α / (2 : ℝ) ^ ⌊(bamlerHn (Module.finrank ℝ E) : ℝ) / 4⌋₊,
    div_pos positiveα (by positivity), ?_⟩
  intro σ strict X converges localized below radius
  let Iσ (o : Option ℕ) := setting.ordConnected_times (o.map σ)
  let Nσ (o : Option ℕ) := P.originalOpenPairs_nontrivial full (o.map σ)
  let Cσ (o : Option ℕ) := setting.regularPartsCompatible' (o.map σ)
  let z := X none
  let xs i := X (some i)
  have convergence := converges.congr_eventually (x := X)
    (y := extend (P := fun o => P.originalOpenPairs (o.map σ)) z xs) rfl
    (.of_forall fun _ => rfl)
  obtain ⟨St⟩ := P.parabolic_stage_at_prescribed_scale_on_selected_original_rows
    full pole conc positiveFloor positiveOuter small testAge cap σ strict X converges below radius
  obtain ⟨regular, T, positiveT, covered, safe, _, _⟩ :=
    P.selected_partial_tube_at_prescribed_original_scale full pole conc positiveFloor
      positiveOuter small testAge cap σ strict X converges below radius
  let pastMargin := (R / 2) ^ 2 / 4
  let futureMargin := min (T / 2) pastMargin
  have positivePast : 0 < pastMargin :=
    div_pos (sq_pos_of_pos (half_pos positiveOuter)) (by norm_num)
  have positiveFuture : 0 < futureMargin := lt_min (half_pos positiveT.1) positivePast
  have shortPast : pastMargin ≤ (R / 2) ^ 2 := by
    dsimp only [pastMargin]; nlinarith [sq_nonneg (R / 2)]
  have narrowPast : pastMargin ≤ (R / 2) ^ 2 / 2 := by
    dsimp only [pastMargin]; nlinarith [sq_nonneg (R / 2)]
  have shortFuture : futureMargin ≤ T :=
    (min_le_left _ _).trans (half_le_self positiveT.1.le)
  have narrowFuture : futureMargin ≤ (R / 2) ^ 2 / 2 :=
    (min_le_right _ _).trans narrowPast
  have spatial : ρ ≤ R / 2 := by linarith
  have targetSafe := (safe.mono spatial shortPast).mono_right shortFuture
  have targetSmooth : Subtype.val '' S.openParabolicNbhd ⟨z, regular⟩
      ρ pastMargin futureMargin ⊆ P.originalSelectedSmoothLocus full conc σ := by
    have contained : S.openParabolicNbhd ⟨z, regular⟩ ρ pastMargin futureMargin ⊆
        S.openParabolicNbhd ⟨z, regular⟩ (R / 2) ((R / 2) ^ 2) T :=
      (RicciFlowSpacetime.openParabolicNbhd_mono spatial shortPast).trans
        (S.openParabolicNbhd_mono_right _ shortFuture)
    exact (image_mono contained).trans covered
  have past : ∃ u ∈ P.originalOpenTimes none, u ≤ (z.time : ℝ) - pastMargin := by
    refine ⟨(z.time : ℝ) - pastMargin - 1, ?_, by linarith⟩
    change _ < (0 : ℝ)
    linarith [z.time.2.1]
  have future : ∃ u ∈ P.originalOpenTimes none, (z.time : ℝ) + futureMargin ≤ u := by
    have bound : futureMargin ≤ R ^ 2 := by
      calc
        futureMargin ≤ pastMargin := min_le_right _ _
        _ ≤ R ^ 2 := by dsimp only [pastMargin]; nlinarith [sq_nonneg R]
    have last := (add_le_add below bound).trans_lt cap
    obtain ⟨u, left, right⟩ := exists_between last
    exact ⟨u, right, left.le⟩
  have floor := stage_regularBallVolume_ge_of_source_chart_bounds Iσ Nσ Cσ
    (setting.comp_strictMono strict) α positiveα St convergence regular positiveRadius
    stageRadius positivePast positiveFuture (by linarith) narrowFuture past future
    targetSafe targetSmooth (by
      have common := charts σ strict X converges localized below
      filter_upwards [St.strictMono_sub.tendsto_atTop.eventually common,
        St.strictMono_sub.tendsto_atTop.eventually radius] with k chart high
      change ENNReal.ofReal l ≤ curvatureRadius
        (toSolutionOn (P.metric (σ (St.sub k)))
          (closedPoleSlab (P.depth (σ (St.sub k))) 0 (le_refl 0)))
        (X (some (St.sub k))).point.val (X (some (St.sub k))).time at high
      obtain ⟨ψ, y, ht, point, bounds, band⟩ := chart high
      have openTime := band ⟨sub_le_self _ (sq_nonneg (ρ / 4)),
        le_add_of_nonneg_right (sq_nonneg (ρ / 4))⟩
      exact ⟨ψ, y, openTime, point, bounds⟩)
  refine ⟨regular, ?_⟩
  have estimate := floor.2
  dsimp only [regularBallVolume] at estimate
  simp only [Option.map_none, z, regularSpacetime, dite_eq_left regular] at estimate
  simpa only [S, regularSpacetime] using estimate

/-- The same β is valid at every localized chart point above the original
radius floor, even when each point requires its own extraction κ. -/
theorem uniform_localized_limit_ball_volume_of_original_radius
    (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (p : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio (0 : ℝ)) (A : ℝ≥0)
    {b l R ρ : ℝ} (positiveFloor : 0 < l) (positiveOuter : 0 < R)
    (small : (Module.finrank ℝ E : ℝ) * R < l)
    (testAge : (R / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2) (cap : b + R ^ 2 < 0)
    (positiveRadius : 0 < ρ) (stageRadius : ρ < 3 * R / 8) :
    let setting := P.original_strict_past_setting full conc
    let S := regularSpacetime setting.ordConnected_times (P.originalOpenPairs_nontrivial full)
      setting.regularPartsCompatible' none
    ∃ β > 0, ∀ (σ : ℕ → ℕ) (_strict : StrictMono σ)
      (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (x : K.lim.Carrier) (t : K.lim.times),
      (t : ℝ) ≤ b → ENNReal.ofReal l < P.originalAncientChartRadius σ K t x →
      (⟨⟨(K.lim.toSpaceTime (x, t)).time, (K.lim.toSpaceTime (x, t)).time.2.1⟩,
        (K.lim.toSpaceTime (x, t)).point⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
        closedPastPoleCoverWindow Q full p s A →
      ∃ regular : K.lim.toSpaceTime (x, t) ∈ (P.originalOpenPairs none).flow.regularPart,
        ENNReal.ofReal β ≤ S.sliceVolume t
          (S.sliceBall ⟨K.lim.toSpaceTime (x, t), regular⟩ ρ) := by
  intro setting S
  obtain ⟨β, positiveβ, floor⟩ := P.uniform_localized_limit_ball_volume_of_partial_selected_tubes
    full pole conc p s A positiveFloor positiveOuter small testAge cap positiveRadius stageRadius
  refine ⟨β, positiveβ, ?_⟩
  intro σ strict K x t below large localized
  obtain ⟨xs, converges, _, identify⟩ := P.original_chart_radius_open_representatives
    full σ strict K x t
  let rad i := P.rowCurvatureRadius (σ i) (P.originalOpenPoint (some (σ i)) (xs i))
  have above : ENNReal.ofReal l < limsup rad atTop := large.trans_eq identify.symm
  obtain ⟨κ, increasing, limit⟩ := (MapClusterPt.limsup (u := rad) (f := atTop)).tendsto_subseq
  have high := (limit.eventually (Ioi_mem_nhds above)).mono fun i hi => le_of_lt hi
  let z := K.lim.toSpaceTime (x, t)
  let X := extend (P := fun o => P.originalOpenPairs (o.map (σ ∘ κ))) z
    (fun i => xs (κ i))
  have points := pointConvergesWithin_reindex_comp (C := P.originalOpenComparison)
    increasing converges
  exact floor (σ ∘ κ) (strict.comp increasing) X points localized below high

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
