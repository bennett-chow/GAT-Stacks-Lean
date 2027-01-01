/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAffineDriftViaTheOriginalSmoothLocus
import RicciFlow.VolumeDichotomy.ClosedCharacteristicExactAtlasSmoothCoverage
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMaximalNativeGerm

/-! # Affine first moments for the actual completed regular characteristic action -/
noncomputable section
open Set Filter Metric MeasureTheory TopologicalSpace DifferentialGeometry
open Function RicciFlow.Geometry DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

private def SmoothModelOrbitsOnAffineBand
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (full : Q.times = Iic 0)
    {I : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel I (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (U : Set X) (n : ℕ) (W : ℝ)
    (locus : Set (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.SpaceTime) : Prop :=
  let O := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
  let T := Q.times ∩ Iio (0 : ℝ)
  let J := Ioo (-4 : ℝ) (-(1 / 4))
  let ord : O.times.OrdConnected := (show O.times = Iio (0 : ℝ) from
    inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
  (∀ x ∈ U, ∃ z : ℝ → O.flow.SpaceTime,
    (∀ (t : T), (t : ℝ) ∈ J → z t = ⟨⟨t,t.2.2,t.2.1⟩,A.phiInv t x⟩) ∧
    (∀ q ∈ J, z q ∈ locus) ∧
    ∀ q ∈ J, HasOriginalNativeCharacteristicAt O ord n W z q)

private def ModelAffineKernelMoment
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    {I : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel I (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (o : X) : Prop :=
  let T := Q.times ∩ Iio (0 : ℝ)
  ∃ a : ℝ, 0 ≤ a ∧ ∀ (s t : T) (st : s ≤ t),
    (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X,
      (∫⁻ z, edist (A.phiInv s x) z ∂Q.flow.kernel ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ st (A.phiInv t x)) ≤
        ENNReal.ofReal ((a + 16 * dist o x) * Real.sqrt ((t : ℝ) - s))

set_option maxHeartbeats 1200000 in
-- Identify the closed presentation with its canonical negative spacetime once.
set_option backward.isDefEq.respectTransparency false in
private theorem affine_drift_with_prescribed_band_orbits
    (dim : Module.finrank ℝ E = 4) (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (pole : Q.HasSingletonSlice 0) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (complete : ∀ t, CompleteSpace (P.comparison.Space t))
    (sep : ∀ t, SeparableSpace (P.comparison.Space t)) (full : Q.times = Iic 0)
    {I : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel I (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (o : X) (U : Set X) (dense : Dense U) :
    SmoothModelOrbitsOnAffineBand Q full A U (Module.finrank ℝ E) W
        (P.originalOpenSmoothLocus full (dim.symm ▸ conc)) → ModelAffineKernelMoment Q A o := by
  exact P.original_affine_drift_of_smooth_native_orbits dim conc pole future h17 hthree
    hε good W anchor complete sep full A o U dense

private theorem selected_affine_row_tests (σ : ℕ → ℕ) (mono : StrictMono σ)
    {ε : ℕ → ℝ} (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    let D := P.subsequence σ mono.tendsto_atTop
    ∀ᶠ i in atTop, D.rowAlmostSelfsimilar i 0 (D.pole i) (ε (σ i)) 1 := by
  intro D
  exact mono.tendsto_atTop.eventually good

private theorem selected_affine_entropy (σ : ℕ → ℕ) (mono : StrictMono σ)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) :
    Tendsto (P.subsequence σ mono.tendsto_atTop).unitNashAnchor atTop (𝓝 W) :=
  anchor.comp mono.tendsto_atTop

private theorem selected_affine_complete (σ : ℕ → ℕ) (mono : StrictMono σ)
    (complete : ∀ t, CompleteSpace (P.comparison.Space t)) (t : Iic (0 : ℝ)) :
    CompleteSpace ((P.subsequence σ mono.tendsto_atTop).comparison.Space t) :=
  complete t

private theorem selected_affine_separable (σ : ℕ → ℕ) (mono : StrictMono σ)
    (sep : ∀ t, SeparableSpace (P.comparison.Space t)) (t : Iic (0 : ℝ)) :
    SeparableSpace ((P.subsequence σ mono.tendsto_atTop).comparison.Space t) :=
  sep t

set_option maxHeartbeats 1500000 in
-- Keep both the orbit predicate and the output moment on the fixed target pair.
private theorem affine_drift_on_selected_closed_rows
    (σ : ℕ → ℕ) (mono : StrictMono σ)
    (dim : Module.finrank ℝ E = 4) (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (pole : Q.HasSingletonSlice 0) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (complete : ∀ t, CompleteSpace (P.comparison.Space t))
    (sep : ∀ t, SeparableSpace (P.comparison.Space t)) (full : Q.times = Iic 0)
    {I : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel I (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (o : X) (U : Set X) (dense : Dense U) :
    SmoothModelOrbitsOnAffineBand Q full A U (Module.finrank ℝ E) W
      ((P.subsequence σ mono.tendsto_atTop).originalOpenSmoothLocus full (dim.symm ▸ conc)) →
        ModelAffineKernelMoment Q A o :=
  (P.subsequence σ mono.tendsto_atTop).affine_drift_with_prescribed_band_orbits
    dim conc pole future h17 hthree (hε.comp mono.tendsto_atTop)
    (P.selected_affine_row_tests σ mono good) W (P.selected_affine_entropy σ mono W anchor)
    (P.selected_affine_complete σ mono complete) (P.selected_affine_separable σ mono sep)
    full A o U dense

set_option maxHeartbeats 1600000 in
-- The selected presentation and its physical clock are definitionally the original ones.
set_option backward.isDefEq.respectTransparency false in
/-- The same coherent regular-fiber maps that construct the soliton action give
its global affine drift estimate. Starting on the dense unit fiber fixes the
entire path. The physical clock and the endpoint law imply survival, and the
original atlas and velocity equation supply all finite-window comparisons. -/
theorem original_affine_drift_from_coherent_covered_fibers
    (dim : Module.finrank ℝ E = 4) (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (pole : Q.HasSingletonSlice 0) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (complete : ∀ t, CompleteSpace (P.comparison.Space t))
    (sep : ∀ t, SeparableSpace (P.comparison.Space t)) (full : Q.times = Iic 0)
    {I : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel I (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (o : X) (σ κ : ℕ → ℕ) (mono : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun m => P.originalOpenPairs (m.map (σ ∘ κ)))
      (P.originalOpenComparison.reindex (Option.map (σ ∘ κ))) ∅)
    (image : (⋃ i, range (K i).lim.toSpaceTime) = P.originalSelectedSmoothLocus full
      (dim.symm ▸ conc) σ) :
    let T := Q.times ∩ Iio (0 : ℝ)
    let O := P.originalOpenPairs none
    let n := Module.finrank ℝ E
    let charts := range fun i => (K i).lim
    let Y := CoveredRegularSpacetime O.flow charts n
    let J := coveredSpacetimeModel n
    let cc := (P.original_strict_past_setting full (dim.symm ▸ conc)).hConcentrated none
    letI : IsManifold J ∞ Y := CoveredRegularSpacetime.isManifold_of_isHConcentrated cc
    let ord := (P.original_strict_past_setting full (dim.symm ▸ conc)).ordConnected_times none
    let pot := coveredDistinguishedPotential O ord charts n W
    let V (t : T) := P.originalAtlasSliceDomain (σ ∘ κ) K t n
    let b : T := ⟨-1,full.ge (by norm_num),by norm_num⟩
    let i (t : T) (y : V t) := SliceManifold.toSlice (F := O.flow)
      (show (t : ℝ) ∈ O.times from ⟨t.2.2,t.2.1⟩) y.val
    ∀ (e : (t : T) → V t → Y)
      (_ : ∀ t y, CoveredRegularSpacetime.nativePoint (e t y) = (y.val : O.flow.regularPart))
      (Z : (y : Y) → TangentSpace J y)
      (_ : ContMDiff J J.tangent ∞ (fun y => (⟨y,Z y⟩ : TangentBundle J Y)))
      (_ : ∀ y, mvfderiv J CoveredSpacetime.clock y (Z y) = 1)
      (_ : ∀ (φ : O.flow.RegularChart) (hφ : φ ∈ charts) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let m := φ.toCoveredRegularSpacetime hφ hn
        Z (m p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J m p
          (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => pot (m (p.1,y))) p.2))
      (D : (t : T) → V b → V t)
      (_ : ∀ t y, e t (D t y) = maximalIntegralCurve Z (e b y) ((t : ℝ)-b))
      (_ : ∀ t y, A.phiInv t (A.phi b (i b y)) = i t (D t y))
      (_ : DenseRange (A.phi b ∘ i b)),
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (s t : T) (st : s ≤ t),
      (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X,
        (∫⁻ z, edist (A.phiInv s x) z ∂Q.flow.kernel ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ st (A.phiInv t x)) ≤
          ENNReal.ofReal ((a + 16 * dist o x) * Real.sqrt ((t : ℝ) - s)) := by
  intro T O n charts Y J cc ord pot V b i e native Z smooth unit field D endpoint orbit dense
  let : IsManifold J ∞ Y := CoveredRegularSpacetime.isManifold_of_isHConcentrated cc
  let clock := CoveredSpacetime.clock (A := RegularChart.toRegularPartChart '' charts) (n := n)
  have time (t : T) (y : V t) : clock (e t y) = t :=
    (congrArg (fun z : O.flow.regularPart => (z.val.time : ℝ)) (native t y)).trans y.val.time_val
  have survives (t : T) (y : V b) : (t : ℝ)-b ∈ maximalIntegralCurveInterval Z (e b y) := by
    by_contra missing
    have same := (endpoint t y).trans (maximalIntegralCurve_eq_of_not_mem missing)
    have eq := (time t (D t y)).symm.trans ((congrArg clock same).trans (time b y))
    exact missing ((sub_eq_zero.mpr eq).symm ▸
      zero_mem_maximalIntegralCurveInterval ((smooth.of_le (by simp)) (e b y)))
  apply P.affine_drift_on_selected_closed_rows σ mono dim conc pole future h17 hthree hε good
    W anchor complete sep full A o (range (A.phi b ∘ i b)) dense
  rintro _ ⟨y,rfl⟩
  let z (r : ℝ) := (CoveredRegularSpacetime.nativePoint
    (maximalIntegralCurve Z (e b y) (r-clock (e b y)))).val
  refine ⟨z,?_,?_,?_⟩
  · intro t _
    dsimp only [z]
    rw [time,← endpoint,native]
    change ((D t y).val : O.flow.regularPart).val =
      ⟨⟨t,t.2.2,t.2.1⟩,A.phiInv t (A.phi b (i b y))⟩
    rw [orbit]
    exact (SliceManifold.mk_toSlice (F := O.flow) ⟨t.2.2,t.2.1⟩ (D t y).val).symm
  · intro r _
    exact P.original_exact_atlas_covered_native_points_smooth_on_selected_presentation full
      (dim.symm ▸ conc) σ κ mono K image _
  · intro r hr
    have neg : r < 0 := hr.2.trans (by norm_num)
    let t : T := ⟨r,full.ge (mem_Iic.mpr neg.le),neg⟩
    apply covered_maximal_characteristic_native_germ_at_surviving_time O ord inter_subset_left
      cc charts n W Z smooth unit field (e b y) r
    change r - clock (e b y) ∈ maximalIntegralCurveInterval Z (e b y)
    rw [time b y]
    exact survives t y

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
