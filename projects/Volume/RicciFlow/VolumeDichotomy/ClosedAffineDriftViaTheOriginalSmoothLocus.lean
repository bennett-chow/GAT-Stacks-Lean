/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAffineDriftFromNativeModelOrbits
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOriginalPhysicalKernelDilation

/-! # An actual finite comparison atlas for the affine first moment -/
noncomputable section
open Set Filter Metric MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option backward.isDefEq.respectTransparency false in
private theorem affine_drift_of_direct_window_atlas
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
    (o : X) (U : Set X) (dense : Dense U)
    (Z : Set (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.SpaceTime)
    (top : -(1 / 4 : ℝ) ≤ 0)
    (atlas : P.HasDirectOriginalWindowAtlas (-4) (-(1 / 4)) top Z) :
    let O := P.originalOpenPairs none
    let T := Q.times ∩ Iio (0 : ℝ)
    let J := Ioo (-4 : ℝ) (-(1 / 4))
    let ord : O.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    (∀ x ∈ U, ∃ z : ℝ → O.flow.SpaceTime,
      (∀ (t : T), (t : ℝ) ∈ J → z t = ⟨⟨t,t.2.2,t.2.1⟩,A.phiInv t x⟩) ∧
      (∀ q ∈ J, z q ∈ Z) ∧
      ∀ q ∈ J, HasOriginalNativeCharacteristicAt O ord (Module.finrank ℝ E) W z q) →
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (s t : T) (st : s ≤ t),
      (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X,
        (∫⁻ z, edist (A.phiInv s x) z ∂Q.flow.kernel ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ st (A.phiInv t x)) ≤
          ENNReal.ofReal ((a + 16 * dist o x) * Real.sqrt ((t : ℝ) - s)) := by
  intro O T J ord orbits
  obtain ⟨times,σ,mσ,ι,_,K,cover,_,pairs,timewise,_⟩ := atlas
  apply P.original_global_affine_drift_of_covered_native_model_orbits dim conc pole future h17
    hthree hε good W anchor complete sep full A o U dense top times σ mσ K pairs timewise
  intro x hx
  obtain ⟨z,orbit,smooth,native⟩ := orbits x hx
  refine ⟨z,orbit,?_,native⟩
  intro r hr
  have neg : r < 0 := hr.2.trans (by norm_num)
  let t : T := ⟨r,full.ge (mem_Iic.mpr neg.le),neg⟩
  have eq := congrArg (fun w : O.flow.SpaceTime => (w.time : ℝ)) (orbit t hr)
  change ((z r).time : ℝ) = r at eq
  obtain ⟨i,y,ht,hit⟩ := cover (z r) (eq.symm ▸ hr) (smooth r hr)
  have time : r ∈ interior (K i).lim.times := eq ▸ ht
  refine ⟨i,y,time,?_⟩
  exact (congrArg (fun τ : (K i).lim.times =>
    (closedWindowRegularChartLift top (times none) (K i).lim).toSpaceTime (y,τ))
    (Subtype.ext eq.symm)).trans hit

private theorem exists_affine_drift_window_atlas (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (top : -(1 / 4 : ℝ) ≤ 0) :
    ∃ (κ : ℕ → ℕ) (hk : StrictMono κ),
      (P.subsequence κ hk.tendsto_atTop).HasDirectOriginalWindowAtlas
      (-4) (-(1 / 4)) top (P.originalOpenSmoothLocus full conc) :=
  P.exists_direct_window_atlas_through_original_smooth_points full conc (by norm_num) top

set_option maxHeartbeats 5000000 in
-- The kernel compares the reindexed atlas and its original spacetime in the orbit tests.
set_option backward.isDefEq.respectTransparency false in
/-- A single subsequence of closed rows and a single atlas cover all smooth model
orbits on the prescribed physical strip. The original native velocities then give
the affine drift for every model point, including the completion of the dense set. -/
theorem original_affine_drift_of_smooth_native_orbits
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
    let O := P.originalOpenPairs none
    let T := Q.times ∩ Iio (0 : ℝ)
    let J := Ioo (-4 : ℝ) (-(1 / 4))
    let ord : O.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    (∀ x ∈ U, ∃ z : ℝ → O.flow.SpaceTime,
      (∀ (t : T), (t : ℝ) ∈ J → z t = ⟨⟨t,t.2.2,t.2.1⟩,A.phiInv t x⟩) ∧
      (∀ q ∈ J, z q ∈ P.originalOpenSmoothLocus full (dim.symm ▸ conc)) ∧
      ∀ q ∈ J, HasOriginalNativeCharacteristicAt O ord (Module.finrank ℝ E) W z q) →
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (s t : T) (st : s ≤ t),
      (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X,
        (∫⁻ z, edist (A.phiInv s x) z ∂Q.flow.kernel ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ st (A.phiInv t x)) ≤
          ENNReal.ofReal ((a + 16 * dist o x) * Real.sqrt ((t : ℝ) - s)) := by
  intro O T J ord orbits
  have top : -(1 / 4 : ℝ) ≤ 0 := by norm_num
  obtain ⟨κ,mκ,atlas⟩ := P.exists_affine_drift_window_atlas full (dim.symm ▸ conc) top
  let D := P.subsequence κ mκ.tendsto_atTop
  exact D.affine_drift_of_direct_window_atlas dim conc pole future h17 hthree
    (hε.comp mκ.tendsto_atTop) (mκ.tendsto_atTop.eventually good) W (anchor.comp mκ.tendsto_atTop)
    complete sep full A o U dense (P.originalOpenSmoothLocus full (dim.symm ▸ conc)) top atlas
    orbits

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
