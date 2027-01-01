/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalInnerCutoffGradientCost
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasCompactCutoff
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasKernelCutoffPlateau
import RicciFlow.VolumeDichotomy.ClosedInnerOuterExcessApproximation
import RicciFlow.VolumeDichotomy.ClosedSliceBallInTerminalWindow
import RicciFlow.VolumeDichotomy.ClosedRegularNashVariationPacking
/-! # Native compact tests for intrinsic distances and all later heat poles -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A bounded smooth test supported in an intrinsic ball has compact smooth
approximants on the same earlier atlas. Their ordinary gradient excess vanishes,
and every later transition kernel sees eventual agreement almost everywhere. -/
theorem original_compact_recovery_of_intrinsic_ball_test
    (full : Q.times = Iic h) (hdim : Module.finrank ℝ E = 4) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
    (∀ κ : ℕ → ℕ, StrictMono κ → P.originalSelectedSmoothLocus full conc (σ ∘ κ) =
      P.originalSelectedSmoothLocus full conc σ) →
    (∀ z ∈ P.originalSelectedSmoothLocus full conc σ,
      ∃ i, ∃ w : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (w, ⟨_, interior_subset ht⟩) = z) →
    ∀ (_p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h),
      let τ : Q.times := ⟨s, full.ge (mem_Iic.mpr s.2.le)⟩
      let τo : (P.originalOpenPairs none).times := ⟨s,s.2,τ.2⟩
      let F := (P.originalOpenPairs none).flow
      let V := P.originalAtlasSliceDomain σ K s 4
      let g := (SliceManifold.metric F s 4).restrictOpen V
      let e (x : V) := SliceManifold.toSlice (F := F) τo.2 x.val
      ∀ [SigmaCompactSpace V] (q : V) (R : ℝ≥0) (f : V → ℝ) (L B : ℝ),
        ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f → 0 < L → 0 ≤ B → (∀ x, |f x| ≤ B) →
        (∀ x, R ≤ riemannianEDistOf g q x → f x = 0) →
        (∀ x, Real.sqrt (normGradSqFun g f x) ≤ L) →
        ∃ (v : ℕ → V → ℝ) (l : ℕ → ℝ), (∀ i, 0 < l i) ∧ Tendsto l atTop (𝓝 L) ∧
          (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ ∀ x, |v i x| ≤ B) ∧
          Tendsto (fun i => ∫ x, max (Real.sqrt (normGradSqFun g (v i) x) - l i) 0
            ∂riemannianVolumeMeasure (𝓡 4) V g) atTop (𝓝 0) ∧
          ∀ (t : Q.times) (hst : τ < t) (y : Q.flow.Slice t),
            ∀ᵐ x ∂(Q.flow.kernel τ t hst.le y).comap e, ∀ᶠ i in atTop, v i x = f x := by
  classical
  intro conc stable cover p s τ τo F V g e _ q R f L B sf hL hB bd supp slope
  obtain ⟨A,win⟩ := closedPastPoleCoverWindow_contains_slice_balls Q full hH p s (e q)
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (𝓡 4) V g
  have inWindow (x : V) (nz : x ∈ support f) :
      (⟨s,e x⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
        closedPastPoleCoverWindow Q full p s (A + R) := by
    have close : riemannianEDistOf g q x < R := lt_of_not_ge fun outside => nz (supp x outside)
    have ambient := (SliceManifold.edist_toSlice_le_riemannianEDistOf τo.2 q.val x.val).trans
      (riemannianEDistOf_le_restrictOpen _ V q x)
    exact win R (e x) (ambient.trans close.le)
  obtain ⟨C,hC,a,ha,cost⟩ := P.original_inner_cutoff_gradient_length_cost full conc hdim hpole h17
    hthree σ hσ stable K p s (A + R)
  let δ (i : ℕ) : ℝ≥0 := a / ((i : ℝ≥0) + 2)
  have hδ i : 0 < δ i := div_pos ha (by positivity)
  have smallδ i : δ i < a := div_lt_self ha (by
    have := (i : ℝ≥0).coe_nonneg
    exact_mod_cast (by linarith : 1 < (i : ℝ) + 2))
  have toZero : Tendsto (fun i => (δ i : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [δ,div_eq_mul_inv,Nat.cast_add,add_assoc,show (1:ℝ)+1=2 by norm_num]
      using h.const_mul (a : ℝ)
  obtain ⟨rad,chart,cut⟩ :=
    P.exists_original_smooth_cutoffs_on_ancient_atlas_slices full conc σ hσ K
  choose χ sc unit low high slopeχ using fun i => cut s 4 (δ i) (NNReal.coe_pos.mpr (hδ i))
  let D := 12 * Classical.choose Real.exists_pos_deriv_smoothCutoff_bound
  have hD : 0 ≤ D := (mul_pos (by norm_num) (Classical.choose_spec
    Real.exists_pos_deriv_smoothCutoff_bound).1).le
  have lev i j (y : (K j).lim.Carrier) (ht : (s : ℝ) ∈ (K j).lim.times) (x : V)
      (hit : (K j).lim.toSpaceTime (y,⟨s,ht⟩) = (x.val : F.regularPart).val) :
      (P.originalAncientChartRadius σ (K j) s y ≤ δ i → χ i x = 0) ∧
      ((2 * δ i : ℝ≥0) ≤ P.originalAncientChartRadius σ (K j) s y → χ i x = 1) := by
    have eq := (congrArg rad hit).symm.trans (chart j y ⟨s,ht⟩)
    refine ⟨fun m => low i x ?_,fun m => high i x ?_⟩
    · simpa only [eq,ENNReal.ofReal_coe_nnreal] using m
    · change ENNReal.ofReal (2 * (δ i : ℝ)) ≤ rad _
      rw [eq,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_coe_nnreal]
      exact_mod_cast m
  let T (i : ℕ) := (i : ℝ) + 1
  have hT i : 0 < T i := by dsimp [T]; positivity
  choose ψ sp cp bounds one deriv using fun i =>
    P.original_compact_cutoff_with_small_derivative full conc hpole σ hσ stable K cover τo hdim
      (δ i) (NNReal.coe_pos.mpr (hδ i)) (χ i) (fun j y ht x hit small =>
        (lev i j y ht x hit).1 (by simpa only [ENNReal.ofReal_coe_nnreal] using small))
        (compactCovering V i) (isCompact_compactCovering V i) (T i) (hT i)
  have outer (x : V) : ∀ᶠ i in atTop, ψ i x = 1 := by
    obtain ⟨i,inside⟩ := exists_mem_compactCovering x
    exact (eventually_ge_atTop i).mono fun k hk => one k x (compactCovering_subset V hk inside)
  let W i x := |f x| * Real.sqrt (normGradSqFun g (χ i) x)
  have shell i := cost (δ i) (hδ i) (smallδ i) s f (χ i) B D sf.continuous bd hB (fun x hx => by
    let past (z : F.SpaceTime) : (closedLimitStrictPast Q full).SpaceTime :=
      ⟨⟨z.time,z.time.2.1⟩,z.point⟩
    exact (congrArg (fun z => past z ∈ closedPastPoleCoverWindow Q full p s (A + R))
      (SliceManifold.mk_toSlice τo.2 x.val)).mp (inWindow x hx))
    (sc i) (unit i) (slopeχ i) hD (lev i)
  have vanish : Tendsto (fun i => ∫ x, W i x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (f := fun i => ∫ x, W i x ∂μ) (fun i => integral_nonneg fun x =>
      mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (fun i => (shell i).2)
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp toZero).const_mul (C * B * D)
  have prep := closedSlice_compact_approximations_of_vanishing_shell_cost g μ f χ ψ sf sc sp cp
    unit bounds L B hB bd slope (fun i => 1 / T i) (fun i => (one_div_pos.mpr (hT i)).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) deriv (fun i => (shell i).1) vanish
  refine ⟨_,_,fun i => add_pos_of_pos_of_nonneg hL (mul_nonneg hB ((one_div_pos.mpr (hT i)).le)),
    prep.2.1,prep.1,prep.2.2.1,?_⟩
  intro t hst y
  have inner := P.original_spatial_radius_cutoffs_eventually_one_ae hdim full hpole hH h17 hthree
    σ hσ K s (fun i => (δ i : ℝ)) toZero χ (fun j y ht x hit i big =>
      (lev i j y ht x hit).2 (by simpa [ENNReal.ofReal_mul] using big)) t hst y
  exact inner.mono fun x hx => prep.2.2.2 x hx (outer x)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
