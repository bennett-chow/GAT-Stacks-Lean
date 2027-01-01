/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpineSweepTwo
import RicciFlow.Bamler.Structure.SpineNoEarlyDeathGlue
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabWorldlineChartProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitFlatSliceSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarKernelSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarCoordMomentProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceAtomJetRProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowCapturedTimeJetProof
import RicciFlow.Bamler.Structure.LimitRowKernelJetOnCompactProof

/-! # hDevWA over its open frontier (job J313)

Bamler III, arXiv:2009.03243v2. Glue only, no new mathematics. J192's
`weakBckwdsFlatDevelopmentWA_of_sweepSlab` (12 binders) with every binder replaced by its newest
committed closer:

* `hWC`, `hDrift`, `hFarConc` through (SC) and (FX), as in `SpineSweepTwo`; (SC) by J253's
  `weakBckwdsDevStaticConeFarFlat_of_survival` with (B3-b) from (b-1), (b-2) (J239); (FX) by
  J151's closer with (KP) from (KP-lo), (KP-up) (J190) and (FC) from (FC-M-Q) alone (J231);
* `hLipScalar`, `hLipTrace`, `hLipBracket` from the shared atom jets (J207) with the `R` atom from
  (R-space), (R-time) (J217);
* `hKDTime`, `hLapTime` proved (J209).

The remaining binders are the 18 open leaves.

## (R-space) and (R-time) over one coordinate-ball child

`limitRowJetOnCompact_of_chartBall` is the localization of `limitRowKernelJetOnCompact_of_children`
for any jet property monotone in the bound. With it, (R-space) and (R-time)
(`WeakBckwdsDevRowSliceAtomJetRProof`) both follow from one child (**open**),
`LimitRowScalarJetChartBallStatement`: the bounds on `R`, `∂_u R` and `d_x R` at the chart points
of a closed coordinate ball whose double lies in the chart region of `ℛ*`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology

universe u uE

namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **hDevWA over its 18 open leaves.** -/
theorem weakBckwdsFlatDevelopmentWA_of_frontier
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hreg : WeakBckwdsDevSlabLimitChartRegularStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hb1 : WeakBckwdsDevSlabFarLimitRegularBallStatement.{u} E)
    (hb2 : WeakBckwdsDevSlabLimitRegularBallFlatStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo : WeakBckwdsDevStaticConeBaseMomentLowerStatement.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hFCQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hCapRow : WeakBckwdsDevNoExpansionCaptureSingularRowStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hVol : LimitRowBackwardBallVolumeFloorStatement.{u} E)
    (hRs : LimitRowScalarSpaceJetOnCompactStatement.{u} E)
    (hRt : LimitRowScalarTimeJetOnCompactStatement.{u} E)
    (hLap : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetLaplacianAtom)
    (hGrad : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetGradSqAtom)
    (hPot : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetPotentialAtom) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  let sc := weakBckwdsDevStaticConeFarFlat_of_survival hB2 hreg hsv
    (weakBckwdsDevSlabFarLimitFlatSlice_of_children hb1 hb2) hB3c
  let fx := weakBckwdsDevStaticConeFarKernel_of_children
    (weakBckwdsDevStaticConeFarKernelPersist_of_children hKPlo hKPup)
    (weakBckwdsDevStaticConeFarCoord_of_secondMoment hFCQ)
  let lip := weakBckwdsDevRowSliceLocalLip'_of_jet
    ⟨weakBckwdsDevRowSliceAtomJetScalar'_of_children hRs hRt, hLap, hGrad, hPot⟩
  weakBckwdsFlatDevelopmentWA_of_sweepSlab
    (weakBckwdsDevWideSlabWorldlineChart_of_children
      (weakBckwdsDevWideSlabWorldlinePoint_of_staticCone fx)
      (weakBckwdsDevWideSlabFarChart_of_staticCone sc))
    (weakBckwdsDevWideSlabCentreDrift_of_children
      (weakBckwdsDevWideSlabCentreCurv_of_staticCone sc fx) weakBckwdsDevWideSlabRowDrift)
    hSC hCapRow
    (weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall
      (weakBckwdsDevFarKernelMassBall_of_children
        (weakBckwdsDevFarKernelFlatBall_of_staticCone sc fx) weakBckwdsDevFarPStarContainment))
    hFarCoord lip.1 lip.2.1 lip.2.2 hVol weakBckwdsDevRowRadialKernelDefectTimeShiftSmall'
    weakBckwdsDevRowSplitLapTimeShiftSmallAtRegular'

/-! ## Localization on compacta of `ℛ*` -/

section ChartBall

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- **Jet bounds on a compact `Q ⊆ ℛ*` from bounds on coordinate balls**, for any property
monotone in the bound. The proof of `limitRowKernelJetOnCompact_of_children` with the property
abstracted. -/
theorem limitRowJetOnCompact_of_chartBall (hZ : IsLimitRowSlabLimit Z φ R C)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
    (P : ℕ → R.flow.SpaceTime → ℝ → Prop) (hmono : ∀ k θ B B', B ≤ B' → P k θ B → P k θ B')
    (hball : ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
      ∀ (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) (ε : ℝ), 0 < ε →
      Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) →
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε, ∀ hq : q.1 ∈ c.times,
        P k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)) B)
    {Q : Set R.flow.SpaceTime} (hQc : IsCompact Q)
    (hQs : Q ⊆ limitRowStar Z φ R C M a hI hIn hcompat) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ θ ∈ Q, P k θ B := by
  have hR : R.times = Iic 0 := hZ.2.1
  have hSo := isOpen_limitRowStar hR hS hI hIn hcompat
  have hkey : ∀ t : ℝ, t < 0 → R.times ∈ 𝓝 t := fun t ht => by
    rw [hR]
    exact Iic_mem_nhds ht
  refine limitRowKernelJet_of_local hQc hmono fun θ hθ => ?_
  have hθs := hQs hθ
  have hθ0 : (θ.time : ℝ) < 0 := by
    obtain ⟨hsw, -⟩ := hθs
    exact hsw.2
  obtain ⟨c, y, hs, hint, hcy⟩ := MetricFlow.exists_regularChart_interior
    (D.star_subset_regular hθs) (hkey _ hθ0)
  have hc' : chartAt (EuclideanSpace ℝ (Fin c.dim)) y ∈
      atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ y
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) y with hc'def
  have hy : y ∈ c'.source := mem_chart_source _ y
  have hwreg : ((θ.time : ℝ), c' y) ∈
      lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) := by
    refine ⟨hint, c'.map_source hy, fun h => ?_⟩
    change c.toSpaceTime (c'.symm (c' y), ⟨(θ.time : ℝ), h⟩) ∈
      limitRowStar Z φ R C M a hI hIn hcompat
    rw [c'.left_inv hy, show c.toSpaceTime (y, ⟨(θ.time : ℝ), h⟩) = θ from hcy]
    exact hθs
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (isOpen_lrstChartRegion₀ c c' hSo) _ hwreg
  have hball' : Metric.ball ((θ.time : ℝ), c' y) (2 * (r / 2)) ⊆
      lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) := by
    rwa [show 2 * (r / 2) = r by ring]
  obtain ⟨B, hB'⟩ := hball c c' hc' _ (r / 2) (half_pos hr) hball'
  set S : Set (c.Carrier × c.times) := (c'.source ×ˢ univ) ∩
    (fun p : c.Carrier × c.times => ((p.2 : ℝ), c' p.1)) ⁻¹'
      Metric.ball ((θ.time : ℝ), c' y) (r / 2) with hSdef
  have hSopen : IsOpen S := by
    have hcont : ContinuousOn (fun p : c.Carrier × c.times => ((p.2 : ℝ), c' p.1))
        (c'.source ×ˢ univ) :=
      (continuous_subtype_val.comp continuous_snd).continuousOn.prodMk
        (c'.continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1)
    exact hcont.isOpen_inter_preimage (c'.open_source.prod isOpen_univ) Metric.isOpen_ball
  have hθS : (y, (⟨θ.time, hs⟩ : c.times)) ∈ S :=
    ⟨⟨hy, mem_univ _⟩, Metric.mem_ball_self (half_pos hr)⟩
  refine ⟨c.toSpaceTime '' S,
    (c.isOpenEmbedding_toSpaceTime.isOpenMap S hSopen).mem_nhds ⟨_, hθS, hcy⟩, B, ?_⟩
  filter_upwards [hB'] with k hk
  rintro _ ⟨⟨y', τ⟩, ⟨⟨hy', -⟩, hτ⟩, rfl⟩
  have h := hk ((τ : ℝ), c' y') (Metric.ball_subset_closedBall hτ) τ.2
  simp only [c'.left_inv hy'] at h
  exact h

/-- The three scalar-curvature jet bounds at a point `θ` of the limit, for the row `k` and the
constant `B`: `|R|`, `|∂_u R|` at the fixed row point, and `|d_x R(v)| ≤ B |v|_g`. -/
def LimitRowScalarJetAt (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) (k : ℕ)
    (θ : R.flow.SpaceTime) (B : ℝ) : Prop :=
  |metricScalarAt ((Z (φ k)).S.base.metric ((Z (φ k)).T + (θ.time : ℝ))) (D.map k θ)| ≤ B ∧
    |deriv (fun u => metricScalarAt ((Z (φ k)).S.base.metric ((Z (φ k)).T + u))
      (D.map k θ)) (θ.time : ℝ)| ≤ B ∧
    ∀ v : TangentSpace 𝓘(ℝ, E) (D.map k θ),
      |mvfderiv 𝓘(ℝ, E) (fun x' => metricScalarAt
        ((Z (φ k)).S.base.metric ((Z (φ k)).T + (θ.time : ℝ))) x') (D.map k θ) v| ≤
      B * Real.sqrt (((Z (φ k)).S.base.metric ((Z (φ k)).T + (θ.time : ℝ))).inner
        (D.map k θ) v v)

/-- The scalar jet bounds are monotone in the constant. -/
theorem LimitRowScalarJetAt.mono {D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id}
    {k : ℕ} {θ : R.flow.SpaceTime} {B B' : ℝ} (h : LimitRowScalarJetAt D k θ B) (hB : B ≤ B') :
    LimitRowScalarJetAt D k θ B' :=
  ⟨h.1.trans hB, h.2.1.trans hB,
    fun v => (h.2.2 v).trans (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _))⟩

end ChartBall

variable (E) in
/-- **Child (R-ball-jet): the scalar-curvature jet on a coordinate ball.** For glued maps `D`
along the whole sequence, a regular chart `c`, an atlas chart `c'` and a ball `B(w, 2ε)` in the
chart region of `ℛ*`, there is `B` with, eventually in `k`, the three bounds
`LimitRowScalarJetAt D k θ B` at every chart point `θ = c(c'⁻¹ z, σ)`, `(σ, z) ∈ B̄(w, ε)`.

*Why true (route).* As `LimitRowKernelJetChartBallStatement` (proved,
`LimitRowKernelJetChartBallProof`), with the scalar curvature for the kernel and no density
step. Let `Ψ_k = lrstRead (D.map k) p_k c c'`. On `B̄(w, 3ε/2)` the pulled back metrics
`Ψ_k^* g_k` converge in `C^∞` to the non-degenerate limit (`joint_metric`), and `R` is a smooth
function of the coordinate two-jet of the metric (`metricScalarAt_eq_scalarJet`), so
`q ↦ R_k(Ψ_k q, T + q.1)` is eventually bounded in `C¹` on `B̄(w, ε)`. Step 4 of the kernel
proof transfers this: `chartLower` gives `|d_xR(v)| ≤ C λ^{-1/2} |v|_g`, and `chartField` with
`δ = 1` gives `X` with `dΨ_k(1, X) = 0`, `|X| ≤ 1`, so the derivative of `u ↦ R(x, T + u)` at a
fixed row point is `D(R_k ∘ Ψ_k)(1, X)`, of size `≤ C`.

*Refute check.* Static flat rows with `D` the identity: `R = 0`. Shrinking round spheres
`R = n/(2(-t))`: the chart region of `ℛ*` lies at times `≤ -δ < 0`, where `R`, `∂_t R = n/(2t²)`
and `dR = 0` are bounded. -/
def LimitRowScalarJetChartBallStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (M : ℕ) (a : ℝ),
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
    c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ∀ (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) (ε : ℝ), 0 < ε →
    Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) →
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε, ∀ hq : q.1 ∈ c.times,
      LimitRowScalarJetAt D k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)) B

/-- **(R-space) and (R-time) over the coordinate-ball child.** -/
theorem limitRowScalarJetOnCompact_of_chartBall
    (hB : LimitRowScalarJetChartBallStatement.{u} E) :
    LimitRowScalarSpaceJetOnCompactStatement.{u} E ∧
      LimitRowScalarTimeJetOnCompactStatement.{u} E := by
  constructor
  · intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D Q hQc hQs
    obtain ⟨B, hB'⟩ := limitRowJetOnCompact_of_chartBall hZ hS D
      (fun k θ B => LimitRowScalarJetAt D k θ B) (fun _ _ _ _ hBB' h => h.mono hBB')
      (hB Z hlim φ R C hZ M a hlt hS hI hIn hcompat D) hQc hQs
    exact ⟨B, hB'.mono fun k hk θ hθ => ⟨(hk θ hθ).1, (hk θ hθ).2.2⟩⟩
  · intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D Q hQc hQs
    obtain ⟨B, hB'⟩ := limitRowJetOnCompact_of_chartBall hZ hS D
      (fun k θ B => LimitRowScalarJetAt D k θ B) (fun _ _ _ _ hBB' h => h.mono hBB')
      (hB Z hlim φ R C hZ M a hlt hS hI hIn hcompat D) hQc hQs
    exact ⟨B, hB'.mono fun k hk θ hθ => (hk θ hθ).2.1⟩

/-- **hDevWA over 17 open leaves**: (R-space) and (R-time) replaced by the coordinate-ball
child `LimitRowScalarJetChartBallStatement`. -/
theorem weakBckwdsFlatDevelopmentWA_of_frontier'
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hreg : WeakBckwdsDevSlabLimitChartRegularStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hb1 : WeakBckwdsDevSlabFarLimitRegularBallStatement.{u} E)
    (hb2 : WeakBckwdsDevSlabLimitRegularBallFlatStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo : WeakBckwdsDevStaticConeBaseMomentLowerStatement.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hFCQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hCapRow : WeakBckwdsDevNoExpansionCaptureSingularRowStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hVol : LimitRowBackwardBallVolumeFloorStatement.{u} E)
    (hRball : LimitRowScalarJetChartBallStatement.{u} E)
    (hLap : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetLaplacianAtom)
    (hGrad : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetGradSqAtom)
    (hPot : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetPotentialAtom) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_frontier hB2 hreg hsv hb1 hb2 hB3c hKPlo hKPup hFCQ hSC
    hCapRow hFarCoord hVol (limitRowScalarJetOnCompact_of_chartBall hRball).1
    (limitRowScalarJetOnCompact_of_chartBall hRball).2 hLap hGrad hPot

end RicciFlow.Bamler.Structure
