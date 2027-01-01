/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpaceTimeChartFamilyGenSplit

/-! # Child (a2-iii-1) in dimension `n`, the chart heat equation with the time-vector drift

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10` (line 7129).

`centredChartCoordHeatDriftGen` proves the frozen `CentredChartCoordHeatDriftStatementGen`
(`CentredLimitSpaceTimeChartFamilyGenSplit.lean:196`). It is the line-for-line port of the proved
`n = 4` closer `centredChartCoordHeatDrift_of_children`
(`CentredChartCoordHeatDriftChildren.lean:295`), with the three proved generic children
`chartHeatTimeChain`, `gramTimeVector`, `movingSliceLaplacian`
(`CentredChartCoordHeatDriftProof.lean`) and the generic assembly `cchd_core`. Port dictionary:
`h.limitRow Y hent ↦ h.pastLimitRow Y hent`, `(z i).time ↦ s i`, `Fin 2 ↦ Fin (n - 2)`,
`h.start_add ↦ h.pastStartAdd`, `centredPoleCoords ↦ centredPoleCoordsGen`;
`centredLinearAction_smooth_heat` is generic in the number of coordinates.

Corollaries: the chart family, the space-time slice child and the split smoothness child (a1-S)
in dimension `n` over the one remaining child `CentredChartFamilyCoordSupStatementGen`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (a2-iii-1) in dimension `n`, proved** (port of
`centredChartCoordHeatDrift_of_children`, `CentredChartCoordHeatDriftChildren.lean:295`). The row
time `sᵢ + 1/2 + t` lies in the interior of the heat window `[sᵢ - δᵢ⁻¹, sᵢ + 1]`
(`CentredSplitRowsGen.pastStartAdd`), where the normalized coordinates are smooth and solve the
heat equation (`centredLinearAction_smooth_heat`); near `x` the moving chart is the read
`lrstRead (Dg.map i)`, its slice is `lrstSliceRead`, and `cchd_core` gives the drift equation
with the Gram matrix `ccpMetric` and the time vector `ccpTime`. -/
theorem centredChartCoordHeatDriftGen {n : ℕ} :
    CentredChartCoordHeatDriftStatementGen.{u} E n := by
  intro _ _ _ A X y s p B δ D h Y hent φ R C _ M _ hI hIn hcompat Dg c a b hab hsub
    hwin j ch hch i x hx hD hdet
  have hs : x.2 ∈ Icc a b := Ioo_subset_Icc_self hx.2
  have hsT : x.2 ∈ c.times := interior_subset (hsub hs)
  obtain ⟨hF, -⟩ := ccps_read_setup Dg c hab hsub hwin hch i hx hD
  have hdimc : c.dim = Module.finrank ℝ E :=
    Dg.dim_eq c (ch.symm x.1, stChartWindowTime c hab hsub x.2) (Dg.domain_subset i hD)
  -- the row time is interior to the heat window
  have hTs : (h.pastLimitRow Y hent (φ i)).T + x.2 ∈
      Ioo (splittingStart (s (φ i)) (δ (φ i)) 1) (s (φ i) + 1) := by
    have hσ := hwin hs
    have h1 := h.pastStartAdd (φ i)
    change s (φ i) + 1 / 2 + x.2 ∈ _
    constructor <;> linarith [hσ.1, hσ.2]
  obtain ⟨hsm, hht⟩ := centredLinearAction_smooth_heat (X (φ i)).data.S.base.metric
    (Icc (splittingStart (s (φ i)) (δ (φ i)) 1) (s (φ i) + 1)) (y (φ i)) (B (φ i))
    (s (φ i)) (p (φ i)) (h.smooth (φ i)) (fun k t ht x => h.heat (φ i) k t ht x)
  -- the moving chart is smooth at `x`
  have hΦev : (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) =ᶠ[𝓝 x]
      lrstRead (Dg.map i) (h.pastLimitRow Y hent (φ i)).p c ch ∘
        fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ => (x'.2, x'.1) := by
    have hev : ∀ᶠ x' : EuclideanSpace ℝ (Fin c.dim) × ℝ in 𝓝 x, x'.2 ∈ Ioo a b :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx.2)
    filter_upwards [hev] with x' hx'
    exact cchd_window_read (Dg.map i) _ c hab hsub ch (Ioo_subset_Icc_self hx') x'.1
  have hΦsm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, E) ∞
      (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) x := by
    have hsw : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ)
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) ∞
        (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ => (x'.2, x'.1)) x :=
      (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffAt
    exact (hF.comp x hsw).congr_of_eventuallyEq hΦev
  -- the slice and its open set
  have hslice : lrstSliceRead (Dg.map i) c ch x.2 hsT =
      fun z => Dg.map i (stChartWindowPoint c hab hsub (ch.symm z, x.2)) :=
    funext fun z => (cchd_window_slice (Dg.map i) c hab hsub ch hs hsT z).symm
  have hreg : ((x.2, x.1) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈
      lrstChartRegion₀ c ch (Dg.domain i) := by
    refine ⟨hsub hs, hx.1, fun h' => ?_⟩
    have he : stChartWindowTime c hab hsub x.2 = ⟨x.2, h'⟩ :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub hs)
    rw [show stChartWindowPoint c hab hsub (ch.symm x.1, x.2) =
      c.toSpaceTime (ch.symm x.1, ⟨x.2, h'⟩) from
        congrArg (fun t => c.toSpaceTime (ch.symm x.1, t)) he] at hD
    exact hD
  have hUo : IsOpen {z : EuclideanSpace ℝ (Fin c.dim) |
      (x.2, z) ∈ lrstChartRegion₀ c ch (Dg.domain i)} :=
    (isOpen_lrstChartRegion₀ c ch (Dg.domain_open i)).preimage
      (continuous_const.prodMk continuous_id)
  have hΨ : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (lrstSliceRead (Dg.map i) c ch x.2 hsT)
      {z | (x.2, z) ∈ lrstChartRegion₀ c ch (Dg.domain i)} := by
    have h1 := (Dg.joint_smooth c i ch hch).comp
      ((contDiff_const.prodMk contDiff_id :
        ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin c.dim) => (x.2, z)).contMDiff.contMDiffOn)
      (fun z hz => hz)
    refine h1.congr fun z _ => ?_
    exact (congrFun (lrstRead_slice_eq (Dg.map i) _ c ch hsT) z).symm
  -- the time vector of the moving chart
  have hI4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun σ => lrstRead (Dg.map i) (h.pastLimitRow Y hent (φ i)).p c ch (σ, x.1)) x.2 1 =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, E)
        (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) x (0, 1) := by
    have hev : (fun σ => lrstRead (Dg.map i) (h.pastLimitRow Y hent (φ i)).p c ch (σ, x.1))
        =ᶠ[𝓝 x.2] (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) ∘
          fun σ => (x.1, σ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx.2] with σ hσ
      exact (cchd_window_read (Dg.map i) _ c hab hsub ch (Ioo_subset_Icc_self hσ) x.1).symm
    have hκ : HasFDerivAt (fun σ : ℝ => (x.1, σ))
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin c.dim)).prod (ContinuousLinearMap.id ℝ ℝ)) x.2 :=
      (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
    have hcomp := HasMFDerivAt.comp (f := fun σ : ℝ => (x.1, σ)) x.2
      (hΦsm.mdifferentiableAt (by simp)).hasMFDerivAt hκ.hasMFDerivAt
    rw [(hcomp.congr_of_eventuallyEq_abuse hev).mfderiv]
    rfl
  have hτ : ∀ m : Fin c.dim, ccpTime (h.pastLimitRow Y hent) φ Dg.map c ch i x m =
      ((h.pastLimitRow Y hent (φ i)).S.base.metric ((h.pastLimitRow Y hent (φ i)).T + x.2)).inner
        (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, E)
          (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
            Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) x (0, 1))
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (Dg.map i) c ch x.2 hsT) x.1
          (EuclideanSpace.single m 1)) := by
    intro m
    have e1 := cchd_inner_congr
      ((h.pastLimitRow Y hent (φ i)).S.base.metric ((h.pastLimitRow Y hent (φ i)).T + x.2))
      (cchd_window_read (Dg.map i) (h.pastLimitRow Y hent (φ i)).p c hab hsub ch hs x.1).symm
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        (fun σ => lrstRead (Dg.map i) (h.pastLimitRow Y hent (φ i)).p c ch (σ, x.1)) x.2 1)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E)
        (fun z => lrstRead (Dg.map i) (h.pastLimitRow Y hent (φ i)).p c ch (x.2, z)) x.1
        (EuclideanSpace.single m 1))
    refine e1.trans ?_
    rw [hI4, lrstRead_slice_eq (Dg.map i) _ c ch hsT]
    rfl
  exact cchd_core chartHeatTimeChain gramTimeVector movingSliceLaplacian
    ((h.pastLimitRow Y hent (φ i)).S.base.metric ((h.pastLimitRow Y hent (φ i)).T + x.2))
    (centredPoleCoordsGen B y s p (φ i) j)
    (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2)))
    (h.pastLimitRow Y hent (φ i)).T x (lrstSliceRead (Dg.map i) c ch x.2 hsT)
    {z | (x.2, z) ∈ lrstChartRegion₀ c ch (Dg.domain i)}
    (ccpMetric (h.pastLimitRow Y hent) φ Dg.map c ch i)
    (ccpTime (h.pastLimitRow Y hent) φ Dg.map c ch i)
    hdimc hΦsm ((hsm j).contMDiffAt (prod_mem_nhds (Icc_mem_nhds hTs.1 hTs.2) univ_mem))
    ((hsm j).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      fun _ => ⟨Ioo_subset_Icc_self hTs, mem_univ _⟩)
    ((hht j _ (Ioo_subset_Icc_self hTs) _).hasDerivAt (Icc_mem_nhds hTs.1 hTs.2))
    hUo hreg hΨ hslice
    (fun z a' b' => by
      simp only [ccpMetric, Matrix.of_apply, lrstRowMetricCoord, hsT, ↓reduceDIte])
    (fun a' b' => (ccps_metric_contDiffAt Dg c hab hsub hwin hch i hx hD a' b').differentiableAt
      (by simp))
    hτ hdet

/-! ## Corollaries over CoordSup Gen alone -/

/-- **The chart family in dimension `n` over CoordSup Gen** (a2-i), with HeatDrift Gen proved. -/
theorem centredLimitSpaceTimeChartFamilyGen_of_coordSup {n : ℕ}
    (hsup : CentredChartFamilyCoordSupStatementGen.{u} E n) :
    CentredLimitSpaceTimeChartFamilyStatementGen.{u} E n :=
  centredLimitSpaceTimeChartFamilyGen_of_children hsup centredChartCoordHeatDriftGen

/-- **The space-time slice child in dimension `n` over CoordSup Gen.** -/
theorem centredLimitTieSpaceTimeSliceGen_of_coordSup {n : ℕ}
    (hsup : CentredChartFamilyCoordSupStatementGen.{u} E n) :
    CentredLimitTieSpaceTimeSliceStatementGen.{u} E n :=
  centredLimitTieSpaceTimeSliceGen_of_children hsup centredChartCoordHeatDriftGen

/-- **Child (a1-S) in dimension `n` over CoordSup Gen.** -/
theorem centredLimitSplitSmoothGen_of_coordSup {n : ℕ}
    (hsup : CentredChartFamilyCoordSupStatementGen.{u} E n) :
    CentredLimitSplitSmoothStatementGen.{u} E n :=
  centredLimitSplitSmoothGen_of_children hsup centredChartCoordHeatDriftGen

end RicciFlow.Bamler.Structure
