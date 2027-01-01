/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceChildrenPrime
import RicciFlow.Bamler.Structure.CentredLimitWindowCoordinateProof
import RicciFlow.Bamler.Structure.CentredLimitSpaceTimeChartFamilyChildren

/-! # Child 7b-1(α1′), `y∞` on the window component with the reach, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7131; Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence`
(Theorem 9.31(c)).

`centredLimitWindowCoordinateReach` proves the frozen `CentredLimitWindowCoordinateStatement'`
(`CentredLimitFlatTranslationSliceChildrenPrime.lean`) with no hypotheses.

The slice convergence of (α1) (`centredLimitWindowCoordinate`) comes from the slice engine, whose
statement keeps only `Nonempty (SliceConvergence …)`, so its reach is not available. Here the
slice convergence is built instead from the glued maps `Dg` of Theorem 9.31 along the whole
sequence, tied to `C` (`LimitRowSpacetimeMapsAlong''`, `limitRowSpacetimeWholeSequence'`, as in
`centredLimitSpaceTimeChartFamily_of_children`), read on the flow-box chart `c₁` of the window
component `S` at `-5/8` (`stSliceOfMaps`). Its charts are `Dg.map i x` (the flow-box chart is the
inclusion at its base time, `RegularChart.toSpaceTime_flowBox_self`), so the reach is
`Dg.point_tendsto`, passed to `κ₁`. The coordinate limit and its identities are those of (α1),
now for this `Lc`: the proved kernel floor `centredBaseKernelFloor`, `CentredPastRows.baseSlice`,
`limitFromStrongSplitting` along `φ ∘ κ₁` and `coordinateLimit_baseSlice_iff`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A slice convergence along `φ` restricts to one along `φ ∘ χ` (file-local copy of
`SliceConvergence.subseq`). -/
private def reachCoordSubseq {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] {g : SmoothRiemannianMetric (𝓡 d) N} (L : SliceConvergence X φ t g)
    {χ : ℕ → ℕ} (hχ : StrictMono χ) : SliceConvergence X (fun i => φ (χ i)) t g where
  domain i := L.domain (χ i)
  domain_open i := L.domain_open (χ i)
  exhausts K hK := hχ.tendsto_atTop.eventually (L.exhausts K hK)
  chart i := L.chart (χ i)
  chart_smooth i := L.chart_smooth (χ i)
  chart_injOn i := L.chart_injOn (χ i)
  metric_converges c hc K hK hKc p := (L.metric_converges c hc K hK hKc p).comp_subseq hχ
  radius_lower K hK := by
    obtain ⟨r, hr, h⟩ := L.radius_lower K hK
    exact ⟨r, hr, hχ.tendsto_atTop.eventually h⟩
  density_lower K hK := by
    obtain ⟨η, hη, c, hc, h⟩ := L.density_lower K hK
    exact ⟨η, hη, c, hc, hχ.tendsto_atTop.eventually h⟩

attribute [local instance] neZero_finrank_euclidean_four

/-- **Child 7b-1(α1′), proved: `y∞` on the window component, with the reach of its slice
convergence.** -/
theorem centredLimitWindowCoordinateReach : CentredLimitWindowCoordinateStatement'.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim x₀ κ₁ hκ₁
  obtain ⟨hI, hIn, hJI⟩ := iic_zero_window_facts hlim.2.1
  have hcompat : ∀ φ ψ : R.flow.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity
        (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  have hJ : ∀ r ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), Ioo (-3 / 4 : ℝ) (-1 / 2) ∈ 𝓝[R.times] r :=
    fun r hr => mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hr.1 hr.2)
  have h58 : (-5 / 8 : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) := ⟨by norm_num, by norm_num⟩
  set S := windowSliceComponent R.flow x₀ with hSdef
  have hsurv : ∀ x ∈ S, Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆
      (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes (x : R.flow.regularPart) := by
    intro x hx r hr
    obtain ⟨c', b, h₁, hc'J, hb⟩ := windowSliceComponent_subset R.flow x₀ hx
    have hopen : ∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), s ∈ c'.openTimes := fun s hs =>
      ⟨hc'J hs, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hc'J)⟩
    have hφ : c'.toRegularPartChart ∈ (R.flow.regularPartSpacetime hI hIn hcompat).atlas :=
      ⟨c', rfl⟩
    have h' := RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_chart_of_mem_times
      (𝓢 := R.flow.regularPartSpacetime hI hIn hcompat) (φ := c'.toRegularPartChart) hφ b
      (hopen _ h58) (hopen r hr)
    have hx' : c'.toRegularPartChart (b, ⟨-5 / 8, hopen _ h58⟩) =
        (x : R.flow.regularPart) := Subtype.ext hb
    rw [hx'] at h'
    exact h'.mem_survivalTimes
  have hmet : SliceManifold.flowBoxMetric hI hIn hcompat S (-5 / 8) = windowSliceMetric R.flow x₀ :=
    SliceManifold.flowBoxMetric_self hI hIn hcompat S
  let c₁ := RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJ hsurv
  have hc₁d : c₁.dim = 4 := rfl
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c₁.dim))) :=
    neZero_finrank_euclidean_four
  have hself : ∀ x : S, c₁.toSpaceTime (x, ⟨-5 / 8, h58⟩) =
      (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime) :=
    RegularChart.toSpaceTime_flowBox_self hI hIn hcompat S ordConnected_Ioo hJI hJ hsurv h58
  -- the glued maps of Theorem 9.31 along the whole sequence, on the window `(-1, 0)`
  have htol := h.limitRow_tolerance_tendsto Y hent
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hIw := hS.ordConnected_times
  have hInw := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcw := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.limitRow Y hent) htol φ R C hlim
    (-1) N hlt hS hIw hInw hcw fun σ hσ => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.limitRow Y hent) htol φ R C hlim (-1) N hlt hS
        hIw hInw hcw σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  -- the slice `c₁(·, -5/8)` lies in `ℛ*`
  have hstar : ∀ q : c₁.Carrier, c₁.toSpaceTime (q, ⟨-5 / 8, h58⟩) ∈
      limitRowStar (h.limitRow Y hent) φ R C N (-1) hIw hInw hcw := by
    intro q
    rw [hself q]
    refine mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hIw hInw hcw
      (((show S from q) : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart).2 ?_
    rw [SliceManifold.time_val]
    norm_num
  let Lc : SliceConvergence (h.limitRow Y hent) φ (-5 / 8) (c₁.metric (-5 / 8)) :=
    stSliceOfMaps Dg.toLimitRowSpacetimeMapsAlong' c₁ (-5 / 8) ⟨-5 / 8, h58⟩ rfl hstar
  -- the coordinate limit along a subsequence of `κ₁`
  have hden := centredBaseKernelFloor (E := E) hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    c₁ (-5 / 8) h58 (by norm_num) Lc
  have hφκ : StrictMono (fun i => φ (κ₁ i)) := hlim.1.comp hκ₁
  obtain ⟨ψ, hψ, yS, hcl, hgr, hhe, -⟩ := limitFromStrongSplitting (E := E) (k := 2)
    (by omega) A (h.splitRow Y hent) (centredPoleCoords B y (fun i => (z i).time) p)
    h.tendsto (h.splitRow_split Y hent) (fun i => φ (κ₁ i)) hφκ (-5 / 8 + 1 / 2) (by norm_num)
    c₁.dim c₁.Carrier (c₁.metric (-5 / 8)) (by omega) (reachCoordSubseq (h.baseSlice Lc hden) hκ₁)
  have hcl' : (h.baseSlice Lc hden).CoordinateLimit
      (centredPoleCoords B y (fun i => (z i).time) p) (κ₁ ∘ ψ) yS := hcl
  rw [← hmet]
  refine ⟨Lc, fun x => ?_, ψ, hψ, yS, (h.coordinateLimit_baseSlice_iff Lc hden (κ₁ ∘ ψ) yS).1 hcl',
    hgr, hhe⟩
  -- the reach: `Dg.point_tendsto` at the constant time `-5/8`, passed to `κ₁`
  have hpt := Dg.point_tendsto _ (hstar x) (fun _ => -5 / 8) tendsto_const_nhds fun k => by
    refine ⟨?_, by norm_num⟩
    rw [h.limitRow_shiftStart]
    have := h.inv_ge (φ (id k))
    linarith
  have h2 := hpt.comp' hκ₁
  rw [← hself x]
  exact h2

end RicciFlow.Bamler.Structure
