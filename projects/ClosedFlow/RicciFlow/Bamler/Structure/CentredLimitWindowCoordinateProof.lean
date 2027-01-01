/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceChildren
import RicciFlow.Bamler.Structure.CentredLimitCentreChartClosed
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Analysis.Heat.InitialRegularityDischarge

/-! # Child 7b-1(α1), `y∞` on the window component, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7131 (`SYNChangeBaseConv`, `Thm_limit_from_strong_splitting`, `eq_y_infty_identities`).

`centredLimitWindowCoordinate` proves the frozen `CentredLimitWindowCoordinateStatement`
(`CentredLimitFlatTranslationSliceChildren.lean`) with no hypotheses.

* `centredLimitWindowCoordinate_chart`: on every regular chart `c` of dimension `4` and every
  chart time `s < -1/2`, along every subsequence `κ₁` there are a forward slice convergence `Lc`
  onto `(c, g'_s)`, a further subsequence `ψ` and a coordinate limit along `κ₁ ∘ ψ` with
  orthonormal parallel gradients. The slice convergence is the engine's (through Lane A's
  `centredLimitPastSplitting'_of_kernelFloor`); the proved kernel floor `centredBaseKernelFloor`
  turns it into a slice convergence of the split rows (`CentredPastRows.baseSlice`), which is
  restricted to `κ₁`; then the proved `limitFromStrongSplitting` applies along `φ ∘ κ₁`, and
  `coordinateLimit_baseSlice_iff` returns to the forward rows.
* `centredLimitWindowCoordinate`: the window component `S` is the carrier of the flow-box chart
  `RegularChart.flowBox` over `(-3/4, -1/2)` (as in `flowOutTranslationChart`), whose metric at
  `-5/8` is the restricted slice metric (`SliceManifold.flowBoxMetric_self`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A slice convergence along `φ` restricts to one along `φ ∘ χ` (file-local copy of
`SliceConvergence.subseq`). -/
private def windowCoordSubseq {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ}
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

/-- **The coordinate limit along a subsequence of any subsequence, on a chart.** On every regular
chart of dimension `4` of the limit and every chart time `s < -1/2`, for every subsequence `κ₁`
there are a forward slice convergence onto `(c, g'_s)`, a further subsequence `ψ` and a coordinate
limit of the normalized splitting maps along `κ₁ ∘ ψ`, with orthonormal parallel gradients. -/
theorem centredLimitWindowCoordinate_chart [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit (h.limitRow Y hent) φ R C)
    (c : R.flow.RegularChart) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))]
    (s : ℝ) (hs : s ∈ c.times) (hs' : s < -1 / 2) (hcd : c.dim = 4)
    (κ₁ : ℕ → ℕ) (hκ₁ : StrictMono κ₁) :
    ∃ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ yS : Fin 2 → c.Carrier → ℝ,
        Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) (κ₁ ∘ ψ) yS ∧
        (∀ a b q, (c.metric s).inner q (gradientFun (c.metric s) (yS a) q)
          (gradientFun (c.metric s) (yS b) q) = if a = b then 1 else 0) ∧
        ∀ a q, hessTensorAt (c.metric s) (yS a) q = 0 := by
  obtain ⟨⟨Lc⟩, -⟩ := centredLimitPastSplitting'_of_kernelFloor (E := E) centredBaseKernelFloor
    hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c s hs hs' hcd
  have hden := centredBaseKernelFloor (E := E) hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    c s hs hs' Lc
  have hφκ : StrictMono (fun i => φ (κ₁ i)) := hlim.1.comp hκ₁
  obtain ⟨ψ, hψ, yS, hcl, hgr, hhe, -⟩ := limitFromStrongSplitting (E := E) (k := 2)
    (by omega) A (h.splitRow Y hent) (centredPoleCoords B y (fun i => (z i).time) p)
    h.tendsto (h.splitRow_split Y hent) (fun i => φ (κ₁ i)) hφκ (s + 1 / 2) (by linarith)
    c.dim c.Carrier (c.metric s) (by omega) (windowCoordSubseq (h.baseSlice Lc hden) hκ₁)
  have hcl' : (h.baseSlice Lc hden).CoordinateLimit
      (centredPoleCoords B y (fun i => (z i).time) p) (κ₁ ∘ ψ) yS := hcl
  exact ⟨Lc, ψ, hψ, yS, (h.coordinateLimit_baseSlice_iff Lc hden (κ₁ ∘ ψ) yS).1 hcl', hgr, hhe⟩

attribute [local instance] neZero_finrank_euclidean_four

/-- **Child 7b-1(α1), proved: `y∞` on the window component.** -/
theorem centredLimitWindowCoordinate : CentredLimitWindowCoordinateStatement.{u} E := by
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
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c₁.dim))) :=
    neZero_finrank_euclidean_four
  rw [← hmet]
  exact centredLimitWindowCoordinate_chart hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    c₁ (-5 / 8) h58 (by norm_num) rfl κ₁ hκ₁

end RicciFlow.Bamler.Structure
