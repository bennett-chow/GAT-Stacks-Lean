/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowCoordinateReachProof

/-! # Child (α1′-Gen), `y∞` on the window component with the reach, in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7131; Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence`
(Theorem 9.31(c)).

Target: `CentredLimitWindowCoordinateStatementGen' E n`
(`CentredLimitFlatTranslationSliceGenSplit.lean`, job J82). This file is the line-for-line port
of the `n = 4` proof `centredLimitWindowCoordinateReach`
(`CentredLimitWindowCoordinateReachProof.lean:77`) to `CentredSplitRowsGen`, with row times `sᵢ`
for `(zᵢ).time`, slice dimension `n` for `4` and `Fin (n - 2)` for `Fin 2`.

Ported here (proved, dimension-free): the split rows pointed at the static point `(pᵢ, sᵢ)`
(`CentredSplitRowsGen.pastSplitRow`, port of `CentredPastRows.splitRow`), their entropy and
splitting binders, the base change of a slice convergence (`pastBaseSlice`, port of
`CentredPastRows.baseSlice`) and `coordinateLimit_pastBaseSlice_iff` (port of
`CentredPastRows.coordinateLimit_baseSlice_iff`). Reused unchanged: Theorem 9.31's glued maps
(`limitRowSpacetimeWholeSequence'`, `limitRowSpacetimeGlueAlongTendsto_of_core`), the flow-box
chart (`RegularChart.flowBox`), `stSliceOfMaps`, `mem_limitRowStar_of_regularStar` and
Theorem 15.50 (`limitFromStrongSplitting`, any `k`).

**One child.** The `n = 4` proof reads the proved kernel floor `centredBaseKernelFloor`, stated
for the `n = 4` row bundle. Its dimension-`n` form is the child
`CentredBaseKernelFloorStatementGen`; `centredLimitWindowCoordinateGen'_of_children` proves the
target over it.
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

/-! ## The split rows at the static point (ports of `CentredPastRows.splitRow`, `baseSlice`) -/

namespace CentredSplitRowsGen

variable {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)} {A : ℝ}
  {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
  {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
  {δ D : ℕ → ℝ}

variable [NeZero (Module.finrank ℝ E)]

/-- The regular-slab kernel at the forward pole agrees with the supplied kernel at the pole
`(pᵢ, sᵢ)` at every earlier slab time (port of `CentredPastRows.poleSource_kernel_eq`). -/
theorem pastPoleSource_kernel_eq (h : CentredSplitRowsGen n Φ A X y s p B δ D) (i : ℕ) {t : ℝ}
    (ht : splittingStart (s i) (δ i) 1 ≤ t) (hts : t < s i) (q : (X i).data.M) :
    (h.pastPoleSource i).kernel (p i) (s i) q t = (X i).kernel (p i) (s i) q t :=
  (X i).atRegularPole_kernel_eq _ _ (h.pastStartLt i) (h.pastSlab i) (h.kernel_start i)
    (by linarith [h.pole_after i]) ht hts (by linarith) (p i) q

/-- **`𝒩_{pᵢ,sᵢ}(1) ≥ -A` for the regular-slab kernel** (port of
`CentredPastRows.splitRow_entropy`). -/
theorem pastSplitRow_entropy (h : CentredSplitRowsGen n Φ A X y s p B δ D) (i : ℕ) :
    -A ≤ pointedNashEntropy (X i).data.S.base.metric (h.pastPoleSource i).kernel
      (s i - 1) (s i) (p i) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hJ := h.pastSlab i
  have h100 := h.pastStartAdd i
  have hK : IsEvolvingHeatKernel (X i).data.S.family.metric (splittingStart (s i) (δ i) 1)
      (s i + 1 / 2) (h.pastPoleSource i).kernel := (h.pastPoleSource i).isKernel
  have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo (splittingStart (s i) (δ i) 1) (s i + 1 / 2) ⊆
      (X i).domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcar : Icc (splittingStart (s i) (δ i) 1) (s i + 1 / 2) ⊆
      (X i).domain.carrier := hJ.trans (X i).domain.regular_subset
  have hN : -A ≤ pointedNashEntropy (X i).data.S.base.metric (h.pastPoleSource i).kernel
      (splittingStart (s i) (δ i) 1) (s i) (p i) := by
    rw [pointedNashEntropy_eq_of_kernel_row_eq (X i).data.S.base.metric
      (fun q => h.pastPoleSource_kernel_eq i le_rfl (by linarith) q)]
    exact h.entropy_lower i
  have hm := pointedNashEntropy_antitoneOn_scale (X i).data.S (X i).data.isSolution hK hg
    (by linarith : s i ≤ s i + 1 / 2)
    (fun t ht => hflow ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht => hcar ⟨ht.1, by linarith [ht.2]⟩) hn (p i)
  have hmono := hm
    (show (1 : ℝ) ∈ Ioc 0 (s i - splittingStart (s i) (δ i) 1) from ⟨one_pos, by linarith⟩)
    (show s i - splittingStart (s i) (δ i) 1 ∈ Ioc 0 (s i - splittingStart (s i) (δ i) 1) from
      ⟨by linarith, le_rfl⟩)
    (by linarith)
  simp only [sub_sub_cancel] at hmono
  exact hN.trans hmono

/-- **The rows pointed at the static point `(pᵢ, sᵢ)`** (paper line 7123), tolerance `δᵢ`, on the
slab and with the kernel of `pastLimitRow` (port of `CentredPastRows.splitRow`). -/
@[reducible] def pastSplitRow (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (i : ℕ) : LimitRow.{u} E A where
  M := (X i).data.M
  D := (h.pastLimitRow Y hent i).D
  S := (h.pastLimitRow Y hent i).S
  interval := (h.pastLimitRow Y hent i).interval
  regular := (h.pastLimitRow Y hent i).regular
  flow := (h.pastLimitRow Y hent i).flow
  K := (h.pastLimitRow Y hent i).K
  kernel := (h.pastLimitRow Y hent i).kernel
  p := p i
  T := s i
  tolerance := δ i
  tolerance_mem := ⟨h.tol_pos i, by linarith [h.tol_le i]⟩
  window := Icc_subset_Icc le_rfl (by linarith)
  entropy := h.pastSplitRow_entropy i

/-- **The row splitting binder, for the split rows** (port of `CentredPastRows.splitRow_split`). -/
theorem pastSplitRow_split (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (i : ℕ) :
    IsStrongSplittingMap (h.pastSplitRow Y hent i).S.base.metric (h.pastSplitRow Y hent i).K
      (h.pastSplitRow Y hent i).T (h.pastSplitRow Y hent i).tolerance 1
      (h.pastSplitRow Y hent i).p
      (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i))) := by
  refine (h.split i).of_conjugateKernelMeasure_eq fun t ht => ?_
  have hend : splittingEnd (s i) (δ i) 1 < s i := by
    simp only [splittingEnd, one_pow, mul_one]
    linarith [h.tol_pos i]
  exact (conjugateKernelMeasure_eq_of_kernel_row_eq _
    fun q => (h.pastPoleSource_kernel_eq i ht.1 (ht.2.trans_lt hend) q).symm)

/-- **A slice convergence of the forward rows at shifted time `t` is one of the split rows at
time `t + 1/2`**, given the kernel floor at the new pole on the chart images (port of
`CentredPastRows.baseSlice`). -/
def pastBaseSlice (h : CentredSplitRowsGen n Φ A X y s p B δ D) {Y : ℝ}
    {hent : h.PastPoleEntropy Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (Lc : SliceConvergence (h.pastLimitRow Y hent) φ t g)
    (hden : ∀ K : Set N, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
        κ ≤ (h.pastPoleSource (φ i)).kernel (p (φ i)) (s (φ i)) (Lc.chart i x)
          (s (φ i) + (t + 1 / 2) + σ)) :
    SliceConvergence (h.pastSplitRow Y hent) φ (t + 1 / 2) g where
  domain := Lc.domain
  domain_open := Lc.domain_open
  exhausts := Lc.exhausts
  chart := Lc.chart
  chart_smooth := Lc.chart_smooth
  chart_injOn := Lc.chart_injOn
  metric_converges := by
    intro c hc K hKc hK q
    have ht : ∀ i, s (φ i) + (t + 1 / 2) = s (φ i) + 1 / 2 + t := fun i => by ring
    have hL := Lc.metric_converges c hc K hKc hK q
    simp only [ht]
    exact hL
  radius_lower := by
    intro K hK
    obtain ⟨r, hr, hev⟩ := Lc.radius_lower K hK
    refine ⟨r, hr, hev.mono fun i hi x hx => ?_⟩
    have ht : s (φ i) + (t + 1 / 2) = s (φ i) + 1 / 2 + t := by ring
    have hx' := hi x hx
    change ENNReal.ofReal r ≤ curvatureRadius _ _ (s (φ i) + 1 / 2 + t) at hx'
    change ENNReal.ofReal r ≤ curvatureRadius _ _ (s (φ i) + (t + 1 / 2))
    rw [ht]
    exact hx'
  density_lower := hden

/-- **Base change preserves coordinate limits** (port of
`CentredPastRows.coordinateLimit_baseSlice_iff`). -/
theorem coordinateLimit_pastBaseSlice_iff (h : CentredSplitRowsGen n Φ A X y s p B δ D)
    {Y : ℝ} {hent : h.PastPoleEntropy Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (Lc : SliceConvergence (h.pastLimitRow Y hent) φ t g)
    (hden : ∀ K : Set N, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
        κ ≤ (h.pastPoleSource (φ i)).kernel (p (φ i)) (s (φ i)) (Lc.chart i x)
          (s (φ i) + (t + 1 / 2) + σ))
    (ψ : ℕ → ℕ) (yinf : Fin (n - 2) → N → ℝ) :
    (h.pastBaseSlice Lc hden).CoordinateLimit (centredPoleCoordsGen B y s p) ψ yinf ↔
      Lc.CoordinateLimit (centredPoleCoordsGen B y s p) ψ yinf := by
  have gen : ∀ T₁ T₂ : ℕ → ℝ, T₁ = T₂ →
      (((∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yinf a)) ∧
        ∀ a, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, MapCInfConvergenceOnCompacts c.target
          (fun i x => centredPoleCoordsGen B y s p (φ (ψ i)) a (T₁ i)
            (Lc.chart (ψ i) (c.symm x)))
          (fun x => yinf a (c.symm x))) ↔
      ((∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yinf a)) ∧
        ∀ a, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, MapCInfConvergenceOnCompacts c.target
          (fun i x => centredPoleCoordsGen B y s p (φ (ψ i)) a (T₂ i)
            (Lc.chart (ψ i) (c.symm x)))
          (fun x => yinf a (c.symm x)))) := by
    rintro _ _ rfl
    exact Iff.rfl
  exact gen (fun i => s (φ (ψ i)) + (t + 1 / 2))
    (fun i => s (φ (ψ i)) + 1 / 2 + t) (funext fun i => by ring)

end CentredSplitRowsGen

/-! ## The child -/

/-- **Child (D-Gen): the conjugate-kernel floor at the static point on chart images**, in
dimension `n` (Bamler III lines 7123–7125, `SYNChangeBaseConv`; Bamler II Theorem 9.31;
Bamler I Theorems 7.1–7.4 and Proposition 9.5). Port of `CentredBaseKernelFloorStatement`
(`CentredLimitPastSplittingChildren.lean:230`), with the `n = 4` bundle
(`e`, `w`, `T₀`, `L`, `z`) replaced by `CentredSplitRowsGen n (fiberFloorGen (n - 2))` with row
times `sᵢ` (and the chart time renamed `t`). Along an `𝔽`-limit of the forward rows, for every
regular chart `c`, chart time `t < -1/2` and slice convergence `Lc` of the forward rows onto
`(c.Carrier, c.metric t)`: on chart images of a compact set, over a short window around the
row time `sᵢ + 1/2 + t`, the conjugate heat kernel based at `(pᵢ, sᵢ)` is bounded below.

*Why true.* As at `n = 4`: `Lc.density_lower` and `Lc.radius_lower` give a kernel floor and a
curvature-radius floor at the chart images for the pole `(pᵢ, sᵢ + 1/2)`; the Gaussian upper
bound and Proposition 9.5 (with `r_Rm(pᵢ, sᵢ) ≥ 1`) put the `H_n`-centres of the two poles a
bounded distance apart, and the local kernel lower bound gives the floor. Only constants depend
on `n = dim E`; neither the splitting maps nor the fiber floor are read. *Paper check.*
`n = 2, 3`: the same argument (no `Fin (n - 2)` object enters the conclusion).
*`n = 4` counterpart:* PROVED, `centredBaseKernelFloor` (`CentredLimitCentreChartClosed.lean:32`)
`= centredBaseKernelFloor_of_centreChart centredLimitCentreChart`
(`CentredBaseKernelFloorCentreChart.lean:30`, over `centredBaseKernelFloor_of_open`,
`CentredBaseKernelFloorAssembled.lean:44`, and the centre chart tree). *Size.* Port of that
tree, beyond 400 lines; split next along `centredBaseKernelFloor_of_open`. -/
def CentredBaseKernelFloorStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 →
    ∀ Lc : SliceConvergence (h.pastLimitRow Y hent) φ t (c.metric t),
    ∀ K : Set c.Carrier, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
        κ ≤ (h.pastPoleSource (φ i)).kernel (p (φ i)) (s (φ i)) (Lc.chart i x)
          (s (φ i) + (t + 1 / 2) + σ)

/-! ## The closure -/

/-- A slice convergence along `φ` restricts to one along `φ ∘ χ` (file-local copy of
`SliceConvergence.subseq`). -/
private def reachCoordSubseqGen {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ}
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

/-- **Child (α1′-Gen) over the kernel floor (D-Gen).** Port of `centredLimitWindowCoordinateReach`
(`CentredLimitWindowCoordinateReachProof.lean:77`). -/
theorem centredLimitWindowCoordinateGen'_of_children {n : ℕ}
    (hD : CentredBaseKernelFloorStatementGen.{u} E n) :
    CentredLimitWindowCoordinateStatementGen'.{u} E n := by
  intro _ hdim hn _ A X y s p B δ D h Y hent φ R C hlim x₀ κ₁ hκ₁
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
  set S := windowSliceComponentGen R.flow x₀ with hSdef
  have hsurv : ∀ x ∈ S, Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆
      (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes (x : R.flow.regularPart) := by
    intro x hx r hr
    obtain ⟨c', b, h₁, hc'J, hb⟩ := windowSliceComponentGen_subset R.flow x₀ hx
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
  have hmet : SliceManifold.flowBoxMetric hI hIn hcompat S (-5 / 8) =
      windowSliceMetricGen R.flow x₀ :=
    SliceManifold.flowBoxMetric_self hI hIn hcompat S
  let c₁ := RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJ hsurv
  have hc₁d : c₁.dim = n := rfl
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c₁.dim))) :=
    ‹NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))›
  have hself : ∀ x : S, c₁.toSpaceTime (x, ⟨-5 / 8, h58⟩) =
      (((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime) :=
    RegularChart.toSpaceTime_flowBox_self hI hIn hcompat S ordConnected_Ioo hJI hJ hsurv h58
  -- the glued maps of Theorem 9.31 along the whole sequence, on the window `(-1, 0)`
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hIw := hS.ordConnected_times
  have hInw := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcw := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.pastLimitRow Y hent) htol φ R C
    hlim (-1) N hlt hS hIw hInw hcw fun σ hσ => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.pastLimitRow Y hent) htol φ R C hlim (-1) N hlt
        hS hIw hInw hcw σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  -- the slice `c₁(·, -5/8)` lies in `ℛ*`
  have hstar : ∀ q : c₁.Carrier, c₁.toSpaceTime (q, ⟨-5 / 8, h58⟩) ∈
      limitRowStar (h.pastLimitRow Y hent) φ R C N (-1) hIw hInw hcw := by
    intro q
    rw [hself q]
    refine mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hIw hInw hcw
      (((show S from q) : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart).2 ?_
    rw [SliceManifold.time_val]
    norm_num
  let Lc : SliceConvergence (h.pastLimitRow Y hent) φ (-5 / 8) (c₁.metric (-5 / 8)) :=
    stSliceOfMaps Dg.toLimitRowSpacetimeMapsAlong' c₁ (-5 / 8) ⟨-5 / 8, h58⟩ rfl hstar
  -- the coordinate limit along a subsequence of `κ₁`
  have hden := hD hdim hn A X y s p B δ D h Y hent φ R C hlim c₁ (-5 / 8) h58 (by norm_num) Lc
  have hφκ : StrictMono (fun i => φ (κ₁ i)) := hlim.1.comp hκ₁
  obtain ⟨ψ, hψ, yS, hcl, hgr, hhe, -⟩ := limitFromStrongSplitting (E := E) (k := n - 2)
    (by omega) A (h.pastSplitRow Y hent) (centredPoleCoordsGen B y s p)
    h.tol_tendsto (h.pastSplitRow_split Y hent) (fun i => φ (κ₁ i)) hφκ (-5 / 8 + 1 / 2)
    (by norm_num) c₁.dim c₁.Carrier (c₁.metric (-5 / 8)) (by omega)
    (reachCoordSubseqGen (h.pastBaseSlice Lc hden) hκ₁)
  have hcl' : (h.pastBaseSlice Lc hden).CoordinateLimit (centredPoleCoordsGen B y s p)
      (κ₁ ∘ ψ) yS := hcl
  rw [← hmet]
  refine ⟨Lc, fun x => ?_, ψ, hψ, yS,
    (h.coordinateLimit_pastBaseSlice_iff Lc hden (κ₁ ∘ ψ) yS).1 hcl', hgr, hhe⟩
  -- the reach: `Dg.point_tendsto` at the constant time `-5/8`, passed to `κ₁`
  have hpt := Dg.point_tendsto _ (hstar x) (fun _ => -5 / 8) tendsto_const_nhds fun k => by
    refine ⟨?_, by norm_num⟩
    rw [h.pastLimitRow_shiftStart]
    have := h.pastInvGe (φ (id k))
    linarith
  have h2 := hpt.comp' hκ₁
  rw [← hself x]
  exact h2

end RicciFlow.Bamler.Structure
