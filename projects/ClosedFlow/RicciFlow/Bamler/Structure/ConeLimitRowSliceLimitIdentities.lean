/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowSliceCoordinateBounds
import RicciFlow.Bamler.Structure.ConeLimitRadialDefects

/-! # The row-slice limit identities, over the core and two window children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (line 5742), first paragraph. The frozen child
`RowSliceCoordinateLimitIdentitiesStatement` of `ConeLimitRowSliceSplitting.lean` assumes
`C^∞` convergence of the splitting coordinates at the slice `σ = 0` only. Its identities
are not slice-local: the Hessian of a limit coordinate is controlled by the row Hessian
energy `∫∫ |∇²y|² dν dt`, a time integral over the splitting band. The window is
re-derived here.

* `RowSliceWindow`: a time window `(-η, η) × U` around a compact chart set, along a
  further subsequence, carrying `C^∞` convergence of the row coordinates `y_i(t_i + σ)`
  to smooth limits `Y(σ)`, the parabolic convergence of the metrics, and a uniform
  positive floor of the pulled back kernel densities.
* `exists_rowSliceWindow` (proved, over Lane A's two core statements
  `ParabolicInteriorChartBoundStatement` and
  `ParabolicInteriorChartBoundConjugateStatement`): every compact chart set has such a
  window. The glue is `RowSlicePresentation.kernel_window_floor`,
  `RowSlicePresentation.chartMetric_window` and `SplitStaticRows.setLIntegral_sq_le`, as
  in `rowSliceCoordinateBounds_of_core`; Arzelà–Ascoli is
  `exists_common_smooth_limits_of_bounds`.
* `RowSliceWindow.coordinate_zero_eq`: at `σ = 0` the window limits are the given slice
  limits (uniqueness of pointwise limits along the further subsequence).

Two named window children remain:

* `RowSliceWindowHessianStatement`: on every window, `∇²Y(σ) = 0`.
* `RowSliceWindowGramStatement`: on every window, `⟨∇Y_a(σ), ∇Y_b(σ)⟩ = δ_ab`.

Both are row bounds passed to the limit through the window. The row Hessian energy
`∫_{band(ε)} ∫ |∇²y_a|² dν dt ≤ 2δ/ε` is `IsStrongSplittingMap.hessian_energy_le_on_epsilon_band`.
The row Gram defect `∫ |⟨∇y_a, ∇y_b⟩ - δ_ab| dν_s ≤ ε` at every time `s` of the band
is `IsStrongSplittingMap.gram_l1_small`. With `ε = 2/5` the band
`[T - 5/2, T - 2/5]` contains the window. The kernel floor turns the conjugate measure
into volume on chart images. The pulled back integrands converge uniformly on compacta,
being polynomial in finitely many derivatives of the converging metrics and coordinates.
So the limit integrals of the continuous nonnegative defects vanish, and the defects
vanish pointwise. No Bochner step is needed: the row Hessian energy is integrated
directly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ## Windows of convergence -/

/-- A time window of smooth convergence of the splitting coordinates around a compact set
`K` of a chart `c` of a row-slice presentation, along a further subsequence: row metrics
and splitting coordinates at the times `t i + σ`, pulled back by the presentation charts,
with a uniform positive floor of the pulled back kernel densities. -/
structure RowSliceWindow {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {t : ℕ → ℝ}
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (P : RowSlicePresentation X t)
    (c : OpenPartialHomeomorph P.Limit E4) (K : Set E4) where
  /-- The further subsequence (of `P.subsequence`). -/
  subsequence : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono subsequence
  /-- The half width `η` of the time window. -/
  width : ℝ
  /-- The window is nondegenerate. -/
  width_pos : 0 < width
  /-- The window stays inside the splitting band. -/
  width_le : width ≤ 1 / 2
  /-- The open chart neighbourhood `U` of `K`. -/
  nbhd : Set E4
  /-- The neighbourhood is open. -/
  nbhd_open : IsOpen nbhd
  /-- It contains `K`. -/
  subset_nbhd : K ⊆ nbhd
  /-- It lies in the chart target. -/
  nbhd_subset : nbhd ⊆ c.target
  /-- The kernel floor `c₀`. -/
  floor : ℝ
  /-- The floor is positive. -/
  floor_pos : 0 < floor
  /-- The pulled back kernel densities are eventually at least `c₀` on the window. -/
  floor_le : ∀ᶠ i in atTop, ∀ σ ∈ Icc (-width) width, ∀ z ∈ nbhd,
    floor ≤ rowSliceKernelSeq P c (subsequence i) (σ, z)
  /-- The limit coordinates `Y(σ)`. -/
  coordinate : Fin k → ℝ → P.Limit → ℝ
  /-- Joint smoothness of the limit coordinates in the chart. -/
  coordinate_smooth : ∀ a, ContDiffOn ℝ ∞
    (fun p : ℝ × E4 => coordinate a p.1 (c.symm p.2)) (Ioo (-width) width ×ˢ nbhd)
  /-- The pulled back row metrics converge to the static limit metric on the window. -/
  metric_converges : ∀ K' ⊆ nbhd, IsCompact K' → ∀ p : ℕ,
    MapCPConvergenceOn
      (Icc (-width) width ×ˢ (K' ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
      (fun i => rowMetricCoord (X (P.subsequence (subsequence i))).data.S.base.metric
        (t (P.subsequence (subsequence i))) (P.chart (subsequence i)) c)
      (limitMetricCoord P.metric c)
  /-- Smooth convergence of the splitting coordinates on the window. -/
  coordinate_converges : ∀ a : Fin k, MapCInfConvergenceOnCompacts
    (Ioo (-width) width ×ˢ nbhd)
    (fun i (p : ℝ × E4) =>
      y (P.subsequence (subsequence i)) a (t (P.subsequence (subsequence i)) + p.1)
        (P.chart (subsequence i) (c.symm p.2)))
    (fun p => coordinate a p.1 (c.symm p.2))

/-! ## The two window children -/

/-- **Child (Hessian on a window).** On every window of convergence the limit coordinates
have vanishing Hessian. (The row Hessian energy over the band `[T - 5/2, T - 2/5]`, which
contains the window, is at most `5δ_i → 0` by
`IsStrongSplittingMap.hessian_energy_le_on_epsilon_band` with `ε = 2/5`; on chart images
the kernel floor bounds it below by `c₀ ∫∫ |∇²y_i|² dvol`; the pulled back integrands
converge uniformly on compacta to `|∇²Y(σ)|²`, so the limit integral over every compact
box vanishes, and the continuous nonnegative integrand vanishes.) -/
def RowSliceWindowHessianStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (P : RowSlicePresentation X t) (c : OpenPartialHomeomorph P.Limit E4),
    c ∈ atlas E4 P.Limit →
  ∀ (K : Set E4) (R : RowSliceWindow y P c K),
  ∀ a : Fin k, ∀ σ ∈ Ioo (-R.width) R.width, ∀ z ∈ R.nbhd,
    hessTensorAt P.metric (R.coordinate a σ) (c.symm z) = 0

/-- **Child (Gram identity on a window).** On every window of convergence the gradients of
the limit coordinates are orthonormal. (At every time `s` of the band `[T - 5/2, T - 2/5]`
the row Gram defect `∫ |⟨∇y_a, ∇y_b⟩ - δ_ab| dν_s` is at most `ε` once `δ_i ≤ ε²/9`, by
`IsStrongSplittingMap.gram_l1_small`; the kernel floor bounds it below by the volume
integral over chart images, and the pulled back integrands converge uniformly on compacta
to the limit defect, which is continuous and nonnegative, hence zero.) -/
def RowSliceWindowGramStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (P : RowSlicePresentation X t) (c : OpenPartialHomeomorph P.Limit E4),
    c ∈ atlas E4 P.Limit →
  ∀ (K : Set E4) (R : RowSliceWindow y P c K),
  ∀ a b : Fin k, ∀ σ ∈ Ioo (-R.width) R.width, ∀ z ∈ R.nbhd,
    P.metric.inner (c.symm z) (gradientFun P.metric (R.coordinate a σ) (c.symm z))
      (gradientFun P.metric (R.coordinate b σ) (c.symm z)) = if a = b then 1 else 0

/-! ## Existence of windows -/

section Rows

variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- **Windows exist, over the two core statements.** Around every compact set of every
chart of a row-slice presentation there is a window of convergence. -/
theorem exists_rowSliceWindow
    (hcore : ParabolicInteriorChartBoundStatement.{u} E)
    (hconj : ParabolicInteriorChartBoundConjugateStatement.{u} E)
    (hdim : Module.finrank ℝ E = 4) (hrows : SplitStaticRows k A X δ y)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (P : RowSlicePresentation X t)
    {c : OpenPartialHomeomorph P.Limit E4} (hc : c ∈ atlas E4 P.Limit) {K : Set E4}
    (hK : IsCompact K) (hKc : K ⊆ c.target) : Nonempty (RowSliceWindow y P c K) := by
  obtain ⟨U, hUo, hKU, hUc, hUcpt⟩ :=
    exists_open_between_and_isCompact_closure hK c.open_target hKc
  have hUt : U ⊆ c.target := subset_closure.trans hUc
  obtain ⟨ηd, c₀, hηd, -, hc₀, -, hlow⟩ :=
    P.kernel_window_floor hconj hdim hrows hage hc hUcpt hUc
  obtain ⟨η₀, hη₀, hη₀h, hmetw⟩ := P.chartMetric_window hrows hage hc hUo hUcpt hUc
  obtain ⟨η₁, hη₁, hmet⟩ := P.metric_converges c hc (closure U) hUc hUcpt
  let η := min (min ηd η₀) η₁
  have hη : 0 < η := lt_min (lt_min hηd hη₀) hη₁
  have hηd' : η ≤ ηd := (min_le_left _ _).trans (min_le_left _ _)
  have hη₀' : η ≤ η₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hη₁' : η ≤ η₁ := min_le_right _ _
  have hηh : η ≤ 1 / 2 := hη₀'.trans hη₀h
  obtain ⟨hsm, hell⟩ := hmetw η hη hη₀'
  have hchart := P.eventually_chart_comp_symm (E := E) hc hUcpt hUc
  have hδ : ∀ᶠ i in atTop, δ (P.subsequence i) ≤ 1 / 18 :=
    (hrows.tolerance_tendsto.comp P.strictMono.tendsto_atTop).eventually
      (ge_mem_nhds (by norm_num))
  let W : Set (ℝ × E4) := Ioo (-η) η ×ˢ U
  have hW : IsOpen W := isOpen_Ioo.prod hUo
  let F : Fin k → ℕ → ℝ × E4 → ℝ := fun a i p =>
    y (P.subsequence i) a (t (P.subsequence i) + p.1) (P.chart i (c.symm p.2))
  have hFb (a : Fin k) : EventuallySmoothBoundedOn W (F a) := by
    have hres := hcore (fun i => (X (P.subsequence i)).data.M)
      (fun i => (X (P.subsequence i)).data.S.base.metric) (fun i => t (P.subsequence i)) η
      (fun i => y (P.subsequence i) a) 4 (fun i => P.chart i ∘ c.symm) U hdim.symm hUo hη
      (hchart.mono fun i hi => hi.2.2.2 U subset_closure hUo)
      (fun K hKU hK => (P.eventually_chart_comp_symm (E := E) hc hK
        (hKU.trans (subset_closure.trans hUc))).mono fun i hi => hi.2.1)
      hsm hell
      (Eventually.of_forall fun i => hrows.coordinate_heat_window hage (P.subsequence i) a hηh)
      (fun K hKU hK => ⟨c₀⁻¹ * 12, by
        filter_upwards [hlow, hδ, hchart] with i hi hiδ hic σ hσ
        obtain ⟨-, -, -, h4, h5⟩ := hrows.time_bounds hage (P.subsequence i)
        have hcont : ContinuousOn (P.chart i ∘ c.symm) K :=
          (hic.2.2.2 U subset_closure hUo).continuousOn.mono hKU
        have hA : MeasurableSet ((P.chart i ∘ c.symm) '' K) :=
          (hK.image_of_continuousOn hcont).isClosed.measurableSet
        exact hrows.setLIntegral_sq_le hage (P.subsequence i) a hiδ
          ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hA hc₀ (by
            rintro _ ⟨z, hz, rfl⟩
            exact hi σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ z
              (subset_closure (hKU hz)))⟩)
    exact ⟨hres.1, hres.2⟩
  obtain ⟨φ, hφ, g, hg⟩ := exists_common_smooth_limits_of_bounds hW F
    (fun a => (hFb a).1) (fun a => (hFb a).2)
  let Y : Fin k → ℝ → P.Limit → ℝ := fun a σ x => g a (σ, c x)
  have heqY (a : Fin k) : EqOn (fun p : ℝ × E4 => Y a p.1 (c.symm p.2)) (g a) W := by
    rintro ⟨σ, z⟩ ⟨-, hz⟩
    simp only [Y, c.right_inv (hUt hz)]
  refine ⟨{
    subsequence := φ
    strictMono := hφ
    width := η
    width_pos := hη
    width_le := hηh
    nbhd := U
    nbhd_open := hUo
    subset_nbhd := hKU
    nbhd_subset := hUt
    floor := c₀
    floor_pos := hc₀
    floor_le := (hφ.tendsto_atTop.eventually hlow).mono fun i hi σ hσ z hz =>
      hi σ (Icc_subset_Icc (neg_le_neg hηd') hηd' hσ) z (subset_closure hz)
    coordinate := Y
    coordinate_smooth := fun a => (hg a).1.congr (heqY a)
    metric_converges := fun K' hK'U _ p => ((hmet p).mono_set (prod_mono
      (Icc_subset_Icc (neg_le_neg hη₁') hη₁') (prod_mono (hK'U.trans subset_closure)
        Subset.rfl))).comp_subseq hφ
    coordinate_converges := fun a =>
      mapCInfConvergenceOnCompacts_congr_limit hW (hg a).2 (heqY a) }⟩

end Rows

/-- At `σ = 0` the window limits are the given slice limits. -/
theorem RowSliceWindow.coordinate_zero_eq {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {t : ℕ → ℝ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {P : RowSlicePresentation X t}
    {c : OpenPartialHomeomorph P.Limit E4} (hc : c ∈ atlas E4 P.Limit) {K : Set E4}
    (R : RowSliceWindow y P c K) (coordinate : Fin k → P.Limit → ℝ)
    (hconv : ∀ a : Fin k, ∀ c ∈ atlas E4 P.Limit,
      MapCInfConvergenceOnCompacts c.target
        (fun i z => y (P.subsequence i) a (t (P.subsequence i)) (P.chart i (c.symm z)))
        (fun z => coordinate a (c.symm z)))
    (a : Fin k) {z : E4} (hz : z ∈ R.nbhd) :
    R.coordinate a 0 (c.symm z) = coordinate a (c.symm z) := by
  have h0 : ((0 : ℝ), z) ∈ Ioo (-R.width) R.width ×ˢ R.nbhd :=
    ⟨⟨neg_lt_zero.mpr R.width_pos, R.width_pos⟩, hz⟩
  have h1 := tendsto_of_mapCInfConvergenceOnCompacts (R.coordinate_converges a) h0
  have h2 := (tendsto_of_mapCInfConvergenceOnCompacts (hconv a c hc)
    (R.nbhd_subset hz)).comp R.strictMono.tendsto_atTop
  refine tendsto_nhds_unique h1 ?_
  simpa only [add_zero, Function.comp_def] using h2

/-- Near a point of the window the limit coordinate at `σ = 0` agrees with the given
slice limit. -/
theorem RowSliceWindow.coordinate_zero_eventuallyEq {k : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {t : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {P : RowSlicePresentation X t}
    {c : OpenPartialHomeomorph P.Limit E4} (hc : c ∈ atlas E4 P.Limit) {K : Set E4}
    (R : RowSliceWindow y P c K) (coordinate : Fin k → P.Limit → ℝ)
    (hconv : ∀ a : Fin k, ∀ c ∈ atlas E4 P.Limit,
      MapCInfConvergenceOnCompacts c.target
        (fun i z => y (P.subsequence i) a (t (P.subsequence i)) (P.chart i (c.symm z)))
        (fun z => coordinate a (c.symm z)))
    (a : Fin k) {x : P.Limit} (hx : x ∈ c.source) (hxU : c x ∈ R.nbhd) :
    R.coordinate a 0 =ᶠ[𝓝 x] coordinate a := by
  have hO : IsOpen (c.source ∩ c ⁻¹' R.nbhd) :=
    c.continuousOn.isOpen_inter_preimage c.open_source R.nbhd_open
  filter_upwards [hO.mem_nhds ⟨hx, hxU⟩] with x' hx'
  have h := R.coordinate_zero_eq hc coordinate hconv a hx'.2
  rwa [c.left_inv hx'.1] at h

/-! ## Assembly -/

/-- **`RowSliceCoordinateLimitIdentitiesStatement`**, closed over Lane A's two core
statements and the two window children. -/
theorem rowSliceCoordinateLimitIdentities_of_children {k : ℕ}
    (hcore : ParabolicInteriorChartBoundStatement.{u} E)
    (hconj : ParabolicInteriorChartBoundConjugateStatement.{u} E)
    (hH : RowSliceWindowHessianStatement.{u} E k)
    (hG : RowSliceWindowGramStatement.{u} E k) :
    RowSliceCoordinateLimitIdentitiesStatement.{u} E k := by
  intro hdim A X δ y hrows htime t hage P coordinate _ hconv x a b
  let c := chartAt E4 x
  have hc : c ∈ atlas E4 P.Limit := chart_mem_atlas _ x
  have hxs : x ∈ c.source := mem_chart_source _ x
  have hx : c x ∈ c.target := c.map_source hxs
  obtain ⟨R⟩ := exists_rowSliceWindow hcore hconj hdim hrows hage P hc isCompact_singleton
    (singleton_subset_iff.mpr hx)
  have hz : c x ∈ R.nbhd := R.subset_nbhd rfl
  have h0 : (0 : ℝ) ∈ Ioo (-R.width) R.width := ⟨neg_lt_zero.mpr R.width_pos, R.width_pos⟩
  have hea := R.coordinate_zero_eventuallyEq hc coordinate hconv a hxs hz
  have heb := R.coordinate_zero_eventuallyEq hc coordinate hconv b hxs hz
  have hHa := hH hdim A X δ y hrows htime t hage P c hc {c x} R a 0 h0 (c x) hz
  have hGab := hG hdim A X δ y hrows htime t hage P c hc {c x} R a b 0 h0 (c x) hz
  rw [c.left_inv hxs] at hHa hGab
  rw [hessTensorAt_congr_of_eventuallyEq P.metric hea] at hHa
  rw [← gradFun_eq_gradientFun, ← gradFun_eq_gradientFun,
    gradFun_congr_of_eventuallyEq P.metric hea, gradFun_congr_of_eventuallyEq P.metric heb,
    gradFun_eq_gradientFun, gradFun_eq_gradientFun] at hGab
  exact ⟨hHa, hGab⟩

end RicciFlow.Bamler.Structure
