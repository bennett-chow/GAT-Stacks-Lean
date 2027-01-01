/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabFinalWindowProof
import RicciFlow.Bamler.Structure.HLimGenForwardFlatCharts

/-! # Child 4a of (3A): pseudolocality up to the final time

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7294 (pseudolocality near the final time).

`ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_gen` needs the rows regular on
`[s - 2, s + 2]`; the rows of child 4 are regular only up to their final times `Tᵢ`. The
variant `ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_end` (proved here) needs
only `[s, s + (e r)²]` regular: the regular set is open, so the shifted flow is a Ricci flow on
the open preimage of the regular set, hence on the closed window, which is all that
`closed_pseudolocality` reads.

Child 4a (`WeakBckwdsDevFinalWindowCurvBoundStatement`) is then closed over one child posed in
its context:

* **Child 4a-IG** `WeakBckwdsDevFinalWindowInitialGeometryStatement`: for every `δ > 0` there
  is `r₀ > 0` such that for every `r ∈ (0, r₀]` and every past slice `Tᵢ + t₂`,
  `t₂ ∈ (-1, 0)`, eventually the time-`(Tᵢ + t₂)` balls of radius `r` about the chart images
  of `closure V` are `δ`-almost Euclidean with scalar curvature `≥ -1/r²`.

`weakBckwdsDevFinalWindowCurvBound_of_initialGeometry` takes the base slice `Tᵢ - (e r)²`,
`r = min r₀ (1/2)`, and the window `[Tᵢ - (e r)² / 2, Tᵢ]` with `C = 3 / (e r)²`.
`weakBckwdsDevForwardSlabFinalWindow_of_shi_initialGeometry` closes child 4 over 4a-IG and
child 4b (`WeakBckwdsDevFinalWindowShiStatement`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Pseudolocality up to a regular final time -/

/-- **Perelman's pseudolocality on a closed row, up to a regular end time.** The universal
constants `δ`, `e` (from `closed_pseudolocality`, coefficient `a`) come first; then for every
row, base slice `s` and radius `r > 0` with `[s, s + (e r)²]` regular, almost-Euclidean
initial geometry of radius `r` at `y` gives `|Rm|(y, s + t) ≤ a / t + 1 / (e r)²` for
`t ∈ (0, (e r)²]`. Unlike `centre_curvature_le_of_initialGeometry_gen`, no regularity after
`s + (e r)²` is used. -/
theorem ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_end {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (s r : ℝ),
      0 < r → Icc s (s + (e * r) ^ 2) ⊆ X.domain.regular → ∀ y : X.data.M,
      RicciFlow.Pseudolocality.InitialGeometry (modelChangedMetric (X.data.S.base.metric s))
        (y : ModelChanged E X.data.M) r δ →
      ∀ t ∈ Ioc (0 : ℝ) ((e * r) ^ 2),
        RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (s + t)) y ≤
          a / t + 1 / (e * r) ^ 2 := by
  obtain ⟨δ, e, hδ, -, he, he1, hP⟩ :=
    RicciFlow.Pseudolocality.closed_pseudolocality.{u} (Module.finrank ℝ E) (by omega) a ha
  refine ⟨δ, hδ, e, he, he1, fun X s r hr hwin y hinit t ht => ?_⟩
  have hS' := isSolutionOn_timeShift X.data.isSolution s
  have hJo : IsOpen ((fun σ : ℝ => σ + s) ⁻¹' X.domain.regular) :=
    X.domain.regular_isOpen.preimage (continuous_id.add continuous_const)
  have hflowE : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun σ => X.data.S.base.metric (σ + s)) ((fun σ : ℝ => σ + s) ⁻¹' X.domain.regular) :=
    isRicciFlowOn_of_isOpen_subset_regular hS' hJo (fun σ hσ => hσ)
  have hpos : 0 < (e * r) ^ 2 := by positivity
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun σ => modelChangedMetric (X.data.S.base.metric (σ + s))) (Icc 0 ((e * r) ^ 2)) :=
    isRicciFlowOn_modelChanged hpos
      (hflowE.mono (fun σ hσ => hwin ⟨by linarith [hσ.1], by linarith [hσ.2]⟩))
  have hinit' : RicciFlow.Pseudolocality.InitialGeometry
      ((fun σ => modelChangedMetric (X.data.S.base.metric (σ + s))) 0)
      (y : ModelChanged E X.data.M) r δ := by
    simpa only [zero_add] using hinit
  have hEst := hP (ModelChanged E X.data.M)
    (fun σ => modelChangedMetric (X.data.S.base.metric (σ + s))) y r e hr he le_rfl
    hflowR hinit'
  have hy : (y : ModelChanged E X.data.M) ∈ riemannianBallOf
      (modelChangedMetric (X.data.S.base.metric (t + s))) y (e * r) :=
    lt_of_eq_of_lt (riemannianEDistOf_self _ _) (ENNReal.ofReal_pos.mpr (mul_pos he hr))
  have hbound := hEst t ht y hy
  have hcn := curvatureNorm_modelChanged (X.data.S.base.metric (t + s))
    (y : ModelChanged E X.data.M)
  rw [add_comm s t, ← hcn]
  exact hbound

/-! ## The child -/

variable (E) in
/-- **Child 4a-IG: almost-Euclidean balls on the past slices** (Bamler III, line 7294; the
argument of `ChartsInitialGeometryStatementGen`). In the context of child 4a, for every
`δ > 0` there is `r₀ > 0` such that for every `r ∈ (0, r₀]` and `t₂ ∈ (-1, 0)`, eventually the
time-`(Tᵢ + t₂)` ball of radius `r` about `chart w`, `w ∈ closure V`, has scalar curvature
`≥ -1/r²` and is `δ`-almost Euclidean.

*Why true (route).* `closure V` is compact in the open sector, which is flat (the cone over a
link of sectional curvature one, times `ℝⁿ⁻²`), so there is `ρ > 0` with every limit ball of
radius `3ρ` about a point of `closure V` isometric to a Euclidean ball and contained in an
admissible `V'`; take `r₀ = ρ`. The charts converge at the slices `tᵢ` (`metric_converges`),
and the past smallness over `V'` on `[tᵢ, Tᵢ + t₂]` (curvature, hence Ricci, small) keeps the
pulled-back metrics `(1 + o(1))`-close to the flat one at `Tᵢ + t₂`; so the row ball of radius
`r` about `chart w` lies in the chart image of the `3r`-ball and, by the controlled-chart
transfer of the Euclidean isoperimetric inequality (`exists_isoperimetric_chart_error`), is
`δ`-almost Euclidean; its scalar curvature is `o(1) ≥ -1/r²`.

*Refute verdict.* Static flat rows: exact Euclidean balls for `r` below the injectivity radius
of the sector region. `V` near the axis: `r₀` depends on `V` (it comes after `V`). The slices
`Tᵢ + t₂` lie in `[tᵢ, Tᵢ)` (`tᵢ ≤ Tᵢ - 1`), where the past smallness applies; the final time
`Tᵢ` itself is not used. -/
def WeakBckwdsDevFinalWindowInitialGeometryStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R) →
  ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
  x₀ ∈ L.sector θ₀ → Tendsto z atTop (𝓝 x₀) →
  (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧ L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
  (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η) →
  ∀ V : Set L.Limit, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
    closure V ⊆ L.sector θ₀ →
  (∀ V' : Set L.Limit, IsOpen V' → IsPreconnected V' → x₀ ∈ V' → IsCompact (closure V') →
    closure V' ⊆ L.sector θ₀ → ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 → ∀ η : ℝ, 0 < η →
    ∀ᶠ j in atTop, ∀ w ∈ closure V', w ∈ L.domain (ξ j) ∧
      ∀ s ∈ Icc (t (L.subsequence (ξ j))) ((X (L.subsequence (ξ j))).time + t₂),
        weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ η) →
  ∀ δ : ℝ, 0 < δ → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioc (0 : ℝ) r₀, ∀ t₂ ∈ Ioo (-1 : ℝ) 0,
    ∀ᶠ j in atTop, ∀ w ∈ closure V,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric ((X (L.subsequence (ξ j))).data.S.base.metric
          ((X (L.subsequence (ξ j))).time + t₂)))
        (L.chart (ξ j) w : ModelChanged E (X (L.subsequence (ξ j))).data.M) r δ

/-! ## Child 4a over child 4a-IG -/

/-- **Child 4a (`WeakBckwdsDevFinalWindowCurvBoundStatement`) over child 4a-IG.**
Pseudolocality up to the final time (`centre_curvature_le_of_initialGeometry_end`, `a = 1`)
at the base slice `Tᵢ - (e r)²`, `r = min r₀ (1/2)`: on `[Tᵢ - (e r)² / 2, Tᵢ]`,
`|Rm| ≤ 2 / (e r)² + 1 / (e r)²`. The rows are regular on `[Tᵢ - (e r)², Tᵢ]` once
`Dᵢ ≥ 1`. -/
theorem weakBckwdsDevFinalWindowCurvBound_of_initialGeometry
    (hIG : WeakBckwdsDevFinalWindowInitialGeometryStatement.{u} E) :
    WeakBckwdsDevFinalWindowCurvBoundStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L R x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub hpast
  obtain ⟨δ, hδ, e, he, he1, hrow⟩ :=
    ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_end (E := E) hdim h2n
      (a := 1) one_pos
  obtain ⟨r₀, hr₀, hIGr⟩ := hIG n hdim h2n Y X D ε y U ψ h t ht L R x' hdist ξ hξ θ₀ x₀ z
    hsec hz hch hcurv V hVo hVc hx₀ hcl hsub hpast δ hδ
  have hr : 0 < min r₀ (1 / 2) := lt_min hr₀ (by norm_num)
  have hr2 : min r₀ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have her0 : 0 < e * min r₀ (1 / 2) := mul_pos he hr
  have her : e * min r₀ (1 / 2) ≤ 1 / 2 := by nlinarith
  have hτ : 0 < (e * min r₀ (1 / 2)) ^ 2 := by positivity
  have hτ1 : (e * min r₀ (1 / 2)) ^ 2 ≤ 1 / 4 := by nlinarith
  have hDt : Tendsto (fun j => D (L.subsequence (ξ j))) atTop atTop :=
    h.window_tendsto.comp (L.strictMono.comp hξ).tendsto_atTop
  refine ⟨(e * min r₀ (1 / 2)) ^ 2 / 2, ⟨by positivity, by linarith⟩,
    3 / (e * min r₀ (1 / 2)) ^ 2, ?_⟩
  filter_upwards [hIGr (min r₀ (1 / 2)) ⟨hr, min_le_left _ _⟩ (-(e * min r₀ (1 / 2)) ^ 2)
    ⟨by linarith, by linarith⟩, hDt.eventually_ge_atTop 1] with j hj hDj w hw s hs
  have hreg : Icc ((X (L.subsequence (ξ j))).time + -(e * min r₀ (1 / 2)) ^ 2)
      ((X (L.subsequence (ξ j))).time + -(e * min r₀ (1 / 2)) ^ 2 +
        (e * min r₀ (1 / 2)) ^ 2) ⊆ (X (L.subsequence (ξ j))).domain.regular := by
    refine (Icc_subset_Icc ?_ ?_).trans (h.regular (L.subsequence (ξ j)))
    · linarith [h.kernel_start (L.subsequence (ξ j))]
    · linarith
  have hb := hrow (X (L.subsequence (ξ j)))
    ((X (L.subsequence (ξ j))).time + -(e * min r₀ (1 / 2)) ^ 2) (min r₀ (1 / 2)) hr hreg
    (L.chart (ξ j) w) (hj w hw)
    (s - ((X (L.subsequence (ξ j))).time + -(e * min r₀ (1 / 2)) ^ 2))
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [show (X (L.subsequence (ξ j))).time + -(e * min r₀ (1 / 2)) ^ 2 +
      (s - ((X (L.subsequence (ξ j))).time + -(e * min r₀ (1 / 2)) ^ 2)) = s by ring] at hb
  have hinv : 1 / (s - ((X (L.subsequence (ξ j))).time + -(e * min r₀ (1 / 2)) ^ 2)) ≤
      1 / ((e * min r₀ (1 / 2)) ^ 2 / 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [hs.1])
  have h2 : 1 / ((e * min r₀ (1 / 2)) ^ 2 / 2) + 1 / (e * min r₀ (1 / 2)) ^ 2 =
      3 / (e * min r₀ (1 / 2)) ^ 2 := by
    field_simp
    norm_num
  have hcn : weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) =
      RicciFlow.Pseudolocality.curvatureNorm ((X (L.subsequence (ξ j))).data.S.base.metric s)
        (L.chart (ξ j) w) := by
    simp only [weakBckwdsDevRmNorm, RicciFlow.Pseudolocality.curvatureNorm,
      SolutionFamily.rm04, metricRm04_apply]
  rw [hcn]
  linarith

/-! ## Child 4 over children 4a-IG and 4b -/

/-- **Child 4 (`WeakBckwdsDevForwardSlabFinalWindowStatement`) over children 4a-IG and 4b.** -/
theorem weakBckwdsDevForwardSlabFinalWindow_of_shi_initialGeometry
    (hIG : WeakBckwdsDevFinalWindowInitialGeometryStatement.{u} E)
    (hB : WeakBckwdsDevFinalWindowShiStatement.{u} E) :
    WeakBckwdsDevForwardSlabFinalWindowStatement.{u} E :=
  weakBckwdsDevForwardSlabFinalWindow_of_children
    (weakBckwdsDevFinalWindowCurvBound_of_initialGeometry hIG) hB

end RicciFlow.Bamler.Structure
