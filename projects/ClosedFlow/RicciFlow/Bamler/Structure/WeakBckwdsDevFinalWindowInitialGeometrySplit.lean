/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabFinalWindowFill
import RicciFlow.Bamler.Structure.HLimGenChartsInitialGeometry

/-! # Child 4a-IG of (3A): split into a chart child and a transfer child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7294 (pseudolocality near the final time).

The frozen target is `WeakBckwdsDevFinalWindowInitialGeometryStatement`
(`WeakBckwdsDevForwardSlabFinalWindowFill.lean`). It is closed here over two children:

* **Child IG1** `WeakBckwdsDevFinalWindowControlledChartStatement` (posed in the context of
  the target, same binders): for every `η ∈ (0, 1)` there is `r₀ > 0` such that for every
  `r ∈ (0, r₀]` and `t₂ ∈ (-1, 0)`, eventually every `chart w`, `w ∈ closure V`, is the centre
  of an `η`-controlled chart `Φ : B(0, 3r) → M` for the metric at `Tᵢ + t₂`, on whose image the
  scalar curvature is `≥ -1/r²`.
* **Child IG2** `InitialGeometryOfControlledChartStatement` (generic, no flow hypotheses):
  for every `δ > 0` there is `η ∈ (0, 1/2]` such that such a chart gives `InitialGeometry r δ`
  at its centre. Proved here (`initialGeometryOfControlledChart`), by the argument of
  `chartsInitialGeometryGen_of_children'` with the chart and the scalar bound as inputs.

`weakBckwdsDevFinalWindowInitialGeometry_of_children` closes the target over IG1 and IG2;
`weakBckwdsDevFinalWindowInitialGeometry_of_controlledChart` closes it over IG1 alone.

IG1 is split further and closed (`weakBckwdsDevFinalWindowControlledChart_of_children`) over:

* **Child IG1a** `WeakBckwdsDevFinalWindowSliceChartStatement` (context of the target):
  `η`-controlled charts of `B(0, 3r)` at the convergence slice `tᵢ`, centred at `chart w`,
  with image in `chart (closure V')` for one admissible `V'` chosen after `V`.
* **Child IG1b** `RicciFlowPointwiseMetricDriftStatement` (generic): `|Rm| ≤ κ` at `q` on a
  regular slab of length `≤ 2` gives `(1 - λ) g(a) ≤ g(b) ≤ (1 + λ) g(a)` and `R(b) ≥ -λ` at `q`.

`weakBckwdsDevFinalWindowInitialGeometry_of_sliceChart_drift` closes the target over IG1a and
IG1b.

*Refute verdict on the target.* Not refuted. Static flat rows: the row balls about chart
images of `closure V` are Euclidean for `r` below a constant depending on `V`, so it holds.
`w` near the sector boundary or the axis: `r₀` is chosen after `V`, and `closure V` is compact
in the open sector, so it keeps a positive distance from the axis. Slab length: `tᵢ ∈
[Tᵢ - 2, Tᵢ - 1]` and `t₂ ∈ (-1, 0)`, so `Tᵢ + t₂ - tᵢ ∈ (0, 2)`, bounded; the slab is regular
eventually since `[kernelStartᵢ, Tᵢ]` is regular and `kernelStartᵢ ≤ Tᵢ - Dᵢ`, `Dᵢ → ∞`.
`InitialGeometry`: its isoperimetric clause needs only `C⁰` closeness of the pulled-back
metric to the Euclidean one on a chart whose source is a ball of radius `3r` (IG2 is proved
from exactly that); its scalar clause `≥ -1/r²` needs a pointwise bound only, and `|R| ≤ c(n)
|Rm|` with `|Rm|` small on the slab gives it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.ModelChange RicciFlow.Geometry.Comparison.Isoperimetry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Child IG2: a controlled chart gives almost-Euclidean initial geometry -/

variable (E) in
/-- **Child IG2: controlled charts give `InitialGeometry`** (the transfer step of
`chartsInitialGeometryGen_of_children'`). If `2 ≤ dim E`, for every `δ > 0` there is
`η ∈ (0, 1/2]` such that: for every row, time `s`, radius `r > 0` and point `p`, an
`η`-controlled chart `Φ` with `Φ.source = B(0, 3r)` and `Φ 0 = p`, on whose image the scalar
curvature is `≥ -1/r²`, gives `InitialGeometry (g s) p r δ`.

*Why true.* With `η ≤ 1/2`, the lower metric bound on `B̄(0, 2r)` puts the `g`-ball of radius
`r ≤ (1 - η) 2r` about `p` inside `Φ (B̄(0, 2r))`
(`riemannianBallOf_subset_image_ball_of_buffered`); the scalar bound holds there; and the
Euclidean isoperimetric inequality transfers through `Φ` with loss
`(1 + η)^{n(n-1)} (1 - η)^{-n(n-1)} ≤ 1/(1 - δ)` (`almostEuclideanOn_of_controlled_chart`,
`exists_isoperimetric_chart_error`).

*Refute verdict.* Generic and proved (`initialGeometryOfControlledChart`). -/
def InitialGeometryOfControlledChartStatement : Prop :=
  2 ≤ Module.finrank ℝ E → ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
    ∀ (X : ClosedUnitRicciSource.{u} E) (s r : ℝ), 0 < r → ∀ (p : X.data.M)
      (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E X.data.M) ∞),
      Φ.source = Metric.ball 0 (3 * r) → Φ 0 = (p : ModelChanged E X.data.M) →
      (∀ z ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        (1 - η) ^ 2 * ‖v‖ ^ 2 ≤
          (modelChangedMetric (X.data.S.base.metric s)).inner (Φ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ z v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ z v) ∧
        (modelChangedMetric (X.data.S.base.metric s)).inner (Φ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ z v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ z v) ≤ (1 + η) ^ 2 * ‖v‖ ^ 2) →
      (∀ z ∈ Φ.source,
        -(1 / r ^ 2) ≤ metricScalarAt (modelChangedMetric (X.data.S.base.metric s)) (Φ z)) →
      RicciFlow.Pseudolocality.InitialGeometry (modelChangedMetric (X.data.S.base.metric s))
        (p : ModelChanged E X.data.M) r δ

/-- **Child IG2, proved.** The argument of `chartsInitialGeometryGen_of_children'`, with the
chart and the scalar bound as inputs; `η = min η₀ (1/2)`, `η₀` from
`exists_isoperimetric_chart_error` at `min δ (1/2)`. -/
theorem initialGeometryOfControlledChart :
    InitialGeometryOfControlledChartStatement.{u} E := by
  intro h2n δ hδ
  have hδ'0 : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hδ'1 : min δ (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ'δ : min δ (1 / 2) ≤ δ := min_le_left _ _
  obtain ⟨η, hη, hη1, hloss⟩ := exists_isoperimetric_chart_error (Module.finrank ℝ E) hδ'0 hδ'1
  have hlam0 : 0 < min η (1 / 2) := lt_min hη (by norm_num)
  have hlamη : min η (1 / 2) ≤ η := min_le_left _ _
  have hlam2 : min η (1 / 2) ≤ 1 / 2 := min_le_right _ _
  refine ⟨min η (1 / 2), hlam0, hlam2, ?_⟩
  intro X s r hr p Φ hsrc h0 hmet hscal
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * r) ⊆
      Φ.source := by
    rw [hsrc]
    exact Metric.closedBall_subset_ball (by linarith)
  have h2r : (0 : ℝ) ≤ 2 * r := by positivity
  have hcpt : IsCompact (riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * r)) := by
    rw [riemannianClosedBallOf_euclideanMetric' _ h2r]
    exact isCompact_closedBall _ _
  have hsrc' : riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * r) ⊆ Φ.source := by
    rw [riemannianClosedBallOf_euclideanMetric' _ h2r]
    exact hsub
  have hlower : ∀ z ∈ riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * r),
      ∀ v : TangentSpace (𝓡 (Module.finrank ℝ E)) z,
      (1 - min η (1 / 2)) ^ 2 * (DifferentialGeometry.euclideanMetric
          (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner z v v ≤
        (modelChangedMetric (X.data.S.base.metric s)).inner (Φ z)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ z v)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ z v) := by
    intro z hz v
    have h := (hmet z (hsrc' hz) v).1
    have hv : (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner z v v =
        @norm (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) _ v ^ 2 :=
      real_inner_self_eq_norm_sq (show EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) from v)
    rw [hv]
    exact h
  have hb := DifferentialGeometry.riemannianBallOf_subset_image_ball_of_buffered
    (DifferentialGeometry.euclideanMetric (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (modelChangedMetric (X.data.S.base.metric s)) Φ 0 (by linarith) hcpt hsrc' hlower
  have hball : riemannianBallOf (modelChangedMetric (X.data.S.base.metric s))
      (p : ModelChanged E X.data.M) r ⊆ Φ '' Metric.closedBall 0 (2 * r) := by
    intro y hy
    have hy' : y ∈ riemannianBallOf (modelChangedMetric (X.data.S.base.metric s))
        (Φ 0) ((1 - min η (1 / 2)) * (2 * r)) := by
      rw [h0]
      exact riemannianBallOf_mono _ _ (by nlinarith) hy
    obtain ⟨z, hz, rfl⟩ := hb hy'
    rw [riemannianBallOf_euclideanMetric] at hz
    exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hC : IsCompact (Φ '' Metric.closedBall 0 (2 * r)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (Φ.contMDiffOn_toFun.continuousOn.mono hsub)
  have hCT : Φ '' Metric.closedBall 0 (2 * r) ⊆ Φ.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact Φ.map_source' (hsub hz)
  have hcl := closure_minimal hball hC.isClosed
  have hKc := hC.of_isClosed_subset isClosed_closure hcl
  have hmetη : ∀ z ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      (1 - η) ^ 2 * ‖v‖ ^ 2 ≤
        (modelChangedMetric (X.data.S.base.metric s)).inner (Φ z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) Φ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) Φ z v) ∧
      (modelChangedMetric (X.data.S.base.metric s)).inner (Φ z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) Φ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) Φ z v) ≤ (1 + η) ^ 2 * ‖v‖ ^ 2 := by
    intro z hz v
    obtain ⟨h1, h2⟩ := hmet z hz v
    have e1 : (1 - η) ^ 2 ≤ (1 - min η (1 / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e2 : (1 + min η (1 / 2)) ^ 2 ≤ (1 + η) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact ⟨le_trans (mul_le_mul_of_nonneg_right e1 (sq_nonneg _)) h1,
      le_trans h2 (mul_le_mul_of_nonneg_right e2 (sq_nonneg _))⟩
  have hAE := almostEuclideanOn_of_controlled_chart (euclideanC1Isoperimetric (by omega))
    (modelChangedMetric (X.data.S.base.metric s)) Φ hη hη1 hmetη hloss hKc
    (hcl.trans hCT)
  refine ⟨fun y hy => ?_, fun Ω h1 h2 h3 h4 => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hball hy
    exact hscal z (hsub hz)
  · have hiso := hAE Ω h1 h2 h3 h4
    unfold IsoperimetricInequality at hiso ⊢
    exact le_trans (by gcongr) hiso

/-! ## Child IG1: controlled charts on the past slices -/

variable (E) in
/-- **Child IG1: controlled charts at the past slices** (Bamler III, line 7294). In the context
of child 4a-IG, for every `η ∈ (0, 1)` there is `r₀ > 0` such that for every `r ∈ (0, r₀]` and
`t₂ ∈ (-1, 0)`, eventually every `chart w`, `w ∈ closure V`, is `Φ 0` for a partial
diffeomorphism `Φ` of `B(0, 3r) ⊆ ℝⁿ` into the row whose pulled-back time-`(Tᵢ + t₂)` metric is
`η`-close to the Euclidean one, with scalar curvature `≥ -1/r²` on its image.

*Why true (route).* `closure V` is compact in the open flat sector; take `ρ > 0` with the
`4ρ`-neighbourhood of `closure V` flat and contained in an admissible `V'` (open, preconnected,
containing `x₀`, compact closure in the sector), and `r₀ = ρ`. For `w ∈ closure V` the
exponential map of the flat limit is an isometry `ι_w` of `B(0, 3r)` onto the `3r`-ball about
`w`; set `Φ = chart ∘ ι_w`. At `tᵢ` (`metric_converges`) its pulled-back metric is
`(1 ± η/2)`-close to Euclidean, uniformly in `w`, eventually. On `[tᵢ, Tᵢ + t₂]` (length `< 2`,
regular eventually) the past smallness over `V'` gives `|Rm| ≤ η'`, hence `|Ric| ≤ c(n) η'`, at
every point of the image; `∂ₛ g = -2 Ric` then gives `e^{-4 c η'} g(tᵢ) ≤ g(Tᵢ + t₂) ≤
e^{4 c η'} g(tᵢ)` pointwise, so `η'` small (after `r`, before `j`) gives `η`-closeness at
`Tᵢ + t₂`; and `|R| ≤ c(n) η' ≤ 1/r²`.

*Refute verdict.* Static flat rows: `Φ` is an exact isometry, scalar `0`. Near the axis: `r₀`
comes after `V`. The scalar threshold `1/r²` is fixed before `j`, and `η'` is chosen after `r`.
Expected size: ~300-400 lines (flat-sector exponential charts, uniform `C⁰` convergence at
`tᵢ`, pointwise Ricci-flow metric drift, `|R| ≤ c(n)|Rm|`); it may be split further at the
drift step, which is generic. -/
def WeakBckwdsDevFinalWindowControlledChartStatement : Prop :=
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
  ∀ η : ℝ, 0 < η → η < 1 → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioc (0 : ℝ) r₀, ∀ t₂ ∈ Ioo (-1 : ℝ) 0,
    ∀ᶠ j in atTop, ∀ w ∈ closure V,
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence (ξ j))).data.M) ∞,
        Φ.source = Metric.ball 0 (3 * r) ∧
        Φ 0 = (L.chart (ξ j) w : ModelChanged E (X (L.subsequence (ξ j))).data.M) ∧
        (∀ z ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
          (1 - η) ^ 2 * ‖v‖ ^ 2 ≤
            (modelChangedMetric ((X (L.subsequence (ξ j))).data.S.base.metric
              ((X (L.subsequence (ξ j))).time + t₂))).inner (Φ z)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v) ∧
          (modelChangedMetric ((X (L.subsequence (ξ j))).data.S.base.metric
              ((X (L.subsequence (ξ j))).time + t₂))).inner (Φ z)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v) ≤ (1 + η) ^ 2 * ‖v‖ ^ 2) ∧
        ∀ z ∈ Φ.source, -(1 / r ^ 2) ≤
          metricScalarAt (modelChangedMetric ((X (L.subsequence (ξ j))).data.S.base.metric
            ((X (L.subsequence (ξ j))).time + t₂))) (Φ z)

/-! ## The closure -/

/-- **Child 4a-IG (`WeakBckwdsDevFinalWindowInitialGeometryStatement`) over IG1 and IG2.**
IG2 at `δ` gives `η ≤ 1/2`; IG1 at `η` gives `r₀`; for `r ∈ (0, r₀]` and `t₂`, eventually
each `chart w` has an `η`-controlled chart with the scalar bound, and IG2 converts it. -/
theorem weakBckwdsDevFinalWindowInitialGeometry_of_children
    (hIG1 : WeakBckwdsDevFinalWindowControlledChartStatement.{u} E)
    (hIG2 : InitialGeometryOfControlledChartStatement.{u} E) :
    WeakBckwdsDevFinalWindowInitialGeometryStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L R x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub hpast δ hδ
  obtain ⟨η, hη, hη2, hconv⟩ := hIG2 (hdim ▸ h2n) δ hδ
  obtain ⟨r₀, hr₀, hch'⟩ := hIG1 n hdim h2n Y X D ε y U ψ h t ht L R x' hdist ξ hξ θ₀ x₀ z
    hsec hz hch hcurv V hVo hVc hx₀ hcl hsub hpast η hη (by linarith)
  refine ⟨r₀, hr₀, fun r hr t₂ ht₂ => ?_⟩
  filter_upwards [hch' r hr t₂ ht₂] with j hj w hw
  obtain ⟨Φ, hsrc, h0, hmet, hscal⟩ := hj w hw
  exact hconv (X (L.subsequence (ξ j))) ((X (L.subsequence (ξ j))).time + t₂) r hr.1
    (L.chart (ξ j) w) Φ hsrc h0 hmet hscal

/-- **Child 4a-IG over IG1 alone** (IG2 is proved). -/
theorem weakBckwdsDevFinalWindowInitialGeometry_of_controlledChart
    (hIG1 : WeakBckwdsDevFinalWindowControlledChartStatement.{u} E) :
    WeakBckwdsDevFinalWindowInitialGeometryStatement.{u} E :=
  weakBckwdsDevFinalWindowInitialGeometry_of_children hIG1 initialGeometryOfControlledChart

/-! ## IG1 split: a slice chart (IG1a) and a pointwise metric drift (IG1b) -/

variable (E) in
/-- **Child IG1a: controlled charts at the convergence slice `tᵢ`, with image in an admissible
`V'`.** In the context of child 4a-IG, for every `η ∈ (0, 1)` there are `r₀ > 0` and an
admissible `V'` (open, preconnected, containing `x₀`, compact closure in the sector) such that
for every `r ∈ (0, r₀]`, eventually every `chart w`, `w ∈ closure V`, is `Φ 0` for a partial
diffeomorphism `Φ` of `B(0, 3r)` into the row, with `Φ (B(0, 3r)) ⊆ chart (closure V')` and the
pulled-back time-`tᵢ` metric `η`-close to Euclidean.

*Why true (route).* `closure V` is compact in the open sector of the (flat, off the axis) cone
`ℝ^{n-2} × C(S¹)` (`cone_isometry`, link dimension `1`). Take `ρ > 0` such that for every
`w ∈ closure V` the flat exponential map `ι_w` is an isometric embedding of `B̄(0, 4ρ)` with image
in the sector, and `V'` the `4ρ`-neighbourhood of `V` (preconnected: a union of connected balls
meeting the connected `V`; compact closure inside the sector for `ρ` small); `r₀ = ρ`.
`metric_converges` at the slice `tᵢ`, on finitely many chart patches covering
`closure V'`, makes the coefficients of `chart ∘ ι_w` uniformly `η/n`-close to `δ_ab` on
`B̄(0, 3r)`; `chart_embedding` gives injectivity, `exhausts` the domain; then
`exists_controlledChart_of_coeffGen` (`HLimGenControlledChart.lean`) gives `Φ`.

*Refute verdict.* Static flat rows: `chart ∘ ι_w` is an isometry. Near the axis or the sector
boundary: `r₀` and `V'` are chosen after `V`. Only the slice `tᵢ` is used, where the
convergence is given. Expected size: ~300-400 lines (the flat exponential charts of the cone
and the uniform coefficient convergence are the work). -/
def WeakBckwdsDevFinalWindowSliceChartStatement : Prop :=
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
  ∀ η : ℝ, 0 < η → η < 1 → ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ V' : Set L.Limit, IsOpen V' ∧
    IsPreconnected V' ∧ x₀ ∈ V' ∧ IsCompact (closure V') ∧ closure V' ⊆ L.sector θ₀ ∧
    ∀ r ∈ Ioc (0 : ℝ) r₀, ∀ᶠ j in atTop, ∀ w ∈ closure V,
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence (ξ j))).data.M) ∞,
        Φ.source = Metric.ball 0 (3 * r) ∧
        Φ 0 = (L.chart (ξ j) w : ModelChanged E (X (L.subsequence (ξ j))).data.M) ∧
        (∀ z ∈ Φ.source, ∃ w' ∈ closure V',
          Φ z = (L.chart (ξ j) w' : ModelChanged E (X (L.subsequence (ξ j))).data.M)) ∧
        ∀ z ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
          (1 - η) ^ 2 * ‖v‖ ^ 2 ≤
            (modelChangedMetric ((X (L.subsequence (ξ j))).data.S.base.metric
              (t (L.subsequence (ξ j))))).inner (Φ z)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v) ∧
          (modelChangedMetric ((X (L.subsequence (ξ j))).data.S.base.metric
              (t (L.subsequence (ξ j))))).inner (Φ z)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v) ≤ (1 + η) ^ 2 * ‖v‖ ^ 2

variable (E) in
/-- **Child IG1b: pointwise metric drift and scalar bound under small curvature** (generic;
`∂ₛ g = -2 Ric`). For every `λ > 0` there is `κ > 0` such that for every row `X`, every regular
slab `[a, b]` of length `≤ 2` and every point `q` with `|Rm|(s, q) ≤ κ` for `s ∈ [a, b]`, the
metrics at `q` satisfy `(1 - λ) g(a) ≤ g(b) ≤ (1 + λ) g(a)` and `R(b, q) ≥ -λ`.

*Why true.* At a fixed `q` and `v`, `s ↦ g(s)(v, v)` is differentiable on the regular slab
with derivative `-2 Ric(s)(v, v)`, and `|Ric(v, v)| ≤ c(n) |Rm| g(v, v)`; Grönwall gives
`e^{-4 c κ} g(a) ≤ g(b) ≤ e^{4 c κ} g(a)`, and `|R| ≤ c(n) |Rm| ≤ c κ`
(`abs_scalar_le_curvDerivNorm`-type bound). Take `κ` with `e^{4cκ} - 1 ≤ λ`, `cκ ≤ λ`.

*Refute verdict.* Static rows: `g(b) = g(a)`. The slab length bound (`≤ 2`, from
`Tᵢ - tᵢ ≤ 2`) is what makes `κ` independent of the row; the time derivative is used only at
regular times. Expected size: ~200-300 lines. -/
def RicciFlowPointwiseMetricDriftStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ κ : ℝ, 0 < κ ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (a b : ℝ),
    a ≤ b → b - a ≤ 2 → Icc a b ⊆ X.domain.regular → ∀ q : X.data.M,
    (∀ s ∈ Icc a b, weakBckwdsDevRmNorm X s q ≤ κ) →
    (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      (1 - lam) * (modelChangedMetric (X.data.S.base.metric a)).inner
          (q : ModelChanged E X.data.M) v v ≤
        (modelChangedMetric (X.data.S.base.metric b)).inner (q : ModelChanged E X.data.M) v v ∧
      (modelChangedMetric (X.data.S.base.metric b)).inner (q : ModelChanged E X.data.M) v v ≤
        (1 + lam) * (modelChangedMetric (X.data.S.base.metric a)).inner
          (q : ModelChanged E X.data.M) v v) ∧
    -lam ≤ metricScalarAt (modelChangedMetric (X.data.S.base.metric b))
      (q : ModelChanged E X.data.M)

/-- Arithmetic for the lower metric bound in
`weakBckwdsDevFinalWindowControlledChart_of_children`: `(1 - η)² ≤ (1 - η/4)³`. -/
private theorem igSplit_lower {η lam N G0 G1 : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hlam : lam ≤ η / 4) (hN : 0 ≤ N) (hm : (1 - η / 4) ^ 2 * N ≤ G0)
    (hlo : (1 - lam) * G0 ≤ G1) : (1 - η) ^ 2 * N ≤ G1 := by
  have h1 : 0 < η * (1 - η) := mul_pos hη (by linarith)
  have h2 : 0 < η * η * (1 - η) := mul_pos (mul_pos hη hη) (by linarith)
  have e1 : (1 - η) ^ 2 ≤ (1 - η / 4) ^ 3 := by nlinarith
  have hG0 : 0 ≤ G0 := le_trans (by positivity) hm
  have e2 : (1 - η / 4) * G0 ≤ G1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hG0) hlo
  have e3 : (1 - η / 4) * ((1 - η / 4) ^ 2 * N) ≤ (1 - η / 4) * G0 :=
    mul_le_mul_of_nonneg_left hm (by linarith)
  have e4 : (1 - η) ^ 2 * N ≤ (1 - η / 4) ^ 3 * N := mul_le_mul_of_nonneg_right e1 hN
  nlinarith

/-- Arithmetic for the upper metric bound in
`weakBckwdsDevFinalWindowControlledChart_of_children`: `(1 + η/4)³ ≤ (1 + η)²`. -/
private theorem igSplit_upper {η lam N G0 G1 : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hlam : lam ≤ η / 4) (hN : 0 ≤ N) (hm1 : (1 - η / 4) ^ 2 * N ≤ G0)
    (hm : G0 ≤ (1 + η / 4) ^ 2 * N) (hhi : G1 ≤ (1 + lam) * G0) : G1 ≤ (1 + η) ^ 2 * N := by
  have h1 : 0 < η * η * (1 - η) := mul_pos (mul_pos hη hη) (by linarith)
  have e1 : (1 + η / 4) ^ 3 ≤ (1 + η) ^ 2 := by nlinarith [mul_pos hη hη]
  have hG0 : 0 ≤ G0 := le_trans (by positivity) hm1
  have e2 : G1 ≤ (1 + η / 4) * G0 :=
    le_trans hhi (mul_le_mul_of_nonneg_right (by linarith) hG0)
  have e3 : (1 + η / 4) * G0 ≤ (1 + η / 4) * ((1 + η / 4) ^ 2 * N) :=
    mul_le_mul_of_nonneg_left hm (by linarith)
  have e4 : (1 + η / 4) ^ 3 * N ≤ (1 + η) ^ 2 * N := mul_le_mul_of_nonneg_right e1 hN
  nlinarith

/-- **Child IG1 over IG1a and IG1b.** IG1a at `η / 4` gives `r₀` and `V'`; for `r` and `t₂`,
IG1b at `λ = min (η / 4) (1 / r²)` gives `κ`; the past smallness over `V'` at `κ` and the
regularity of `[tᵢ, Tᵢ + t₂]` (`Dᵢ ≥ 2`) feed IG1b at each image point; then
`(1 - η)² ≤ (1 - η/4)³`, `(1 + η/4)³ ≤ (1 + η)²` and `-1/r² ≤ -λ`. -/
theorem weakBckwdsDevFinalWindowControlledChart_of_children
    (hA : WeakBckwdsDevFinalWindowSliceChartStatement.{u} E)
    (hB : RicciFlowPointwiseMetricDriftStatement.{u} E) :
    WeakBckwdsDevFinalWindowControlledChartStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L R x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub hpast η hη hη1
  obtain ⟨r₀, hr₀, V', hV'o, hV'c, hx₀', hcl', hsub', hA'⟩ := hA n hdim h2n Y X D ε y U ψ h t
    ht L R x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv V hVo hVc hx₀ hcl hsub (η / 4)
    (by positivity) (by linarith)
  refine ⟨r₀, hr₀, fun r hr t₂ ht₂ => ?_⟩
  have hr0 : 0 < r := hr.1
  have hlam : 0 < min (η / 4) (1 / r ^ 2) := lt_min (by positivity) (by positivity)
  have hlam1 : min (η / 4) (1 / r ^ 2) ≤ η / 4 := min_le_left _ _
  have hlam2 : min (η / 4) (1 / r ^ 2) ≤ 1 / r ^ 2 := min_le_right _ _
  obtain ⟨κ, hκ, hdrift⟩ := hB (min (η / 4) (1 / r ^ 2)) hlam
  have hDt : Tendsto (fun j => D (L.subsequence (ξ j))) atTop atTop :=
    h.window_tendsto.comp (L.strictMono.comp hξ).tendsto_atTop
  filter_upwards [hA' r hr, hpast V' hV'o hV'c hx₀' hcl' hsub' t₂ ht₂ κ hκ,
    hDt.eventually_ge_atTop 2] with j hj hpj hDj w hw
  obtain ⟨Φ, hsrc, h0, himg, hmet⟩ := hj w hw
  have hT := ht (L.subsequence (ξ j))
  have hreg : Icc (t (L.subsequence (ξ j))) ((X (L.subsequence (ξ j))).time + t₂) ⊆
      (X (L.subsequence (ξ j))).domain.regular := by
    refine (Icc_subset_Icc ?_ ?_).trans (h.regular (L.subsequence (ξ j)))
    · linarith [h.kernel_start (L.subsequence (ξ j)), hT.2]
    · linarith [ht₂.2]
  have hab : t (L.subsequence (ξ j)) ≤ (X (L.subsequence (ξ j))).time + t₂ := by
    linarith [hT.1, ht₂.1]
  have hba : (X (L.subsequence (ξ j))).time + t₂ - t (L.subsequence (ξ j)) ≤ 2 := by
    linarith [hT.2, ht₂.2]
  refine ⟨Φ, hsrc, h0, fun z hz v => ?_, fun z hz => ?_⟩
  · obtain ⟨w', hw', hΦ⟩ := himg z hz
    have hd := (hdrift (X (L.subsequence (ξ j))) (t (L.subsequence (ξ j)))
      ((X (L.subsequence (ξ j))).time + t₂) hab hba hreg (L.chart (ξ j) w')
      (hpj w' hw').2).1 (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) Φ z v)
    rw [← hΦ] at hd
    obtain ⟨hlo, hhi⟩ := hd
    obtain ⟨m1, m2⟩ := hmet z hz v
    exact ⟨igSplit_lower hη hη1 hlam1 (sq_nonneg _) m1 hlo,
      igSplit_upper hη hη1 hlam1 (sq_nonneg _) m1 m2 hhi⟩
  · obtain ⟨w', hw', hΦ⟩ := himg z hz
    have hd := (hdrift (X (L.subsequence (ξ j))) (t (L.subsequence (ξ j)))
      ((X (L.subsequence (ξ j))).time + t₂) hab hba hreg (L.chart (ξ j) w')
      (hpj w' hw').2).2
    rw [← hΦ] at hd
    linarith

/-- **Child 4a-IG over IG1a and IG1b** (IG2 is proved). -/
theorem weakBckwdsDevFinalWindowInitialGeometry_of_sliceChart_drift
    (hA : WeakBckwdsDevFinalWindowSliceChartStatement.{u} E)
    (hB : RicciFlowPointwiseMetricDriftStatement.{u} E) :
    WeakBckwdsDevFinalWindowInitialGeometryStatement.{u} E :=
  weakBckwdsDevFinalWindowInitialGeometry_of_controlledChart
    (weakBckwdsDevFinalWindowControlledChart_of_children hA hB)

end RicciFlow.Bamler.Structure
