/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabFlatCentreSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowInitialGeometrySplit
import RicciFlow.Bamler.Variance.GaussianTail

/-! # (F) of (S1): flat early balls about `H_n`-centres, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (static split cone limit) and 7262–7268 (Claim `Cl_x_pp_no_expansion`:
the point `z'∞` with `Var(μ_{t*}, δ_{z'∞}) ≤ C` far from the axis).

The frozen target is `WeakBckwdsDevWideSlabCentreFlatStatement` (F,
`WeakBckwdsDevWideSlabFlatCentreSplit.lean`). It is closed here
(`weakBckwdsDevWideSlabCentreFlat_of_children`) over two open children and two proved pieces:

* **(WC)** `WeakBckwdsDevWideSlabWorldlineChartStatement` (open, the analytic core): a universal
  `C₁` and, for every `η, ρ > 0`, a threshold `A₀` such that eventually along `L` there is a
  row point `zₖ` with `∫ d_{T-125}(zₖ, ·) dν_{x'ₖ; T-125} ≤ C₁` and one chart
  `Φ : B(0, ρ) → M`, `Φ 0 = zₖ`, `η`-controlled for every metric `g_{T-τ}`, `τ ∈ [120, 130]`,
  with scalar curvature `≥ -η` on its image (the chart image of the static worldline of
  `z'∞` in the early-slab sub-subsequence limit);
* **(RC)** `WideSlabChartRecentreStatement` (open, generic chart geometry): such a chart with
  `d_{T-125}(z, c) ≤ K` and `ρ ≥ 2K + 3r + 2` yields an `η`-controlled chart `B(0, 3r) → M`
  centred at `c`, for the same family of metrics;
* (proved) `weakBckwdsDevDist_le_integral_add`: `d_s(c, z) ≤ ∫ d_s(c, ·) dν + ∫ d_s(z, ·) dν`,
  and `IsHnCenter.mean_distance_le` (`∫ d(c, ·) dν ≤ √(125 H_n)` at the centre);
* (proved, reused) `initialGeometryOfControlledChart`: an `η₀(δ)`-controlled chart of
  `B(0, 3r)` with scalar curvature `≥ -1/r²` gives `InitialGeometry r δ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Vocabulary -/

/-- `Φ` is `η`-controlled for the time-`s` metric of a row: on `Φ.source` the pulled-back
metric lies between `(1 - η)²` and `(1 + η)²` times the Euclidean one (the chart hypothesis of
`InitialGeometryOfControlledChartStatement`). -/
def WideSlabChartControlled (X : ClosedUnitRicciSource.{u} E) (s η : ℝ)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞) : Prop :=
  ∀ z ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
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
          (𝓡 (Module.finrank ℝ E)) Φ z v) ≤ (1 + η) ^ 2 * ‖v‖ ^ 2

/-- Control passes to larger `η' ≤ 1`. -/
theorem WideSlabChartControlled.mono {X : ClosedUnitRicciSource.{u} E} {s η η' : ℝ}
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞}
    (h : WideSlabChartControlled X s η Φ) (hη : 0 ≤ η) (hηη' : η ≤ η') (hη' : η' ≤ 1) :
    WideSlabChartControlled X s η' Φ := by
  intro z hz v
  obtain ⟨h1, h2⟩ := h z hz v
  have hv : 0 ≤ ‖v‖ ^ 2 := by positivity
  have hlo : (1 - η') ^ 2 ≤ (1 - η) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hhi : (1 + η) ^ 2 ≤ (1 + η') ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact ⟨(mul_le_mul_of_nonneg_right hlo hv).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right hhi hv)⟩

/-! ## The children -/

variable (E) in
/-- **Child (WC): one controlled chart along the static worldline of `z'∞`** (Bamler III,
lines 7186–7199, 7244, 7262–7268). For a row-maximal cone limit `L` there is a universal `C₁`
and for every `η, ρ > 0` an `A₀` such that for `A ≥ A₀` and far points `x'ᵢ` (as in (S1)),
eventually along `L` there are a row point `z` and a chart `Φ : B(0, ρ) → M` with `Φ 0 = z`,
`∫ d_{T-125}(z, ·) dν_{x', T; T-125} ≤ C₁`, and for every `τ ∈ [120, 130]`: `Φ` is
`η`-controlled for `g_{T-τ}` and the scalar curvature of `g_{T-τ}` is `≥ -η` on its image.

*Why true.* Per-index existential, so the sub-subsequence argument applies: along any
subsequence of `L`, pass to a further one with `𝔽`-convergence of the rows on `[-131, -119]`
(relative to `Tᵢ`) to the static flow `ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋` (lines 7186–7199; the window of
`L` covers only the slices `tᵢ`, so this is a new limit, by Bamler II compactness) and
`ν_{x'ᵢ} → μ` (line 7244). As in line 7268 (by `W₁`-monotonicity the far bound at `tᵢ` holds
at a later time-wise time `t*`), there is `z'∞ ∈ ℛ_{t*}` with `Var(μ_{t*}, δ_{z'∞}) ≤ C`,
`|y∞(z'∞)|² ≤ C` and `W₁(ν_{x∞; t*}, δ_{z'∞}) ≥ A/2`, `C` universal; so `z'∞` lies at
distance `≥ A/2 - C'` from the axis. Static heat flow (`Δ d² ≤ 2n` on the cone of angle
`≤ 2π`) gives `∫ d²(z'∞(-125), ·) dμ_{-125} ≤ C + 250 n`, so `C₁ = √(C + 250 n) + 1`.
The cone angle is `≥ 2π e^{-Y}`, so for `A ≥ A₀(n, Y, ρ)` the ball `B(z'∞, ρ + 1)` is
Euclidean and relatively compact in `ℛ_t` for every `t`, the same ball for all `t` (static
worldlines). Compose the limit charts `ψᵢ` with the Euclidean exponential chart at `z'∞`:
smooth convergence on that compact set, uniformly in `τ ∈ [120, 130]`, gives `η`-control and
`R ≥ -η`, and `zᵢ = ψᵢ(z'∞)`, `W₁`-convergence at the continuous time `-125` gives the
integral bound. `A₀` is universal, so the sub-subsequence argument yields `∀ᶠ` along `L`.

*Refute note.* Static flat rows `ℝⁿ`: take `z = x'`, `Φ` the Euclidean chart; the integral is
`≤ √(250 n)`. -/
def WeakBckwdsDevWideSlabWorldlineChartStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ C₁ : ℝ, ∀ η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ k in atTop, ∃ z : (X (L.subsequence k)).data.M,
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - 125) z w
        ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
          (X (L.subsequence k)).kernel (X (L.subsequence k)).time (x' (L.subsequence k))
          ((X (L.subsequence k)).time - 125))) ≤ C₁ ∧
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ 0 = (z : ModelChanged E (X (L.subsequence k)).data.M) ∧
        ∀ τ ∈ Icc (120 : ℝ) 130,
          WideSlabChartControlled (X (L.subsequence k)) ((X (L.subsequence k)).time - τ) η Φ ∧
          ∀ w ∈ Φ.source, -η ≤ metricScalarAt (modelChangedMetric
            ((X (L.subsequence k)).data.S.base.metric ((X (L.subsequence k)).time - τ))) (Φ w)

variable (E) in
/-- **Child (RC): re-centring a controlled chart** (generic chart geometry; used at lines
7262–7268 to move from `z'∞` to the `H_n`-centre). Let `η ≤ 1/2`, `r > 0`,
`ρ ≥ 2K + 3r + 2`, and let `Φ : B(0, ρ) → M`, `Φ 0 = z`, be `η`-controlled with scalar
curvature `≥ -η` on its image for every metric `g_{T-τ}`, `τ ∈ S`. If `d_{T-τ₀}(z, c) ≤ K` for
some `τ₀ ∈ S`, then there is a chart `Φ' : B(0, 3r) → M`, `Φ' 0 = c`, with the same two
properties for every `τ ∈ S`.

*Why true.* The lower bound `(1 - η)² ≤ Φ^* g_{T-τ₀}` on `B̄(0, 2K + 1)` puts the
`g_{T-τ₀}`-ball of radius `(1 - η)(2K + 1) > K` about `z` inside `Φ (B̄(0, 2K + 1))`
(`riemannianBallOf_subset_image_ball_of_buffered`, through the model change), so `c = Φ w`
with `‖w‖ ≤ 2K + 1`. Then `B(w, 3r) ⊆ B(0, ρ)`, and `Φ' v := Φ (w + v)` on `B(0, 3r)` (the
restriction of `Φ` composed with a translation) is a partial diffeomorphism with
`mfderiv Φ' v = mfderiv Φ (w + v)`, so both bounds transfer for every `τ ∈ S`.

*Refute note.* Euclidean `Φ = id`: `Φ'` is the translated identity chart. -/
def WideSlabChartRecentreStatement : Prop :=
  ∀ (X : ClosedUnitRicciSource.{u} E) (S : Set ℝ) (τ₀ : ℝ), τ₀ ∈ S →
  ∀ (η K r ρ : ℝ), 0 < η → η ≤ 1 / 2 → 0 < r → 2 * K + 3 * r + 2 ≤ ρ →
  ∀ (z c : X.data.M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞),
    Φ.source = Metric.ball 0 ρ → Φ 0 = (z : ModelChanged E X.data.M) →
    (∀ τ ∈ S, WideSlabChartControlled X (X.time - τ) η Φ ∧
      ∀ w ∈ Φ.source, -η ≤
        metricScalarAt (modelChangedMetric (X.data.S.base.metric (X.time - τ))) (Φ w)) →
    weakBckwdsDevDist X (X.time - τ₀) z c ≤ K →
    ∃ Φ' : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞,
      Φ'.source = Metric.ball 0 (3 * r) ∧ Φ' 0 = (c : ModelChanged E X.data.M) ∧
      ∀ τ ∈ S, WideSlabChartControlled X (X.time - τ) η Φ' ∧
        ∀ w ∈ Φ'.source, -η ≤
          metricScalarAt (modelChangedMetric (X.data.S.base.metric (X.time - τ))) (Φ' w)

/-! ## Proved pieces -/

/-- **Triangle inequality through a conjugate heat kernel.** On a row slice inside the kernel
window, `d_s(c, z) ≤ ∫ d_s(c, ·) dν + ∫ d_s(z, ·) dν` for `ν = ν_{x, T; s}` (a probability
measure). -/
theorem weakBckwdsDevDist_le_integral_add (X : ClosedUnitRicciSource.{u} E) {s : ℝ}
    (has : X.kernelStart ≤ s) (hst : s ≤ X.time) (x c z : X.data.M) :
    weakBckwdsDevDist X s c z ≤
      (∫ w, weakBckwdsDevDist X s c w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x s)) +
      ∫ w, weakBckwdsDevDist X s z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x s) := by
  let : PseudoMetricSpace X.data.M := (X.data.S.base.metric s).toPseudoMetricSpace
  have := X.isKernel.isProbabilityMeasure_conjugate has hst le_rfl x
  set ν := conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x s
  have hc : Continuous (fun w => dist c w) := continuous_const.dist continuous_id
  have hz : Continuous (fun w => dist z w) := continuous_const.dist continuous_id
  have hic : Integrable (fun w => dist c w) ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiz : Integrable (fun w => dist z w) ν :=
    hz.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change dist c z ≤ (∫ w, dist c w ∂ν) + ∫ w, dist z w ∂ν
  rw [← integral_add hic hiz]
  calc dist c z = ∫ _w, dist c z ∂ν := by simp
    _ ≤ ∫ w, (dist c w + dist z w) ∂ν :=
      integral_mono (integrable_const _) (hic.add hiz) fun w => by
        simpa only [dist_comm w z] using dist_triangle c w z

/-! ## (F) over the children -/

/-- **(F) over (WC) and (RC).** Given `δ, r`, take `η₀(δ)` from
`initialGeometryOfControlledChart`, `η = min η₀ (1/r²)`, `K = √(125 H_n) + C₁`,
`ρ = 2|K| + 3r + 2`, and `A₀` from (WC) at `(η, ρ)`. Eventually along `L` the `H_n`-centre
`c` satisfies `d_{T-125}(z, c) ≤ K` (triangle inequality through `ν_{x'; T-125}` and
`IsHnCenter.mean_distance_le`); (RC) re-centres the chart at `c`, and
`initialGeometryOfControlledChart` gives `InitialGeometry r δ` at every `τ ∈ [120, 130]`. -/
theorem weakBckwdsDevWideSlabCentreFlat_of_children
    (hWC : WeakBckwdsDevWideSlabWorldlineChartStatement.{u} E)
    (hRC : WideSlabChartRecentreStatement.{u} E) :
    WeakBckwdsDevWideSlabCentreFlatStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL δ hδ r hr
  obtain ⟨η₀, hη₀, hη₀2, hIG⟩ :=
    initialGeometryOfControlledChart.{u} (E := E) (by rw [hdim]; exact h2n) δ hδ
  obtain ⟨C₁, hC₁⟩ := hWC n hdim h2n Y X D ε y U ψ hrows t ht L hL
  set η : ℝ := min η₀ (1 / r ^ 2) with hηdef
  have hη : 0 < η := lt_min hη₀ (by positivity)
  have hηη₀ : η ≤ η₀ := min_le_left _ _
  have hηr : η ≤ 1 / r ^ 2 := min_le_right _ _
  set K : ℝ := Real.sqrt (Hn (Module.finrank ℝ E) * 125) + C₁ with hKdef
  set ρ : ℝ := 2 * |K| + 3 * r + 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hKρ : 2 * K + 3 * r + 2 ≤ ρ := by
    rw [hρdef]; linarith [le_abs_self K]
  obtain ⟨A₀, hA₀⟩ := hC₁ η hη ρ hρ
  refine ⟨A₀, fun A hA R x' hx' c hc => ?_⟩
  have hsub := L.strictMono.tendsto_atTop
  have hcen := hsub.eventually hc
  have hstart : ∀ᶠ k in atTop,
      (X (L.subsequence k)).kernelStart ≤ (X (L.subsequence k)).time - 125 := by
    filter_upwards [hsub.eventually (hrows.window_tendsto.eventually_ge_atTop 125)] with k hk
    linarith [hrows.kernel_start (L.subsequence k)]
  filter_upwards [hA₀ A hA R x' hx', hcen, hstart] with k hk hck hks τ hτ
  set Xk := X (L.subsequence k)
  obtain ⟨z, hzint, Φ, hsrc, h0, hΦ⟩ := hk
  have hmean := hck.mean_distance_le Xk.isKernel hks le_rfl
  rw [show Xk.time - (Xk.time - 125) = 125 by ring] at hmean
  have htri := weakBckwdsDevDist_le_integral_add Xk hks (by linarith)
    (x' (L.subsequence k)) (c (L.subsequence k)) z
  have hdist : weakBckwdsDevDist Xk (Xk.time - 125) z (c (L.subsequence k)) ≤ K := by
    have hsymm : weakBckwdsDevDist Xk (Xk.time - 125) z (c (L.subsequence k)) =
        weakBckwdsDevDist Xk (Xk.time - 125) (c (L.subsequence k)) z := by
      let : PseudoMetricSpace Xk.data.M :=
        (Xk.data.S.base.metric (Xk.time - 125)).toPseudoMetricSpace
      exact dist_comm z (c (L.subsequence k))
    rw [hsymm, hKdef]
    have hmean' : (∫ w, weakBckwdsDevDist Xk (Xk.time - 125) (c (L.subsequence k)) w
        ∂(conjugateKernelMeasure Xk.data.S.base.metric Xk.kernel Xk.time (x' (L.subsequence k))
          (Xk.time - 125))) ≤ Real.sqrt (Hn (Module.finrank ℝ E) * 125) := hmean
    linarith
  obtain ⟨Φ', hsrc', h0', hΦ'⟩ := hRC Xk (Icc 120 130) 125 ⟨by norm_num, by norm_num⟩
    η K r ρ hη (hηη₀.trans hη₀2) hr hKρ z (c (L.subsequence k)) Φ hsrc h0 hΦ hdist
  obtain ⟨hctl, hscal⟩ := hΦ' τ hτ
  exact hIG Xk (Xk.time - τ) r hr (c (L.subsequence k)) Φ' hsrc' h0'
    (hctl.mono hη.le hηη₀ (by linarith)) fun w hw => by
      have := hscal w hw
      linarith

end RicciFlow.Bamler.Structure
