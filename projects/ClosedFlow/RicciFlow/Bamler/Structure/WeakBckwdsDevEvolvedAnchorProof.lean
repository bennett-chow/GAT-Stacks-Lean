/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevEvolvedChartsDriftProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartBallsProof
import RicciFlow.Geometry.ChartBallCaptureProof

/-! # Child (B3) of the evolved charts, over the final-time distance bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7292 ("image contained in a time-`0`-ball around `xᵢ`"). The frozen child is
`WeakBckwdsDevEvolvedAnchorStatement` (`WeakBckwdsDevEvolvedChartsSplit.lean`). It splits into

* (B3a) `WeakBckwdsDevEvolvedDistStatement`, open: each compact `K ⊆ V` has chart images in a
  fixed time-`Tᵢ` ball about `xᵢ`;
* (B3b) `EuclideanChartsConverge.eventually_capture`, proved: eventually every point within
  time-`Tᵢ` distance `r` of `xᵢ` is `ψᵢ v` with `|v| ≤ 2r`. By (v) at order `0`, eventually
  `B̄(0, 2r) ⊆ Uᵢ` and the coefficients of `ψᵢ^* g_{Tᵢ}` are within `1/(2n)` of `δ_ab` there,
  so `ψᵢ^* g_{Tᵢ} ≥ ½ δ` (`weakBckwdsDev_pullback_bounds`); the Hausdorff ball capture
  `RicciFlow.Geometry.chartBallCapture'` lifts time-`Tᵢ` curves from `xᵢ = ψᵢ 0` of length
  `< √(1/2) · 2r` into `B̄(0, 2r)`.

`weakBckwdsDevEvolvedAnchor_of_dist` proves (B3) over (B3a), and
`weakBckwdsDevEvolvedCharts_of_dist` closes the parent (3B) over (B2), (B3a) and (B5).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (B3b): capture through the Euclidean charts -/

/-- **(B3b) Euclidean charts eventually capture fixed balls.** If the charts `ψⱼ` converge to
`(ℝⁿ, δ)` at the times `Tⱼ` with `ψⱼ 0 = pⱼ` and `n = dim E > 0`, then for every `r ≥ 0`,
eventually every point within time-`Tⱼ` distance `r` of `pⱼ` is `ψⱼ v` with `|v| ≤ 2r`. -/
theorem EuclideanChartsConverge.eventually_capture {Z : ℕ → ClosedUnitRicciSource.{u} E}
    {n : ℕ} {T : ℕ → ℝ} {p : ∀ j, (Z j).data.M} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ j, EuclideanSpace ℝ (Fin n) → (Z j).data.M}
    (h : EuclideanChartsConverge Z n T p U ψ) (hdim : Module.finrank ℝ E = n) (hn : 0 < n)
    {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ j in atTop, ∀ q : (Z j).data.M,
      riemannianEDistOf ((Z j).data.S.base.metric (T j)) (p j) q < ENNReal.ofReal r →
        ∃ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r), ψ j v = q := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) :=
    isCompact_closedBall _ _
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  filter_upwards [h2 _ hK, h4 _ hK 0 (1 / (2 * n)) (by positivity)] with j hU hc q hq
  have hlow : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r), ∀ v,
      1 / 2 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients ((Z j).data.S.base.metric (T j)) (ψ j) y v v :=
    fun y hy v => (weakBckwdsDev_pullback_bounds hn _ (ψ j) y (fun a b => by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hc y hy a b) v).1
  have hs : (1 : ℝ) / 2 ≤ Real.sqrt (1 / 2) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hq' : riemannianEDistOf (I := 𝓘(ℝ, E)) ((Z j).data.S.base.metric (T j)) (ψ j 0) q <
      ENNReal.ofReal (Real.sqrt (1 / 2) * (2 * r)) := by
    rw [(h1 j).2.2]
    refine hq.trans_le (ENNReal.ofReal_le_ofReal ?_)
    nlinarith
  exact RicciFlow.Geometry.chartBallCapture'.{u} E n (Z j).data.M
    ((Z j).data.S.base.metric (T j)) (ψ j) (U j) 0 (2 * r) (1 / 2) hdim.symm (h1 j).1
    (h3 j).1 (by norm_num) hU hlow q hq'

/-! ## (B3a): the final-time distance bound -/

variable (E) in
/-- **Child (B3a): the chart images of a compact set stay in a fixed final-time ball** (line
7292). Under the hypotheses of (B3), every compact `K ⊆ V` has `r` with
`d_{Tᵢ}(xᵢ, chartⱼ w) < r` for `w ∈ K` and large `j`.

*Why true.* `V` is open and connected in a manifold, hence path connected; covering `K` by
finitely many coordinate balls inside `V` bounds the `g∞`-length of paths in `V` from `x₀` to
the points of `K` by some `ℓ_K`, and `zⱼ` is eventually joined to `x₀` by a coordinate segment
of length `→ 0`. On the compact union of these paths `metric_converges` at order `0` and
`σ = 0` gives `chartⱼ^* g_{tᵢ} ≤ 2 g∞`, and the drift at `λ = 1` gives `g_{Tᵢ} ≤ 2 g_{tᵢ}`;
so `d_{Tᵢ}(x'ᵢ, chartⱼ w) ≤ 2 (ℓ_K + 1)` with `x'ᵢ = chartⱼ zⱼ`, and `d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R`
(finite: the rows are compact and connected).

*Refute note.* The paths stay in `V ⊆ closure V`, where the drift holds; no control of the
flow off `chartⱼ(closure V)` is used. Per compact only (`V` may have infinite intrinsic
diameter). -/
def WeakBckwdsDevEvolvedDistStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R) →
  ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (x₀ : L.Limit) (z : ℕ → L.Limit), Tendsto z atTop (𝓝 x₀) →
  (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧ L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
  ∀ V : Set L.Limit, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
    WeakBckwdsDevSlabDrift L ξ (closure V) →
    ∀ K ⊆ V, IsCompact K → ∃ r : ℝ, ∀ᶠ j in atTop, ∀ w ∈ K,
      riemannianEDistOf ((X (L.subsequence (ξ j))).data.S.base.metric
          (X (L.subsequence (ξ j))).time)
        (X (L.subsequence (ξ j))).data.basepoint (L.chart (ξ j) w) < ENNReal.ofReal r

/-! ## (B3) and the parent -/

/-- **(B3) over (B3a).** (B3a) gives a final-time radius `r`, and (B3b) along the rows
`X ∘ L.subsequence ∘ ξ` captures that ball in `ψᵢ(B̄(0, 2 max r 0)) ⊆ ψᵢ(B(0, 2 max r 0 + 1))`. -/
theorem weakBckwdsDevEvolvedAnchor_of_dist (h3a : WeakBckwdsDevEvolvedDistStatement.{u} E) :
    WeakBckwdsDevEvolvedAnchorStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L R x' hdist ξ hξ x₀ z hz hch V hVo hVc hx₀ hcl
    hdrift K hK hKc
  obtain ⟨r, hr⟩ := h3a n hdim h2n Y X D ε y U ψ hrows t ht L R x' hdist ξ hξ x₀ z hz hch V
    hVo hVc hx₀ hcl hdrift K hK hKc
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have hcap := (hrows.charts.comp hσ).eventually_capture hdim (by omega)
    (le_max_right r 0)
  refine ⟨2 * max r 0 + 1, ?_⟩
  filter_upwards [hr, hcap] with j hj hc w hw
  obtain ⟨v, hv, hψ⟩ := hc _ ((hj w hw).trans_le
    (ENNReal.ofReal_le_ofReal (le_max_left r 0)))
  exact ⟨v, Metric.closedBall_subset_ball (by linarith) hv, hψ⟩

/-- **(3B) `WeakBckwdsDevEvolvedChartsStatement` over (B2), (B3a) and (B5).** (B1) is
`weakBckwdsDevSlabDrift`; (B3) is `weakBckwdsDevEvolvedAnchor_of_dist`. -/
theorem weakBckwdsDevEvolvedCharts_of_dist
    (h2 : WeakBckwdsDevFinalSliceConvergesStatement.{u} E)
    (h3a : WeakBckwdsDevEvolvedDistStatement.{u} E)
    (h5 : WeakBckwdsDevChartTransferStatement.{u} E) :
    WeakBckwdsDevEvolvedChartsStatement.{u} E :=
  weakBckwdsDevEvolvedCharts_of_open h2 (weakBckwdsDevEvolvedAnchor_of_dist h3a) h5

end RicciFlow.Bamler.Structure
