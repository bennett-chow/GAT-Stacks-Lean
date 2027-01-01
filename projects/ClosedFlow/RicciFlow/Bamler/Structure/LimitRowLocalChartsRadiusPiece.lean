/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLocalCharts

/-! # The per-chart curvature-radius floor over two chartwise children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21(a)), in atlas form.

`limitRowLocalChartsRadiusFloor_of_children` proves `LimitRowLocalChartsRadiusFloorStatement E`
(`LimitRowLocalCharts.lean`) over two children about one atlas member `K` of the window family
along `τ`, with domain `W_K = lrglChartDom K` and local maps `ψ_k = lrglMap K k`:

* `LimitRowLocalChartsRadiusCaptureStatement` (ball capture along static worldlines): for a
  compact `L ⊆ W_K` there are a compact `L' ⊆ W_K` and `ρ > 0` such that, for large `k`, every
  point `y` of the `g_k(T_k + t(x))`-ball of radius `ρ` about `ψ_k x`, `x ∈ L`, is `ψ_k x'` for
  some `x' ∈ L'` at every time `t(x') = s - T_k` with `|s - (T_k + t(x))| ≤ ρ²`;
* `LimitRowLocalChartsRadiusCurvatureStatement` (curvature bound): for a compact `L' ⊆ W_K`
  there is `A` with `|Rm_{g_k(T_k + t(x'))}|(ψ_k x') ≤ A` on `L'` for large `k`.

*The assembly* (proved here): with `r = min(ρ, 1/(max(A, 0) + 1))` one has `r ≤ ρ` and
`r⁻² ≥ r⁻¹ ≥ max(A, 0) + 1 > A`. For `x ∈ L`, `|s - (T_k + t(x))| ≤ r²` and
`d_{g_k(T_k + t(x))}(ψ_k x, y) < r`, the capture child writes `(y, s) = (ψ_k x', T_k + t(x'))`
with `x' ∈ L'`, and the curvature child bounds `|Rm|(y, s) ≤ A ≤ r⁻²`; so `r` is an admissible
curvature radius at `(ψ_k x, T_k + t(x))`.

*Why the children are true.* Take `k` past the embedding threshold of `K`
(`ConvergenceChart.eventually_embedding`). The stage chart of `K` read in the row manifold is
static in time (`LimitRow.eventually_windowRegularChart_slice_eq`) and its slices are isometric
immersions of the stage metrics into `g_k(T_k + ·)` (Myers–Steenrod, as in
`lrglRead_eventuallyEq_static`), so `Φ_k = slice ∘ toCarrier k` is an injective local
diffeomorphism of the limit chart manifold into `M_k`, independent of the time, pulling `g_k`
back to metrics `C²`-close to `g^∞` on compacta, uniformly on compact time windows
(`ConvergenceChart.metric_tendsto`). *Capture*: `L` lies in the image of `Q × [α, β]`, `Q`
compact in the limit chart manifold and `[α, β]` interior to the chart times; thicken to a
compact neighbourhood `Q'` of `Q` and a window `[α - η, β + η]`, and let `L'` be the image of
`Q' × [α - η, β + η]`. Since `Φ_k^* g_k ≥ g^∞ / 4` on `Q'`, a `g_k`-curve from `Φ_k q`, `q ∈ Q`,
of length `< ρ` (with `ρ` below a quarter of the `g^∞`-distance from `Q` to the boundary of
`Q'`, and `ρ² ≤ η`) cannot leave the open embedded image `Φ_k(int Q')`; so the ball lies in
`Φ_k(Q')`, and the static time read gives the time-`s` points. *Curvature*: by the isometry,
`|Rm_{g_k}|(Φ_k q, T_k + t) = |Rm_{Φ_k^* g_k(t)}|(q)` (`curvDerivNorm_localPullMetric`); the
limit curvature is bounded on the compact `Q' × [α - η, β + η]`, and `C²`-closeness bounds the
pulled-back curvature by `4(C + 1)` (as in
`MetricCPConvergenceOn.eventually_curvDerivNorm_zero_le`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The two children -/

variable (E) in
/-- **Child (ball capture along static worldlines).** For an atlas member `K` of the window
family along `τ` and a compact `L ⊆ W_K`, there are a compact `L' ⊆ W_K` and `ρ > 0` such that,
for large `k`, for `x ∈ L`, every time `s` with `|s - (T_k + t(x))| ≤ ρ²` and every point `y` of
the `g_k(T_k + t(x))`-ball of radius `ρ` about `ψ^K_k x`, there is `x' ∈ L'` with
`t(x') = s - T_k` and `ψ^K_k x' = y` (see the module docstring). -/
def LimitRowLocalChartsRadiusCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ τ : ℕ → ℕ, StrictMono τ →
      ∀ K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
        ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0),
      ∀ L : Set R.flow.SpaceTime, IsCompact L → L ⊆ lrglChartDom K →
        ∃ L' : Set R.flow.SpaceTime, IsCompact L' ∧ L' ⊆ lrglChartDom K ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop, ∀ x ∈ L, ∀ s : ℝ,
          |s - ((Z (φ (τ k + M))).T + (x.time : ℝ))| ≤ ρ ^ 2 →
          ∀ y : (Z (φ (τ k + M))).M,
            riemannianEDistOf (I := 𝓘(ℝ, E))
              ((Z (φ (τ k + M))).S.base.metric ((Z (φ (τ k + M))).T + (x.time : ℝ)))
              (lrglMap K k x) y < ENNReal.ofReal ρ →
            ∃ x' ∈ L', (x'.time : ℝ) = s - (Z (φ (τ k + M))).T ∧ lrglMap K k x' = y

variable (E) in
/-- **Child (curvature bound on compacta).** For an atlas member `K` of the window family along
`τ` and a compact `L' ⊆ W_K`, there is `A` with `|Rm_{g_k(T_k + t(x))}|(ψ^K_k x) ≤ A` for
`x ∈ L'`, for large `k` (Theorem 9.21(a) at order `2`; see the module docstring). -/
def LimitRowLocalChartsRadiusCurvatureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ τ : ℕ → ℕ, StrictMono τ →
      ∀ K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
        ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0),
      ∀ L' : Set R.flow.SpaceTime, IsCompact L' → L' ⊆ lrglChartDom K →
        ∃ A : ℝ, ∀ᶠ k in atTop, ∀ x ∈ L',
          Real.sqrt (normSq0S
            ((Z (φ (τ k + M))).S.base.metric ((Z (φ (τ k + M))).T + (x.time : ℝ)))
            (lrglMap K k x) 4
            ((Z (φ (τ k + M))).S.base.rm04 ((Z (φ (τ k + M))).T + (x.time : ℝ))
              (lrglMap K k x))) ≤ A

/-! ## The assembly -/

/-- `r = min(ρ, 1/(max(A, 0) + 1))` is positive, at most `ρ`, and `A ≤ r⁻²`. -/
theorem radiusFloor_choice {ρ A : ℝ} (hρ : 0 < ρ) :
    0 < min ρ (1 / (max A 0 + 1)) ∧ min ρ (1 / (max A 0 + 1)) ≤ ρ ∧
      A ≤ (min ρ (1 / (max A 0 + 1)))⁻¹ ^ 2 := by
  set B := max A 0 + 1 with hB
  have hB1 : 1 ≤ B := by have := le_max_right A 0; linarith
  have hAB : A ≤ B := by have := le_max_left A 0; linarith
  set r := min ρ (1 / B) with hr
  have hr0 : 0 < r := lt_min hρ (by positivity)
  have hrB : r ≤ 1 / B := min_le_right _ _
  have hBr : B ≤ r⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hr0]
    simpa [one_div] using hrB
  have h1 : 1 ≤ r⁻¹ := hB1.trans hBr
  refine ⟨hr0, min_le_left _ _, ?_⟩
  nlinarith

/-- **The per-chart curvature-radius floor over its two children** (Bamler II Theorem 9.21(a);
see the module docstring). -/
theorem limitRowLocalChartsRadiusFloor_of_children
    (hcap : LimitRowLocalChartsRadiusCaptureStatement.{u} E)
    (hcurv : LimitRowLocalChartsRadiusCurvatureStatement.{u} E) :
    LimitRowLocalChartsRadiusFloorStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS τ hτ K L hL hLW
  obtain ⟨L', hL', hL'W, ρ, hρ, hball⟩ := hcap Y Z hlim φ R C hZ a M hlt hS τ hτ K L hL hLW
  obtain ⟨A, hA⟩ := hcurv Y Z hlim φ R C hZ a M hlt hS τ hτ K L' hL' hL'W
  obtain ⟨hr0, hrρ, hAr⟩ := radiusFloor_choice (A := A) hρ
  set r := min ρ (1 / (max A 0 + 1)) with hr
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hball, hA] with k hk hkA
  intro x hx
  have hadm : IsCurvatureRadius (Z (φ (τ k + M))).S (lrglMap K k x)
      ((Z (φ (τ k + M))).T + (x.time : ℝ)) r := by
    refine ⟨hr0, fun s _ hst y hy => ?_⟩
    have hsq : r ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr0.le hrρ 2
    obtain ⟨x', hx', ht', rfl⟩ := hk x hx s (hst.trans hsq) y
      (hy.trans_le (ENNReal.ofReal_le_ofReal hrρ))
    have hs : s = (Z (φ (τ k + M))).T + (x'.time : ℝ) := by rw [ht']; ring
    subst hs
    exact (hkA x' hx').trans hAr
  exact hadm.le_radius

end RicciFlow.Bamler.Structure
