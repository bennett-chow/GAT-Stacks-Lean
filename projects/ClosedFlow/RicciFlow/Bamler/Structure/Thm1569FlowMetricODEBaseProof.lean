/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowMetricODEProof
import RicciFlow.Bamler.MetricFlow.SliceMetric

/-! # Theorem 15.69, (fg-base): split into a chart derivative and the soliton identity (J784)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, (15.70) (l.5585), proof
l.5730–5732.

`Thm1569FlowMetricODEBaseStatement` (`Thm1569FlowMetricODEProof.lean`) asks for
`y'(t) = y(t)/t` at the base time of a coherent family `Ψ_σ : ℛ_t → ℛ_σ` along flow lines of
`∂_𝔱 - ∇f`, where `y(σ) = g_σ(dΨ_σ v, dΨ_σ w)`. It is closed here in
`thm1569FlowMetricODEBase_of_children` over two children, of which (fg-sol) is proved here:

* (fg-chart, open) `Thm1569FlowMetricChartDerivStatement`: in a regular chart `c` at `z` with
  `t` an open chart time, `y'(t) = -2 Ric(G_t)(u, u') - 2 ∇²_{G_t} f_t (u, u')`, with `u, u'` the
  chart vectors of `v, w` and `f_t` the chart potential (`hessFun`, no `hessTensorAt`).
* (fg-sol, proved: `thm1569SolitonChartHess`) `Thm1569SolitonChartHessStatement`: the soliton
  identity (15.70) read with `hessFun`: `-2 Ric(G_s)(u, u') - 2 ∇²f_s (u, u') = G_s(u, u')/s` at
  chart times `s < 0` (`hessTensorAt_apply` is `rfl`, so no smoothness is needed).

## The argument (proved here)

`Ψ_t = id` (the flow line through `z` meets the slice at `t` at `z`), so
`y(t) = g_t(z)(v, w) = G_t(a)(u, u')` (`inner_sliceMetric_toSliceManifold`), and (fg-chart) with
(fg-sol) at `s = t` gives `y'(t) = G_t(a)(u, u')/t = y(t)/t`.

The closed (fg-base), (FG-ode) and (FM-g) over (fg-chart) alone are
`thm1569FlowMetricODEBase_of_chartDeriv`, `thm1569FlowMetricODE_of_chartDeriv` and
`thm1569FlowMapMetric_of_chartDeriv`. The Lie-derivative core of (fg-chart) is the same
computation as the chart-free (A-i-1) `Thm1569FlowMetricLieStatement`
(`Thm1569FlowMetricDerivSplit.lean`, for `(V, V)`; polarise for `(u, u')`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(fg-chart) The base-time derivative of the pulled-back metric, in a chart** (TeX l.5585,
(15.70); proof of Theorem 15.69). In the setting of `Thm1569FlowMetricODEBaseStatement`, there is
a regular chart `c` with `t ∈ c.openTimes`, `dim c = n`, a chart point `a` with `ι_t(a) = z`
(`ι_t = c.toSliceManifold`) and chart vectors `u, u'` with `dι_t u = v`, `dι_t u' = w`, such that
`y(σ) = g_σ(dΨ_σ v, dΨ_σ w)` has derivative `-2 Ric(G_t)(u, u') - 2 ∇²_{G_t} f_t(u, u')` at `t`,
with `G = c.metric` and `f_t = c.chartValue f t` the chart potential.

*Why true.* `z` lies in the image of the slice map of some chart (definition of the slice
manifold), and `ι_t` is a local diffeomorphism, so `a, u, u'` exist. With `Θ_σ` the chart flow of
`X_σ = -∇_{G_σ} f_σ` from time `t` (`exists_smooth_timeDependent_localFlow_fd`, as in
`thm1569FlowSmoothLocal`), uniqueness of flow lines (`thm1569_flowLine_eqOn`) gives
`Ψ_σ ∘ ι_t = ι_σ ∘ Θ_σ` near `a` for `σ` near `t`, so (`inner_sliceMetric_toSliceManifold`)
`y(σ) = G_σ(Θ_σ a)(DΘ_σ u, DΘ_σ u')` near `t`. Differentiating at `σ = t` (`Θ_t = id`, the
variational equation `∂_σ DΘ_σ|_t = DX_t`):
`y'(t) = ∂_σ G(u, u') + (L_X G_t)(u, u')`, with `∂_σ G = -2 Ric` (`c.isRicciFlowOn.equation`,
`t` interior) and `L_{-∇f} G = -2 ∇²f` (`hessFun_eq_chartForm_at`). Split for the next batch:
(fg-1u) the local agreement `Ψ_σ ∘ ι_t = ι_σ ∘ Θ_σ`, ~60 lines; (fg-1) the generic chart
Lie-derivative formula for a smooth time-dependent metric and field, ~100 lines; transport and
Ricci flow equation, ~40 lines. -/
def Thm1569FlowMetricChartDerivStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ → Thm1569Complete R.flow n x₀ →
        ∀ t : ℝ, t < 0 →
        ∀ Ψ : ∀ σ : ℝ, σ < 0 → SliceManifold R.flow t n → SliceManifold R.flow σ n,
          Thm1569FlowFamilyLines R n x₀ t Ψ →
          (∀ (σ : ℝ) (hσ : σ < 0), ContMDiff (𝓡 n) (𝓡 n) ∞ (Ψ σ hσ)) →
          ∀ (z : SliceManifold R.flow t n) (v w : TangentSpace (𝓡 n) z),
            ∃ (c : R.flow.RegularChart) (htc : t ∈ c.openTimes) (hn : c.dim = n)
              (a : c.Carrier) (u u' : TangentSpace (𝓡 c.dim) a),
              c.toSliceManifold htc hn a = z ∧
              mfderiv (𝓡 c.dim) (𝓡 n) (c.toSliceManifold htc hn) a u = v ∧
              mfderiv (𝓡 c.dim) (𝓡 n) (c.toSliceManifold htc hn) a u' = w ∧
              HasDerivAt (thm1569FlowMetricValue R n t Ψ z v w)
                (-2 * ricciTensor (c.metric t) a u u' -
                  2 * hessFun (c.metric t) (c.chartValue (thm1569Potential R.flow n x₀) t) a u u')
                t

variable (E) in
/-- **(fg-sol) The soliton identity (15.70) with `hessFun`** (TeX l.5585). In the setting of
Theorem 15.69, in every regular chart `c` at an open chart time `s < 0`,
`-2 Ric(G_s)(u, u') - 2 ∇²_{G_s} f_s(u, u') = G_s(u, u')/s`, with `f_s = c.chartValue f s`.

*Why true.* `Thm1569SolitonEq` (`τ = 𝔱(x₀) - s = -s`) gives `Ric + ∇²f - G/(2τ) = 0` at every
chart point, with `∇²f` as `hessTensorAt` of `q ↦ f(c(q, s))`, which is `c.chartValue f s` since
`s ∈ c.times`. The potential is smooth on the regular part (`thm1569_chartWindow`), so
`hessTensorAt` agrees with `hessFun` (`hessFun_eq_chartForm_at`, J758); evaluate at `(u, u')`
(`metricRicciAt` is `ricciTensor`, `metricTensor0S` is the inner product) and multiply by `-2`:
`-2 Ric - 2∇²f = -G/τ = G/s`. Est. 40–80 lines. -/
def Thm1569SolitonChartHessStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ →
        ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.openTimes → s < 0 →
          ∀ (a : c.Carrier) (u u' : TangentSpace (𝓡 c.dim) a),
            -2 * ricciTensor (c.metric s) a u u' -
                2 * hessFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) a u u' =
              (c.metric s).inner a u u' / s

/-- **(fg-sol) proved**: (15.70) at `(u, u')` (`hessTensorAt_apply`, `metricTensor0S_apply`,
`metricRicciAt_apply_eq_ricciTensor`); `f(c(·, s)) = c.chartValue f s` since `s ∈ c.times`. -/
theorem thm1569SolitonChartHess {n Δ : ℕ} : Thm1569SolitonChartHessStatement.{u} E n Δ := by
  intro _ _ _ _ Y Z _ φ R C _ _ x₀ hx₀ _ _ hsol c s hs hs0 a u u'
  have hf : (fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨s, hs.1⟩))) =
      c.chartValue (thm1569Potential R.flow n x₀) s := by
    funext q
    rw [RegularChart.chartValue, dite_eq_left hs.1]
  rw [← hf]
  have hsolV := congrArg (fun T => T (vec2 u u')) (hsol c s hs (by rw [hx₀]; exact hs0) a)
  simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
    metricTensor0S_apply, metricRicciAt_apply_eq_ricciTensor, hessTensorAt_apply,
    smul_eq_mul] at hsolV
  change ricciTensor (c.metric s) a u u' +
      hessFun (c.metric s)
        (fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨s, hs.1⟩))) a u u' -
      1 / (2 * ((x₀.time : ℝ) - s)) * (c.metric s).inner a u u' = 0 at hsolV
  rw [hx₀] at hsolV
  have hk : 1 / (2 * ((0 : ℝ) - s)) = -(1 / (2 * s)) := by rw [zero_sub, mul_neg, div_neg]
  linear_combination (-2) * hsolV - 2 * (c.metric s).inner a u u' * hk

/-- **(fg-base) over (fg-chart) and (fg-sol).** `Ψ_t = id`, so `y(t) = G_t(a)(u, u')` by the
pullback identity of slice maps, and the chart derivative is `G_t(a)(u, u')/t` by the soliton
identity. -/
theorem thm1569FlowMetricODEBase_of_children {n Δ : ℕ}
    (hchart : Thm1569FlowMetricChartDerivStatement.{u} E n Δ)
    (hsoliton : Thm1569SolitonChartHessStatement.{u} E n Δ) :
    Thm1569FlowMetricODEBaseStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp t ht Ψ hfam hsm
    z v w
  obtain ⟨c, htc, hcn, a, u, u', hz, hu, hu', hder⟩ :=
    hchart hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp t ht Ψ hfam hsm z v w
  have hid := hsoliton hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol c t htc ht a u u'
  have hΨt : Ψ t ht = id := funext fun z' => by
    obtain ⟨γ, hγt, hγs, -⟩ := hfam z'
    exact SliceManifold.ext (Subtype.ext ((hγs t ht).symm.trans hγt))
  subst hz hu hu'
  have hy : thm1569FlowMetricValue R n t Ψ (c.toSliceManifold htc hcn a)
      (mfderiv (𝓡 c.dim) (𝓡 n) (c.toSliceManifold htc hcn) a u)
      (mfderiv (𝓡 c.dim) (𝓡 n) (c.toSliceManifold htc hcn) a u') t =
      (c.metric t).inner a u u' := by
    rw [thm1569FlowMetricValue, dite_eq_left ht, hΨt, mfderiv_id]
    exact RegularChart.inner_sliceMetric_toSliceManifold c htc hcn a u u'
  rw [hy, ← hid]
  exact hder

/-- **(fg-base) over (fg-chart) alone**: (fg-sol) is `thm1569SolitonChartHess`. -/
theorem thm1569FlowMetricODEBase_of_chartDeriv {n Δ : ℕ}
    (hchart : Thm1569FlowMetricChartDerivStatement.{u} E n Δ) :
    Thm1569FlowMetricODEBaseStatement.{u} E n Δ :=
  thm1569FlowMetricODEBase_of_children hchart thm1569SolitonChartHess

/-- **(FG-ode) over (fg-chart)** (`thm1569FlowMetricODE_of_base`). -/
theorem thm1569FlowMetricODE_of_chartDeriv {n Δ : ℕ}
    (hchart : Thm1569FlowMetricChartDerivStatement.{u} E n Δ) :
    Thm1569FlowMetricODEStatement.{u} E n Δ :=
  thm1569FlowMetricODE_of_base (thm1569FlowMetricODEBase_of_chartDeriv hchart)

/-- **(FM-g) over (fg-chart)**: (FM-s) is proved (`thm1569FlowMapSmooth`, J768). -/
theorem thm1569FlowMapMetric_of_chartDeriv {n Δ : ℕ}
    (hchart : Thm1569FlowMetricChartDerivStatement.{u} E n Δ) :
    Thm1569FlowMapMetricStatement.{u} E n Δ :=
  thm1569FlowMapMetric_of_children thm1569FlowMapSmooth
    (thm1569FlowMetricODE_of_chartDeriv hchart)

end RicciFlow.Bamler.Structure
