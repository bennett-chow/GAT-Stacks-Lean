/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowBoxOpenExpansionProof

/-! # (E1) the forward flow map of a chart flow box contracts the metric (Theorem 15.69)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724)
with (15.70) (TeX l.5585). (E1) `Thm1569FlowBoxForwardContractionStatement'`
(`Thm1569FlowBoxOpenExpansionProof.lean`) is closed here over two named children
(`thm1569FlowBoxForwardContraction'_of_children`):

* (E1-a) `Thm1569FlowBoxForwardFlowC1Statement'`: near `Φ p` the forward flow map
  `Ψ : M'_{c'} → M'_c` from `t` to `t₂` exists and is `C¹` (smooth dependence on initial data of
  the flow of the smooth time-dependent field `-∇f`, glued along `[t, t₂]` through compatible
  regular charts);
* (E1-b) `Thm1569FlowBoxForwardMetricLeStatement'`: any `C¹` forward flow map on an open set
  satisfies `Ψ^* g_{t₂} ≤ g_t` (the metric ODE `∂_s(Ψ_s^* g_s) = Ψ_s^* g_s / s` from
  `∂_s g = -2 Ric` and (15.70), so `Ψ^* g_{t₂} = (t₂/t) g_t`).

The glue only pairs the map of (E1-a) with the inequality of (E1-b).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(E1-a) the forward flow map of `∂_𝔱 - ∇f` from `t` to `t₂` is `C¹` near `Φ p`** (TeX
l.5722–5724). In the setting of (b), every `p ∈ V` has an open neighbourhood `O` of `Φ p` in
`M'_{c'}` and a map `Ψ : M'_{c'} → M'_c`, `C¹` on `O`, such that `c'(q, t)` flows forward along
`∂_𝔱 - ∇f` to `c(Ψ q, t₂)` for every `q ∈ O`.

*Why true.* `c'(Φ p, t)` flows to `c(p, t₂)` along a flow line `β` on an open `J ⊇ [t, t₂]`
(`hflow`). Cover `β([t, t₂])` by finitely many regular charts over consecutive time pieces
`[s_{k}, s_{k+1}]` (Lebesgue number on the compact `[t, t₂]`); in each chart the flow line is an
integral curve of the smooth time-dependent field `-∇_{g_s} f(·, s)`
(`thm1569_chartValue_potential_contMDiffOn`, `thm1569_potential_slice_contMDiff`), whose local
flow is smooth in the initial point (`exists_smooth_timeDependent_localFlow_fd`, or Mathlib's
`IsPicardLindelof` with `C¹` dependence). The chart transitions at the times `s_k` are smooth
(`hcompat`), so the composite `Ψ` is `C¹` near `Φ p`; its values flow to `c(Ψ q, t₂)` by
concatenating the chart flow lines (uniqueness, `thm1569_flowLine_eqOn`). Est. 150–250 lines. -/
def Thm1569FlowBoxForwardFlowC1Statement' (n Δ : ℕ) : Prop :=
  Thm1569FlowBoxSetting'.{u} E n Δ fun R x₀ t t₂ c h₂ c' h₁ V Φ =>
    ∀ p ∈ V, ∃ (O : Set c'.Carrier) (Ψ : c'.Carrier → c.Carrier), IsOpen O ∧ Φ p ∈ O ∧
      ContMDiffOn (𝓡 c'.dim) (𝓡 c.dim) 1 Ψ O ∧
      ∀ q ∈ O, Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂
        (c.toSpaceTime (Ψ q, ⟨t₂, h₂.1⟩)) (c'.toSpaceTime (q, ⟨t, h₁.1⟩))

variable (E) in
/-- **(E1-b) a `C¹` forward flow map from `t` to `t₂` contracts the metric** (TeX l.5722–5724
with (15.70), TeX l.5585). In the setting of (b), if `O ⊆ M'_{c'}` is open and
`Ψ : M'_{c'} → M'_c` is `C¹` on `O` with `c'(q, t)` flowing forward along `∂_𝔱 - ∇f` to
`c(Ψ q, t₂)` for every `q ∈ O`, then `g_{t₂}(dΨ w, dΨ w) ≤ g_t(w, w)` for `w ∈ T_q M'_{c'}`,
`q ∈ O`.

*Why true.* By uniqueness of flow lines (`thm1569FlowsTo_eq`) `Ψ` is the flow map on `O`. For
`s ∈ [t, t₂]` let `Ψ_s` be the flow map from `t` to `s` near `q` (smooth, as in (E1-a)). With
`∂_s g = -2 Ric` (`RegularChart.isRicciFlowOn`) and (15.70) `Ric + ∇²f = g/(2τ)`, `τ = -s`
(`Thm1569SolitonEq`, `x₀` at time `0`), and `L_{-∇f} g = -2∇²f`, the pull-backs
`h_s = Ψ_s^* g_s` solve `∂_s h_s = Ψ_s^*(-2 Ric - 2∇²f) = -h_s/τ = h_s / s`, so
`h_s = (s/t) g_t` and `Ψ^* g_{t₂} = (t₂/t) g_t ≤ g_t` as `t ≤ t₂ < 0` and `g_t(w, w) ≥ 0`. In
charts: the scalar `σ ↦ g_σ(dΨ_σ w, dΨ_σ w) / σ` has derivative `0` on each chart time piece
(variational equation `∂_σ dΨ_σ w = -∇_{dΨ_σ w}∇f`), and is continuous across the chart
transitions (isometries, `hcompat`). Est. 150–200 lines. -/
def Thm1569FlowBoxForwardMetricLeStatement' (n Δ : ℕ) : Prop :=
  Thm1569FlowBoxSetting'.{u} E n Δ fun R x₀ t t₂ c h₂ c' h₁ _ _ =>
    ∀ (O : Set c'.Carrier) (Ψ : c'.Carrier → c.Carrier), IsOpen O →
      ContMDiffOn (𝓡 c'.dim) (𝓡 c.dim) 1 Ψ O →
      (∀ q ∈ O, Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂
        (c.toSpaceTime (Ψ q, ⟨t₂, h₂.1⟩)) (c'.toSpaceTime (q, ⟨t, h₁.1⟩))) →
      ∀ q ∈ O, ∀ w : TangentSpace (𝓡 c'.dim) q,
        (c.metric t₂).inner (Ψ q) (mfderiv (𝓡 c'.dim) (𝓡 c.dim) Ψ q w)
            (mfderiv (𝓡 c'.dim) (𝓡 c.dim) Ψ q w) ≤
          (c'.metric t).inner q w w

/-- **(E1) over (E1-a) and (E1-b).** The `C¹` forward flow map of (E1-a) satisfies the metric
inequality of (E1-b). -/
theorem thm1569FlowBoxForwardContraction'_of_children {n Δ : ℕ}
    (hA : Thm1569FlowBoxForwardFlowC1Statement'.{u} E n Δ)
    (hB : Thm1569FlowBoxForwardMetricLeStatement'.{u} E n Δ) :
    Thm1569FlowBoxForwardContractionStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hcase hsol hsc hker hcompat t t₂ htt ht₂ c h₂
    c' h₁ V Φ hV hΦ hflow p hp
  obtain ⟨O, Ψ, hOo, hpO, hΨs, hΨfl⟩ := hA hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hcase
    hsol hsc hker hcompat t t₂ htt ht₂ c h₂ c' h₁ V Φ hV hΦ hflow p hp
  exact ⟨O, Ψ, hOo, hpO, hΨs, hΨfl, hB hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hcase
    hsol hsc hker hcompat t t₂ htt ht₂ c h₂ c' h₁ V Φ hV hΦ hflow O Ψ hOo hΨs hΨfl⟩

/-- **(b-ii) volume over (E1-a), (E1-b), (E2) and (b-ii-3).** -/
theorem thm1569FlowBoxVolume'_of_flowChildren {n Δ : ℕ}
    (hA : Thm1569FlowBoxForwardFlowC1Statement'.{u} E n Δ)
    (hB : Thm1569FlowBoxForwardMetricLeStatement'.{u} E n Δ)
    (hE2 : RiemannianEDistLocallyNonexpandingOfMetricLeStatement.{u})
    (hCoV : RiemannianVolumeLeImageOfLocallyExpandingStatement.{u}) :
    Thm1569FlowBoxVolumeStatement'.{u} E n Δ :=
  thm1569FlowBoxVolume'_of_contraction (thm1569FlowBoxForwardContraction'_of_children hA hB)
    hE2 hCoV

end RicciFlow.Bamler.Structure
