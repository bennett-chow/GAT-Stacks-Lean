/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ModelManifoldSplit

/-! # Theorem 15.69, (FM-g): the flow map scales the metric (J769)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, (15.70) (l.5585) and the
structure clause `g_t = |t| g∞` (l.5596), proof l.5730–5732.

`Thm1569FlowMapMetricStatement` (`Thm1569ModelManifoldSplit.lean`) is closed here in
`thm1569FlowMapMetric_of_children` over

* `Thm1569FlowMapSmoothStatement` (FM-s, J768): maps along flow lines of `∂_𝔱 - ∇f` are smooth;
* `Thm1569FlowMetricODEStatement` (FG-ode, below): along a coherent family `Ψ_σ : ℛ_t → ℛ_σ`
  (`σ < 0`) following flow lines of `∂_𝔱 - ∇f`, the scalar
  `y(σ) = g_σ(dΨ_σ v, dΨ_σ w)` satisfies `y'(σ) = y(σ)/σ`.

## The argument (proved here)

Given `Φ : ℛ_t → ℛ_s` along flow lines `γ_z` (one chosen per `z`, `Thm1569FlowMapLines`), put
`Ψ_σ z := γ_z(σ)` (a point of the slice manifold at `σ`, `thm1569_exists_sliceManifold_coe`).
Then `Ψ_t = id`, `Ψ_s = Φ`, each `Ψ_σ` is along flow lines, hence smooth (FM-s), the family is
coherent, and (FG-ode) gives `y' = y/σ` on `(-∞, 0)`. The scalar ODE
(`thm1569_eq_div_mul_of_hasDerivAt`, (fg-2)) gives `y(s) = (s/t) y(t)`, which is the claim
since `y(t) = g_t(v, w)` (`mfderiv id = id`) and `y(s) = g_s(dΦ v, dΦ w)`.

## Check of the child (Gaussian test)

`ℝⁿ`, `x₀ = (0, 0)`, `f = |x|²/(4τ)`, `τ = -σ`: `Ψ_σ(x) = (σ/t)^{1/2} x`,
`y(σ) = (σ/t) ⟨v, w⟩`, `y'(σ) = ⟨v, w⟩/t = y(σ)/σ`. In general
`∂_σ(Ψ_σ^* g_σ) = Ψ_σ^*(∂_σ g + L_{-∇f} g) = Ψ_σ^*(-2Ric - 2∇²f) = Ψ_σ^*(-g/τ) = Ψ_σ^* g_σ / σ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (fg-2) The scalar ODE `y' = y/σ` -/

/-- **(fg-2)** If `y' = y/σ` on `(-∞, 0)`, then `y(s) = (s/t) y(t)` for `t, s < 0`: the
quotient `y(σ)/σ` has derivative `0` on the connected open set `(-∞, 0)`. -/
theorem thm1569_eq_div_mul_of_hasDerivAt {y : ℝ → ℝ} {t s : ℝ} (ht : t < 0) (hs : s < 0)
    (hy : ∀ σ < 0, HasDerivAt y (y σ / σ) σ) : y s = s / t * y t := by
  have hq : ∀ σ ∈ Iio (0 : ℝ), HasDerivAt (fun σ => y σ / σ) 0 σ := by
    intro σ hσ
    have hσ0 : σ ≠ 0 := (show σ < 0 from hσ).ne
    have h := (hy σ hσ).div (hasDerivAt_id' (x := σ)) hσ0
    refine h.congr_deriv ?_
    have e : y σ / σ * σ = y σ := div_mul_cancel₀ (y σ) hσ0
    simp only [e, mul_one, sub_self, zero_div]
  have hc : y s / s = y t / t :=
    isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
      (fun σ hσ => (hq σ hσ).differentiableAt.differentiableWithinAt)
      (fun σ hσ => (hq σ hσ).deriv) hs ht
  have hs0 : s ≠ 0 := hs.ne
  have ht0 : t ≠ 0 := ht.ne
  rw [div_eq_div_iff hs0 ht0] at hc
  rw [div_mul_eq_mul_div, eq_div_iff ht0, hc]
  ring

/-! ## Points of the slice manifold -/

/-- **A regular space-time point at a negative time is a point of the `n`-dimensional slice
manifold** (space-time form of `thm1569_exists_sliceManifold_toSlice`). -/
theorem thm1569_exists_sliceManifold_coe [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (hW : Thm1569WindowSetting Z φ R C)
    {n : ℕ} (hn : Module.finrank ℝ E = n) {σ : ℝ} (hσ : σ < 0) (x : R.flow.SpaceTime)
    (hxt : (x.time : ℝ) = σ) (hx : x ∈ R.flow.regularPart) :
    ∃ w : SliceManifold R.flow σ n, ((w : R.flow.regularPart) : R.flow.SpaceTime) = x := by
  obtain ⟨⟨σ', hσ'⟩, p⟩ := x
  change σ' = σ at hxt
  subst hxt
  obtain ⟨w, hw⟩ := thm1569_exists_sliceManifold_toSlice hlim hZ hW hn hσ' hσ p hx
  exact ⟨w, (SliceManifold.toSlice_eq_iff hσ' w p).1 hw⟩

/-! ## The child (FG-ode) -/

/-- The scalar `y(σ) = g_σ(dΨ_σ v, dΨ_σ w)` at `Ψ_σ z` of a family `Ψ_σ : ℛ_t → ℛ_σ`, `σ < 0`
(`0` at `σ ≥ 0`). -/
def thm1569FlowMetricValue (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (n : ℕ) (t : ℝ)
    (Ψ : ∀ σ : ℝ, σ < 0 → SliceManifold R.flow t n → SliceManifold R.flow σ n)
    (z : SliceManifold R.flow t n) (v w : TangentSpace (𝓡 n) z) (σ : ℝ) : ℝ :=
  if hσ : σ < 0 then
    (SliceManifold.metric R.flow σ n).inner (Ψ σ hσ z) (mfderiv (𝓡 n) (𝓡 n) (Ψ σ hσ) z v)
      (mfderiv (𝓡 n) (𝓡 n) (Ψ σ hσ) z w)
  else 0

/-- `Ψ_σ : ℛ_t → ℛ_σ` (`σ < 0`) is a coherent family along flow lines of `∂_𝔱 - ∇f`: through
every `z` passes one flow line `γ`, defined at all negative times, with `γ(σ) = Ψ_σ z`. -/
def Thm1569FlowFamilyLines (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (n : ℕ)
    (x₀ : R.flow.SpaceTime) (t : ℝ)
    (Ψ : ∀ σ : ℝ, σ < 0 → SliceManifold R.flow t n → SliceManifold R.flow σ n) : Prop :=
  ∀ z : SliceManifold R.flow t n, ∃ γ : ℝ → R.flow.SpaceTime,
    γ t = ((z : R.flow.regularPart) : R.flow.SpaceTime) ∧
    (∀ (σ : ℝ) (hσ : σ < 0), γ σ = ((Ψ σ hσ z : R.flow.regularPart) : R.flow.SpaceTime)) ∧
    Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (thm1569Neg R).times

variable (E) in
/-- **(FG-ode) The pulled-back metric along the flow solves `y' = y/σ`** (TeX l.5585, (15.70)).
In the setting of `Thm1569FlowMapMetricStatement`, for `t < 0` and a coherent family of smooth
maps `Ψ_σ : ℛ_t → ℛ_σ` (`σ < 0`) along flow lines of `∂_𝔱 - ∇f`, the scalar
`y(σ) = g_σ(dΨ_σ v, dΨ_σ w)` has derivative `y(σ)/σ` at every `σ < 0`.

*Why true.* Fix `σ₀ < 0` and a regular chart `c` around `Ψ_{σ₀} z` with `σ₀` an interior chart
time. In `c`, flow lines are integral curves of the smooth time-dependent field `-∇_{g_σ} f`
(`Thm1569IsFlowLine`), so (uniqueness of flow lines: `thm1569_flowLine_eqOn`,
`Thm1569SurvivorsOpenProof.lean`) near `z` and for `σ` near `σ₀`, `Ψ_σ = Θ_{σ₀→σ} ∘ Ψ_{σ₀}`
with `Θ` the chart flow, and `dΨ_σ = dΘ_{σ₀→σ} ∘ dΨ_{σ₀}`. The variational equation of `Θ` gives
`∂_σ|_{σ₀} (Θ^* g_σ)(u, u') = (∂_σ g + L_{-∇f} g)(u, u') = (-2Ric - 2∇²f)(u, u')` (Ricci flow in
the chart, Definition 9.11 (2); `L_{∇f} g = 2∇²f` in coordinates), which by `Thm1569SolitonEq`
(`𝔱(x₀) = 0`, `τ = -σ₀`) is `-g(u, u')/τ = g(u, u')/σ₀`. The slice metric is the chart metric
transported by `ι_c` (`SliceManifold.inner_metric_eq`). Est. 150–250 lines; split:
(fg-1) the chart Lie-derivative formula `∂_σ(Θ^* G_σ) = Θ^*(∂_σ G - 2 hessFun f)` for
`X = -grad f` (generic, `hessFun`, ~100; the bridge from `hessTensorAt` in `Thm1569SolitonEq` is
`hessFun_eq_chartForm_at`, J758); (fg-1u) local agreement `Ψ_σ = Θ_{σ₀→σ} ∘ Ψ_{σ₀}` near `z`
(uniqueness of chart integral curves, ~60); (fg-3) slice/chart transport and the soliton
identity (~60). -/
def Thm1569FlowMetricODEStatement (n Δ : ℕ) : Prop :=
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
          ∀ (z : SliceManifold R.flow t n) (v w : TangentSpace (𝓡 n) z) (σ : ℝ), σ < 0 →
            HasDerivAt (thm1569FlowMetricValue R n t Ψ z v w)
              (thm1569FlowMetricValue R n t Ψ z v w σ / σ) σ

/-! ## The glue -/

/-- **(FM-g) over (FM-s) and (FG-ode).** -/
theorem thm1569FlowMapMetric_of_children {n Δ : ℕ}
    (hFS : Thm1569FlowMapSmoothStatement.{u} E n Δ)
    (hODE : Thm1569FlowMetricODEStatement.{u} E n Δ) :
    Thm1569FlowMapMetricStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp t s ht hs Φ hlines
    _hsm z v w
  choose γ hγt hγs hγfl using hlines
  have hR : R.times = Iic 0 := hZ.2.1
  have hex : ∀ (σ : ℝ) (_ : σ < 0) (z' : SliceManifold R.flow t n),
      ∃ w' : SliceManifold R.flow σ n,
        ((w' : R.flow.regularPart) : R.flow.SpaceTime) = γ z' σ := by
    intro σ hσ z'
    have hσR : σ ∈ (thm1569Neg R).times :=
      show σ ∈ Iio 0 ∩ R.times from ⟨hσ, by rw [hR]; exact hσ.le⟩
    obtain ⟨h1, h2, -⟩ := hγfl z' σ hσR
    exact thm1569_exists_sliceManifold_coe hlim hZ hW hn hσ _ h1 h2
  choose Ψ hΨ using hex
  have hlinesΨ : ∀ (σ : ℝ) (hσ : σ < 0), Thm1569FlowMapLines R n x₀ t σ (Ψ σ hσ) :=
    fun σ hσ z' => ⟨γ z', hγt z', (hΨ σ hσ z').symm, hγfl z'⟩
  have hsmΨ : ∀ (σ : ℝ) (hσ : σ < 0), ContMDiff (𝓡 n) (𝓡 n) ∞ (Ψ σ hσ) := fun σ hσ =>
    hFS hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp t σ ht hσ (Ψ σ hσ)
      (hlinesΨ σ hσ)
  have hfam : Thm1569FlowFamilyLines R n x₀ t Ψ :=
    fun z' => ⟨γ z', hγt z', fun σ hσ => (hΨ σ hσ z').symm, hγfl z'⟩
  have hder := hODE hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp t ht Ψ hfam
    hsmΨ z v w
  have hy := thm1569_eq_div_mul_of_hasDerivAt ht hs hder
  have hΨt : Ψ t ht = id := funext fun z' =>
    SliceManifold.ext (Subtype.ext ((hΨ t ht z').trans (hγt z')))
  have hΨs : Ψ s hs = Φ := funext fun z' =>
    SliceManifold.ext (Subtype.ext ((hΨ s hs z').trans (hγs z')))
  simp only [thm1569FlowMetricValue, dite_eq_left ht, dite_eq_left hs] at hy
  rw [hΨt, hΨs, mfderiv_id] at hy
  exact hy

end RicciFlow.Bamler.Structure
