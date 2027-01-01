/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569KernelWeakLeftSplit
import RicciFlow.Bamler.Structure.LimitRowSpacetimeWholeSequencePrimeProved
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsClosed
import RicciFlow.Bamler.Structure.RowSliceGenGlueAlongTendstoStar
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed

/-! # Theorem 15.69, (15.71): the translation law (K-W-b) split (J704)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof of (15.71), l.5615–5709.

The node `Thm1569ReproducedTranslationStatement E` (`Thm1569KernelWeakLeftSplit`, J696) asks,
with `U = thm1569ReproducedValue … v`, `x₁ = c₁(p₁, s₁)`, `τ₁ = 𝔱(x₀) - s₁`, `τ₀ = 𝔱(x₀) - s₀`,
`τ₁ (∂_𝔱 - ∇f) U (x₁) = -τ₀ ∫ ((∇f·∇v - R v) K₁ + v ∂_𝔱 K₁) dg_{s₀}`.

The paper's family `u''^∞_h` (l.5617–5625) has initial value `w_h = u''^∞_h(·, h)` transported
along `∂_𝔱 - ∇f`: from `(τ∂_t - τ∇f) u'' + τ ∂_h u'' = 0` at `t = h`, the chart read
`W(p, h) = w_h(c₀(p, h))` solves `∂_h W = ∇f · ∇W` (in `g_h`) with `W(·, s₀) = v`, and by the
reproduction formula `eq_uhpp_uh_K_soliton`, `u''^∞_h(x) = ∫ W(p, h) K(x; c₀(p, h)) dg_h(p)`
(`thm1569TransportedValue`). The split:

* (K-W-T) `Thm1569ReproducedTransportExistsStatement`: a transport `W` of `v` exists
  (`Thm1569IsTransport`: method of characteristics for the smooth field `∇f` near `supp v`);
* (K-W-D) `Thm1569TransportedValueDerivStatement`: `Q(h) = u''^∞_h(x₁)` has
  `Q'(s₀) = ∫ ((∇f·∇v - R v) K₁ + v ∂_𝔱 K₁) dg_{s₀}` (differentiation under the integral,
  `∂_h dg_h = -R dg_h` in a regular chart);
* (K-W-L) `Thm1569TransportedTranslationLawStatement`: the translation law
  `τ(h) ∂_h u''^∞_h + (τ∂_t - τ∇f) u''^∞_h = 0` at `x₁`, `h = s₀`, i.e.
  `τ₁ (∂_𝔱 - ∇f) U (x₁) = -τ₀ Q'(s₀)`, over glued maps into the rows tied to the convergence
  (`LimitRowSpacetimeMapsAlong''` on a window `(a, 0)`, `a < s₀`): the row argument
  (K-W1)–(K-W5) of l.5617–5709.

The maps are obtained inside the glue from the proved `limitRowSpacetimeWholeSequence'`
(over `limitRowSpacetimeGlueAlongTendsto_of_core`, `limitRowGlueMapsCoreTendsto'`,
`limitRowGlueFloorsWorldline`), on the window `a = s₀ - 1` supplied by `Thm1569WindowSetting`;
they are not binders of the node.

## Results

* `thm1569ReproducedTranslation_of_children : Thm1569ReproducedTranslationStatement E`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

section Transport

variable {I : Set ℝ}

/-- **The limit heat flow `u''^∞_h` started at time `h`** from the chart data `W(·, h)` on the
slice `c₀(·, h)` (reproduction formula `eq_uhpp_uh_K_soliton`, TeX l.5623–5625):
`∫ W(p, h) K(x; c₀(p, h)) dg_h(p)`. At `h = s₀` with `W(·, s₀) = v` it is
`thm1569ReproducedValue … v`. -/
def thm1569TransportedValue (F : MetricFlow.{u} I) (c₀ : F.RegularChart)
    (W : ℝ → c₀.Carrier → ℝ) (h : ℝ) (x : F.SpaceTime) : ℝ :=
  ∫ p, W h p * c₀.chartValue (F.regularPartHeatKernel x) h p
    ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric h)

/-- **`W` transports `v` along `∂_𝔱 - ∇f` in the chart `c₀` near `s₀`** (TeX l.5620 at `t = h`):
`W(·, s₀) = v`; `W` is jointly smooth for `h` near `s₀`; the supports of `W(·, h)` lie in one
compact set for `h` near `s₀`; and `∂_h W(p, h) = ⟨∇f, ∇W(·, h)⟩_{g_h}(p)`, `f` the potential
of `x₀` on the slice `c₀(·, h)`. -/
def Thm1569IsTransport (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c₀ : F.RegularChart) (s₀ : ℝ) (v : c₀.Carrier → ℝ) (W : ℝ → c₀.Carrier → ℝ) : Prop :=
  W s₀ = v ∧
  (∃ O : Set ℝ, IsOpen O ∧ s₀ ∈ O ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × c₀.Carrier => W q.1 q.2)
      (O ×ˢ univ)) ∧
  (∃ L : Set c₀.Carrier, IsCompact L ∧ ∀ᶠ h in 𝓝 s₀, tsupport (W h) ⊆ L) ∧
  ∀ᶠ h in 𝓝 s₀, ∀ hh : h ∈ c₀.times, ∀ p, HasDerivAt (fun σ => W σ p)
    ((c₀.metric h).inner p
      (gradientFun (c₀.metric h) (fun q => thm1569Potential F n x₀ (c₀.toSpaceTime (q, ⟨h, hh⟩)))
        p)
      (gradientFun (c₀.metric h) (W h) p)) h

end Transport

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (K-W-T): the transport of `v` exists** (TeX l.5617–5620, the initial values of the
family `u''^∞_h`). Same setting as `Thm1569ReproducedTranslationStatement`.

*Why true:* `f` is smooth on `ℛ` (`K(x₀; ·) > 0` there), so `X_h = ∇_{g_h} f(c₀(·, h))` is a
smooth time-dependent field on the chart carrier. Let `γ_{p,h}` solve `γ' = -X_σ(γ)`,
`γ(h) = p`. For `|h - s₀| ≤ δ` the characteristics through the compact `supp v` at time `s₀`
stay in a compact `L` of the (open) carrier; put `W(p, h) = v(γ_{p,h}(s₀))` where defined and
`0` otherwise. `W` vanishes near the boundary of its domain of definition, is jointly smooth
(smooth dependence of ODE solutions), `supp W(·, h) ⊆ L`, and `W` is constant along
`(γ(σ), σ)`, which is `∂_h W = X_h · ∇W = ⟨∇f, ∇W⟩_{g_h}`. Est. 150 lines. -/
def Thm1569ReproducedTransportExistsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₀ : R.flow.RegularChart) (s₀ : ℝ), s₀ ∈ interior c₀.times → s₀ < x₀.time →
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
            ∃ Wt : ℝ → c₀.Carrier → ℝ,
              Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt

variable (E) in
/-- **Child (K-W-D): the `h`-derivative of `u''^∞_h(x₁)` at `h = s₀`** (TeX l.5709–5716, the
reading of `τ(h) ∂_h u''^∞_h` against the kernel). Same setting as
`Thm1569ReproducedTranslationStatement`; for a transport `W` of `v`,
`Q(h) = ∫ W(p, h) K(x₁; c₀(p, h)) dg_h(p)` has
`Q'(s₀) = ∫ ((∇f·∇v - R v) K₁ + v ∂_σ K(x₁; c₀(·, σ))|_{s₀}) dg_{s₀}`.

*Why true:* on `O × L` (`Thm1569IsTransport`) the integrand
`(h, p) ↦ W(p, h) K(x₁; c₀(p, h)) ρ(h, p)`, with `dg_h = ρ(h, ·) dg_{s₀}`, is jointly `C¹`
(`contMDiffOn_regularPartHeatKernel_chartProd`, `s₀ < s₁`) and supported in the compact `L`,
so `Q'(s₀)` is the integral of the `h`-derivative (`hasDerivAt_integral_mul_compact_support`
pattern); `∂_h W(·, s₀) = ⟨∇f, ∇v⟩`, `∂_h ρ(s₀, ·) = -R` (`∂_𝔱 g = -2 Ric` in a regular
chart), and the product rule gives the integrand. Est. 150 lines. -/
def Thm1569TransportedValueDerivStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time → ∀ p₁ : c₁.Carrier,
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
            deriv (fun h => thm1569TransportedValue R.flow c₀ Wt h
                (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))) s₀ =
              ∫ p, (((c₀.metric s₀).inner p
                      (gradientFun (c₀.metric s₀) (fun q => thm1569Potential R.flow
                        (Module.finrank ℝ E) x₀ (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩)))
                        p)
                      (gradientFun (c₀.metric s₀) v p) -
                    metricScalarAt (c₀.metric s₀) p * v p) *
                  c₀.chartValue (R.flow.regularPartHeatKernel
                    (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))) s₀ p +
                v p * deriv (fun σ => c₀.chartValue (R.flow.regularPartHeatKernel
                  (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))) σ p) s₀)
                ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)

variable (E) in
/-- **Child (K-W-L): the translation law `τ(h) ∂_h u''^∞_h + (τ∂_t - τ∇f) u''^∞_h = 0` at `x₁`,
`h = s₀`, from the rows** (TeX l.5617–5709). Same setting as
`Thm1569ReproducedTranslationStatement`, together with a window `(a, 0)`, `a < s₀`, with its
tail `M` and `Setting`, and glued maps `D` into the rows tied to the convergence
(`LimitRowSpacetimeMapsAlong''` along the whole sequence). For a transport `W` of `v`:
`τ₁ (∂_σ U(c₁(p₁, σ))|_{s₁} - ∇f · ∇U (x₁)) = -τ₀ Q'(s₀)`, `Q(h) = u''^∞_h(x₁)`.

*Why true* (split again at the row level along the paper):
* (K-W1) l.5617–5625: through `D`, transplant `W(·, h)` to row data `wⁱ_h` transported along
  `∂_t - ∇fᵢ`; row heat flows `u''ⁱ_h = P_{Tᵢ + h, ·} wⁱ_h` (`kernelEvolution`) converge locally
  smoothly to `u''^∞_h = thm1569TransportedValue … W h` (`joint_metric`, `time_vector`, kernel
  convergence); est. 150.
* (K-W2) l.5626–5633: `□(τ(h) ∂_h u''ⁱ) = 0`, `□((τ∂_t - τ∇fᵢ) u''ⁱ) =
  (2τ Ric + 2τ∇²fᵢ - g)·∇²u''ⁱ - ∇□(τfᵢ)·∇u''ⁱ`, zero initial value, hence the `L¹(dνⁱ_{t₁})`
  bound `eq_diff_i_integral_soliton`; est. 120.
* (K-W3) l.5634–5648: the first error term `→ 0` (Case (b): row soliton defect `→ 0`;
  `∫∫ 2|∇²u''|² dν ≤ ∫ |∇u''|² dν_h`); est. 100.
* (K-W4) l.5650–5705 (the Claim): `∫∫ ∇□(τfᵢ)·∇u''ⁱ dνⁱ → 0` (`eq_nab_f_4_bound_special`,
  `|∇u''| ≤ C`, Perelman's `wᵢ ≤ 0`, `□*(wᵢvᵢ) ≤ 0`); est. 150.
* (K-W5) l.5707–5709: the limit passage from `L¹(dνⁱ_{t₁})` and local smooth convergence
  (`density_lower`) to the pointwise law at `x₁ ∈ ℛ*` (`ℛ ⊆ ℛ*` at window times), with
  `u''^∞_{s₀} = U` (as `W(·, s₀) = v`); est. 120. -/
def Thm1569TransportedTranslationLawStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time → ∀ p₁ : c₁.Carrier,
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ (a : ℝ) (M : ℕ), a < s₀ → (∀ k, (Z (φ (k + M))).shiftStart < a) →
          Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
            (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
          ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
            (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
            (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
          LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat id →
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
            ((x₀.time : ℝ) - s₁) *
              (deriv (fun σ => c₁.chartValue
                  (thm1569ReproducedValue R.flow c₀ (interior_subset h₀) v) σ p₁) s₁ -
                (c₁.metric s₁).inner p₁
                  (gradientFun (c₁.metric s₁) (fun q => thm1569Potential R.flow
                    (Module.finrank ℝ E) x₀ (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) p₁)
                  (gradientFun (c₁.metric s₁) (fun q => thm1569ReproducedValue R.flow c₀
                    (interior_subset h₀) v (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) p₁)) =
            -(((x₀.time : ℝ) - s₀) *
              deriv (fun h => thm1569TransportedValue R.flow c₀ Wt h
                (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))) s₀)

/-- **(K-W-b) over (K-W-T), (K-W-D), (K-W-L).** The window `a = s₀ - 1` and its tail come from
`Thm1569WindowSetting`; the tied glued maps from the proved whole-sequence principle
`limitRowSpacetimeWholeSequence'`; a transport `W` of `v` from (K-W-T). Then (K-W-L) gives
`τ₁ (∂_𝔱 - ∇f) U (x₁) = -τ₀ Q'(s₀)` and (K-W-D) computes `Q'(s₀)`. -/
theorem thm1569ReproducedTranslation_of_children
    (hT : Thm1569ReproducedTransportExistsStatement.{u} E)
    (hD : Thm1569TransportedValueDerivStatement.{u} E)
    (hL : Thm1569TransportedTranslationLawStatement.{u} E) :
    Thm1569ReproducedTranslationStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
  obtain ⟨Wt, hWt⟩ := hT Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₀ s₀ h₀ (h01.trans h1x) v
    hv hvc
  have ha : s₀ - 1 < 0 := by linarith
  obtain ⟨M, hlt, hS⟩ := hWS (s₀ - 1) ha
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial ha hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y Z hlim φ R C hZ (s₀ - 1) M hlt hS
    hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D, -, hpt⟩ := hglue Y Z hlim φ R C hZ (s₀ - 1) M hlt hS hI hIn hcompat
        σ hσ
      exact ⟨ns, hns, ⟨⟨D, fun x hx s hs hsm =>
        hpt x (D.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  rw [hL Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
      (s₀ - 1) M (by linarith) hlt hS hI hIn hcompat Dg Wt hWt,
    hD Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc Wt hWt]

end RicciFlow.Bamler.Structure
