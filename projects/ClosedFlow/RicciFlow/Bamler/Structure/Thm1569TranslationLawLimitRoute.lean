/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569TransportedTranslationLawSplit
import RicciFlow.Bamler.Structure.Thm1569KernelWeakSmallLeaves
import RicciFlow.Bamler.Structure.Thm1569KernelClassicalLeaves
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularity

/-! # Theorem 15.69, (15.71): the limit-level route for (K-W-TL) at `Δ = 4` (J744)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof of (15.71),
l.5615–5709; cutoffs `η_r` of Lemma 15.27 (`Lem_eta_r_on_RR`, l.4952–4985); the cutoff argument
of Theorem 15.28(d) (l.5091–5160). Research notes: `project notes
the project notes` (J736: the row-level `L¹` display is a source gap) and
`the project notes` (this route; paper verdict: SOUND at `Δ = 4`).

The row-level route needs smallness of `F = W - wᵢ` that the source does not supply. Here the
defect `D^∞ = τ(h) ∂_h u''^∞_h + τ (∂_t - ∇f) u''^∞_h` (`h = s₀`) is treated on the limit:
(15.69)–(15.70) give `□ D^∞ = 0` on `ℛ_{(s₀, 0)}`, `D^∞(·, s₀) = 0`, and an `L¹(ν)` Kato/cutoff
argument with `η_r` and the codimension-4 tube bound shows `∫ |D^∞| dν_{s₁} = 0`.

## Children (both TRUE; see the note for the paper proof)

* (L-mass) `Thm1569LimitDefectMassZeroStatement`: under `CSR(finrank E, 4)` (Theorem 15.69's own
  antecedent at `Δ = 4`), the `ν`-mass of `|Λ|` on every regular chart slice at `s₁` vanishes.
  The analytic core; split on paper into (L-eq), (L-init), (L-bd), (L-kato), (L-tube).
* (L-conc) `Thm1569LimitDefectMassConcStatement`: zero `ν`-mass on the chart slice gives
  `Λ(p₁) = 0` (continuity of `Λ`, positivity of `K(x₀; ·)` on `ℛ`).

## Results

* `thm1569TransportedTranslationLaw_of_limitRoute`: (K-W-TL) over (L-mass), (L-conc), CSR(·, 4);
* `thm1569ReproducedTranslation_of_limitRoute`: (K-W-b) over (K-W-T), (K-W-D) and the above;
* `thm1569Kernel_of_limitRoute`: `hK` over (K-W-T), (K-W-D), (L-mass), (L-conc), CSR(·, 4)
  (with the proved (K-W-a), (K-W-R)).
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

section Limit

variable {I : Set ℝ}

/-- **The `ν_{x₀}`-mass of the limit translation defect on the chart slice `c₁(·, s₁)`**:
`∫⁻ |Λ(q)| K(x₀; c₁(q, s₁)) dg_{s₁}(q)` (a lower integral, so no integrability junk), with
`Λ = thm1569LimitTranslationDefect` (`D^∞` at time `s₁`, `h = s₀`). -/
def thm1569LimitDefectChartMass (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c₁ c₀ : F.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ c₁.times) (h₀ : s₀ ∈ c₀.times)
    (v : c₀.Carrier → ℝ) (Wt : ℝ → c₀.Carrier → ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (|thm1569LimitTranslationDefect F n x₀ c₁ c₀ s₁ s₀ h₁ h₀ v Wt q| *
      c₁.chartValue (F.regularPartHeatKernel x₀) s₁ q)
    ∂riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)

end Limit

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (L-mass): the limit defect has zero `ν`-mass at `s₁`** (TeX l.5615–5709 with the
cutoff argument of l.5135–5160). Setting of `Thm1569TransportedTranslationLawStatement`, plus
`CSR(finrank E, 4)` (Theorem 15.69's own antecedent at `Δ = 4`).

*Why true* (note `the project notes`, §2–§3). With `u = u''^∞_{s₀}`,
`D = τ(s₀) ∂_h u''^∞_h|_{s₀} + τ (∂_t - ∇f) u`:
(L-eq) `□ D = (2τ S) · ∇²u - ∇F · ∇u = 0` on `ℛ_{(s₀, 0)}` since `S^∞ = 0`, `F^∞ = 0`
((15.69)–(15.70) = `Thm1569SolitonEq`, `Thm1569ScalarEq`); est. 150.
(L-init) `D → 0` locally uniformly on `ℛ` as `t ↓ s₀` (`∂_h W = ∇f · ∇W`); est. 100.
(L-bd) `|D| ≤ C (1 + √f + r̃⁻¹)`, `|∇D| ≤ C (1 + √f) (1 + r̃⁻²)` on `P*(x₀; A)`, and
`∫∫ D² dν dt < ∞` (row bounds `|∂_h uᵢ|, |Δuᵢ|, |∇uᵢ| ≤ C` by the maximum principle; local
estimates at scale `r̃`; `τ (|∇f|² + R) = f - W`); est. 250.
(L-kato) `□|D| ≤ 0`; with `ψ = φ_L η_r`, `∫ |D| ψ dν_{s₁} ≤ ∫∫ (|D| |∂_t ψ| + 2|∇D| |∇ψ| +
|D| |∇ψ| |∇f| + …) dν dt` (no Hessian of `η_r` is used); est. 200.
(L-tube) the `η_r`-terms are `≤ C(L) r⁻³ |{r ≤ r̃ ≤ 2r} ∩ P*(A)| ≤ C(L) r^{Δ - 3 - ε} → 0` at
`Δ = 4` (Lemma 15.27(a)); the `φ_L`-terms are `≤ C / L`; est. 150.
*Model check:* Gaussian soliton (`𝒮 = ∅`): `D ≡ 0`. The crude bound `|D| ≲ r̃⁻²` would only give
`r^{Δ - 4 - ε}`, which does NOT tend to `0` at `Δ = 4`; (L-bd) is needed. -/
def Thm1569LimitDefectMassZeroStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 4 →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time →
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
            thm1569LimitDefectChartMass R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
              (interior_subset h₁) (interior_subset h₀) v Wt = 0

variable (E) in
/-- **Child (L-conc): zero mass gives the pointwise law** (TeX l.5707–5709). Setting of
`Thm1569TransportedTranslationLawStatement` (no CSR): if the `ν`-mass of `|Λ|` on the slice
`c₁(·, s₁)` vanishes, then `Λ(p₁) = 0`.

*Why true.* `Λ` is continuous on the carrier (`U`, `u''^∞_h`, `f` are smooth on `ℛ`, and
`∂_h u''^∞_h` is the heat flow of `∇f · ∇W - ΔW`, smooth in `(h, x)`), `K(x₀; ·) > 0` on `ℛ_{s₁}`
(`s₁ < 𝔱(x₀)`), and nonempty open subsets of the carrier have positive `g_{s₁}`-volume. If
`Λ(p₁) ≠ 0`, `|Λ| K ≥ c > 0` on an open neighbourhood, so the lower integral is positive.
*Model check:* `Λ ≡ 0` on the Gaussian soliton; both sides trivial. Est. 80-120. -/
def Thm1569LimitDefectMassConcStatement : Prop :=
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
            thm1569LimitDefectChartMass R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
              (interior_subset h₁) (interior_subset h₀) v Wt = 0 →
            thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
              (interior_subset h₁) (interior_subset h₀) v Wt p₁ = 0

/-! ## The glue -/

/-- **(K-W-TL) over the limit route**: (L-mass) at `CSR(finrank E, 4)` and (L-conc). Add-only
sibling of `thm1569TransportedTranslationLaw_of_children` (J715) and
`thm1569TransportedTranslationLaw'_of_children` (J736); it uses no row Duhamel display and no
row smallness of `W - wᵢ`. -/
theorem thm1569TransportedTranslationLaw_of_limitRoute
    (hm : Thm1569LimitDefectMassZeroStatement.{u} E)
    (hc : Thm1569LimitDefectMassConcStatement.{u} E)
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 4) :
    Thm1569TransportedTranslationLawStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
    a M ha hlt hS hI hIn hcompat Dg Wt hWt
  have hmass := hm hcsr Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x
    v hv hvc a M ha hlt hS hI hIn hcompat Dg Wt hWt
  have hΛ := hc Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
    Wt hWt hmass
  unfold thm1569LimitTranslationDefect at hΛ
  exact eq_neg_of_add_eq_zero_left hΛ

/-- **(K-W-b) over the limit route**: (K-W-T), (K-W-D), (L-mass), (L-conc), `CSR(finrank E, 4)`. -/
theorem thm1569ReproducedTranslation_of_limitRoute
    (hT : Thm1569ReproducedTransportExistsStatement.{u} E)
    (hD : Thm1569TransportedValueDerivStatement.{u} E)
    (hm : Thm1569LimitDefectMassZeroStatement.{u} E)
    (hc : Thm1569LimitDefectMassConcStatement.{u} E)
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 4) :
    Thm1569ReproducedTranslationStatement.{u} E :=
  thm1569ReproducedTranslation_of_children hT hD
    (thm1569TransportedTranslationLaw_of_limitRoute hm hc hcsr)

/-- **`hK` over the limit route**, with the proved (K-W-a) `thm1569KernelWeakLeftUnderIntegral`
and (K-W-R) `thm1569KernelWeakRight`. -/
theorem thm1569Kernel_of_limitRoute
    (hT : Thm1569ReproducedTransportExistsStatement.{u} E)
    (hD : Thm1569TransportedValueDerivStatement.{u} E)
    (hm : Thm1569LimitDefectMassZeroStatement.{u} E)
    (hc : Thm1569LimitDefectMassConcStatement.{u} E)
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 4) :
    Thm1569KernelStatement.{u} E :=
  thm1569Kernel_of_weakLeaves
    (thm1569KernelWeakLeft_of_children thm1569KernelWeakLeftUnderIntegral
      (thm1569ReproducedTranslation_of_limitRoute hT hD hm hc hcsr))
    thm1569KernelWeakRight

end RicciFlow.Bamler.Structure
