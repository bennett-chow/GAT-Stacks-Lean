/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineTruncSlopeDerivChildren

/-! # Theorem 15.50 (v): three children of the slice-derivative bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430. `Thm1550LineSliceDerivBoundStatement` (`Thm1550LineTruncSlopeDerivChildren.lean`)
is proved in `Thm1550LineSliceDerivBoundProof.lean` over the three children frozen here. With
`u = t - σ`, `x_s = (t, γ s)`, `K_s = K(x_s; ·)`, `m = (4πσ)^{n/2} K_s`,
`S_r(s) = elc1550TruncSlice (η_r) δ x_s σ = -∫_{ℛ_u} log m ψ_δ(m) η_r dν_{x_s; u}`:

* `Thm1550LineSliceContinuityStatement`: `S_r` is continuous on `[α, β]`.
* `Thm1550LineSliceGreenBoundStatement` (differentiation under the integral and Green's
  identity): at `s ∈ (α, β)`, `S_r'(s) = ∫ H(K_s) ∇η_r · ∇y∞_l dg_u`, so `|S_r'(s)|` is at most
  `∫ |log m| ψ_δ(m) P dν` for every `P` bounding `|∇η_r · ∇y∞_l|` in regular charts.
* `Thm1550LineCutGradPairingStatement` (pointwise): in a regular chart at an open chart time
  `u` whose slice lies in `ℛ_{(a,0)}`, `|∇η_r · ∇y∞_l| ≤ (|C₀|/r) 1_{0<η_r<1}`.

The gradient pairing is only read in regular charts (`gradientFun` of the chart functions),
because the gradient of a function on `ℛ` has no chart-free form in this library.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **The slope weight** `L 1_{0 < w < 1}` on space-time (junk `0` off `ℛ`). -/
def thm1550LineSlopeWeight {I : Set ℝ} (F : MetricFlow.{u} I) (w : F.regularPart → ℝ) (L : ℝ)
    (x : F.SpaceTime) : ℝ≥0∞ :=
  open scoped Classical in
  if hx : x ∈ F.regularPart then
    if 0 < w ⟨x, hx⟩ ∧ w ⟨x, hx⟩ < 1 then ENNReal.ofReal L else 0
  else 0

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (a): continuity of the slice integral along the line.** With the hypotheses of
`Thm1550LineSliceDerivBoundStatement`, `S_r(s) = elc1550TruncSlice (η_r) δ x_s σ` is continuous
on `[α, β]`.

*Why true.* `S_r(s) = ∫_{ℛ_u} H(K_s) η_r dg_u` with `H(k) = -log(c' k) ψ_δ(c' k) k`,
`c' = (4πσ)^{n/2}` (`dν = K dg` on `ℛ_u`). `H` is continuous and bounded on `[0, Kmax]`, and for
all `s ∈ [α, β]` the integrand is supported in one compact subset of `ℛ_u`
(`Thm1550LineSliceKernelWindowStatement` and (b5) of `Thm1560IsLimitCutoff`). `K` is continuous
on `ℛ × ℛ` and `γ` is continuous on `[α, β]` (`1`-Lipschitz), so dominated convergence applies.

*Refute check.* Endpoints are included; this uses only continuity, not the line derivative,
which is only asserted on `(α, β)`. No junk: `0 < σ` and `t - σ ∈ (-∞, 0]`. -/
def Thm1550LineSliceContinuityStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (hI' : R.times.OrdConnected) (hIn' : R.times.Nontrivial)
        (hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI' hIn' hcompat' 2 C₀ Rad η →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ (l : Fin k) (α β : ℝ), α ≤ β →
      ∀ γ : ℝ → R.flow.Slice t,
        (∀ σ ∈ Icc α β, (⟨t, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) →
        LipschitzOnWith 1 γ (Icc α β) →
        (∀ σ ∈ Icc α β, yinf l ⟨t, γ σ⟩ = yinf l ⟨t, γ α⟩ + (σ - α)) →
        Elc1550KernelLineDeriv R.flow a yinf t l α β γ →
        ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ → ∀ δ : ℝ, 0 < δ →
        ∀ r : ℝ≥0, 0 < r → ∀ σ ∈ Icc (τ / 2) τ,
          ContinuousOn (fun s => elc1550TruncSlice R.flow (Module.finrank ℝ E)
            (elc1550CutWeight R.flow (η (r : ℝ))) δ ⟨t, γ s⟩ σ) (Icc α β)

variable (E) in
/-- **Child (b): differentiation under the integral and Green's identity.** With the hypotheses
of `Thm1550LineSliceDerivBoundStatement`, at each `s ∈ (α, β)` the slice integral `S_r` has a
derivative `d` such that, for every `P : 𝒳 → [0, ∞]` bounding `|∇η_r · ∇y∞_l|` at the points
of every regular chart at the open chart time `u = t - σ` whose slice lies in `ℛ_{(a,0)}`,
`|d| ≤ ∫ |log m| ψ_δ(m) P dν_{x_s; u}`.

*Why true.* `S_r(s) = ∫_{ℛ_u} H(K_s) η_r dg_u`, `H(k) = -log(c' k) ψ_δ(c' k) k` (smooth on
`ℝ`, since `ψ_δ = 0` near `0`). The integrands for `s` near `s₀` are supported in one compact
subset of `ℛ_u` (`Thm1550LineSliceKernelWindowStatement`, (b5)), and `∂_s K_s` is jointly
continuous there (`K` smooth on `ℛ × ℛ`), so (`Elc1550KernelLineDeriv`)
`S_r'(s) = -∫ η_r H'(K_s) ∇K_s · ∇y∞_l dg_u = -∫ η_r ∇H(K_s) · ∇y∞_l dg_u
= ∫ H(K_s) ∇η_r · ∇y∞_l dg_u` (Green with compact support, `Δy∞_l = 0` by `Thm1550Hessian`).
The pairing is chart independent (charts are local isometries), every `y ∈ ℛ_u` lies in a
regular chart with `u` an open chart time, whose slice lies in `ℛ` (`u ∈ (a, 0)`), and
`|H(K)| dg = |log m| ψ_δ(m) K dg = |log m| ψ_δ(m) dν`.

*Refute check.* `P` is constrained only at chart points, but every point of `ℛ_u` is such a
point, and the integral is over `ℛ_u`; the bound is a lower Lebesgue integral of a measurable
majorant of the true integrand, so junk `P = ⊤` only weakens it. `gradientFun` junk cannot
enter: the chart functions are smooth. -/
def Thm1550LineSliceGreenBoundStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (hI' : R.times.OrdConnected) (hIn' : R.times.Nontrivial)
        (hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI' hIn' hcompat' 2 C₀ Rad η →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ (l : Fin k) (α β : ℝ), α ≤ β →
      ∀ γ : ℝ → R.flow.Slice t,
        (∀ σ ∈ Icc α β, (⟨t, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) →
        LipschitzOnWith 1 γ (Icc α β) →
        (∀ σ ∈ Icc α β, yinf l ⟨t, γ σ⟩ = yinf l ⟨t, γ α⟩ + (σ - α)) →
        Elc1550KernelLineDeriv R.flow a yinf t l α β γ →
        ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ → ∀ δ : ℝ, 0 < δ →
        ∀ r : ℝ≥0, 0 < r → ∀ σ ∈ Icc (τ / 2) τ,
          ∀ s ∈ Ioo α β, ∃ d : ℝ,
            HasDerivAt (fun s' => elc1550TruncSlice R.flow (Module.finrank ℝ E)
              (elc1550CutWeight R.flow (η (r : ℝ))) δ ⟨t, γ s'⟩ σ) d s ∧
            ∀ (hu : (t : ℝ) - σ ∈ R.times) (hut : (t : ℝ) - σ ≤ t)
              (P : R.flow.SpaceTime → ℝ≥0∞),
              (∀ (c : R.flow.RegularChart) (hc : (t : ℝ) - σ ∈ c.openTimes),
                (∀ q, c.toSpaceTime (q, ⟨_, hc.1⟩) ∈ thm1550Reg R.flow a) → ∀ p,
                  ENNReal.ofReal |(c.metric ((t : ℝ) - σ)).inner p
                    (gradientFun (c.metric ((t : ℝ) - σ)) (fun q =>
                      elc1550CutWeight R.flow (η (r : ℝ)) (c.toSpaceTime (q, ⟨_, hc.1⟩))) p)
                    (gradientFun (c.metric ((t : ℝ) - σ)) (fun q =>
                      yinf l (c.toSpaceTime (q, ⟨_, hc.1⟩))) p)| ≤
                  P (c.toSpaceTime (p, ⟨_, hc.1⟩))) →
              ENNReal.ofReal |d| ≤
                lintegral (R.flow.kernel ⟨_, hu⟩ t hut (γ s)) (fun y =>
                  ENNReal.ofReal (|Real.log ((4 * Real.pi * σ) ^
                      ((Module.finrank ℝ E : ℝ) / 2) *
                      R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩)| *
                    elc1550LevelCut δ ((4 * Real.pi * σ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
                      R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩)) *
                  P ⟨⟨_, hu⟩, y⟩)

/-- **Child (c): the pointwise bound on the gradient pairing.** For a limit cutoff family
(`Thm1560IsLimitCutoff`), `y∞` with `∇y∞_j · ∇y∞_l = δ_jl` (`Thm1550Gram`), `r > 0`, and a
regular chart `c` at an open chart time `u` whose slice lies in `ℛ_{(a,0)}`:
`|∇η_r · ∇y∞_l| ≤ (|C₀|/r) 1_{0<η_r<1}` at every chart point.

*Why true.* `c` restricted to its open times is an atlas chart of `ℛ`, so (b3) gives a local
smooth extension of `η_r ∘ c` and `|dη_r(v)| ≤ (C₀/r)|v|`; with `v = ∇y∞_l`, `|v| = 1` and
`dη_r(∇y∞_l) = ∇η_r · ∇y∞_l`. Where `η_r ∈ {0, 1}` the smooth function `η_r ∘ c(·, u)`, with
values in `[0, 1]` (b1), has a local extremum, so its gradient vanishes.

*Refute check.* `C₀ < 0` only makes (b3) stronger; `|C₀|` absorbs the sign. Off `{0<η_r<1}`
the weight is `0`, matched by the vanishing gradient. -/
def Thm1550LineCutGradPairingStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hI' : R.times.OrdConnected)
    (hIn' : R.times.Nontrivial)
    (hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
    Thm1560IsLimitCutoff R hI' hIn' hcompat' 2 C₀ Rad η →
    ∀ (a : ℝ) {k : ℕ} (yinf : Fin k → R.flow.SpaceTime → ℝ), Thm1550Gram R.flow a yinf →
    ∀ (l : Fin k) (r : ℝ≥0), 0 < r → ∀ (u : ℝ) (c : R.flow.RegularChart)
      (hc : u ∈ c.openTimes), (∀ q, c.toSpaceTime (q, ⟨u, hc.1⟩) ∈ thm1550Reg R.flow a) →
      ∀ p, ENNReal.ofReal |(c.metric u).inner p
          (gradientFun (c.metric u) (fun q =>
            elc1550CutWeight R.flow (η (r : ℝ)) (c.toSpaceTime (q, ⟨u, hc.1⟩))) p)
          (gradientFun (c.metric u) (fun q => yinf l (c.toSpaceTime (q, ⟨u, hc.1⟩))) p)| ≤
        thm1550LineSlopeWeight R.flow (η (r : ℝ)) (|C₀| / r) (c.toSpaceTime (p, ⟨u, hc.1⟩))

end RicciFlow.Bamler.Structure
