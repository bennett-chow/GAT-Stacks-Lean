/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusChartRicciProof

/-! # Theorem 15.69, child (r1) of (a1): the backward chart with a curvature bound (J650)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16 (`Lem_tdrrm` (a), (g),
TeX l.4741–4760; proof of (g) l.4830–4844 via Bamler II Theorem 9.24).

`Thm1569SlabRadiusBackwardChartStatement'` (`Thm1569SlabRadiusChartRicciProof.lean`) is proved
here (`thm1569SlabRadiusBackwardChart'_of_children`) over two children:

* (r1a) `Thm1569SlabBackwardChartRealizationStatement'`: the chart. Every regular `z` with
  `𝔱(z) < 0` and `r̃(z) ≥ r` is `c(p, 𝔱(z))` for an `n`-dimensional regular chart `c` with
  `(𝔱(z) - r²/2, 𝔱(z)] ⊆ int c.times` and `B_{g_{𝔱(z)}}(p, r/2)` of compact closure.
* (r1c) `Thm1569SlabChartCurvatureBoundStatement'`: the curvature bound. For each `r > 0` one
  `Λ` with `|Rm_{g_s}| ≤ Λ` on `B_{g_{𝔱(z)}}(p, r/2)`, `s ∈ (𝔱(z) - r²/2, 𝔱(z)]`, for every such
  chart through such a `z`.

The step (r1b), the forward times `(𝔱(z), 𝔱(z) + ε₀)` from openness of `int c.times` at
`𝔱(z)`, is proved here (`thm1569SlabForwardWindow_of_Ioc`).

No forward survival clause of `Lem_tdrrm` (g), `T*`, `Thm1560SlabRadiusUnscathedStatement`,
`Thm1569Statement`, `Thm1569TensorStatement`, box 2.18 hypothesis, `NashTransferCore`,
`NashRowStarCover`, `NashRowOriginalRadius*` or `hessTensorAt` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (r1b): the forward window from openness (proved) -/

/-- **(r1b) The forward times from openness**: if `(a, t] ⊆ int T` with `a < t`, then
`(a, t + ε₀) ⊆ int T` for some `ε₀ > 0`, since `int T` is an open neighbourhood of `t`. -/
theorem thm1569SlabForwardWindow_of_Ioc {T : Set ℝ} {a t : ℝ} (hat : a < t)
    (h : Ioc a t ⊆ interior T) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ Ioo a (t + ε₀) ⊆ interior T := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior t (h ⟨hat, le_rfl⟩)
  refine ⟨ε, hε, fun x hx => ?_⟩
  rcases le_or_gt x t with hxt | hxt
  · exact h ⟨hx.1, hxt⟩
  · apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, hx.2⟩

/-! ## The children -/

variable (E) in
/-- **Child (r1a): the backward unscathed chart** (Bamler III, `Lem_tdrrm` (a) and the backward
half of (g), TeX l.4743–4755). In the setting of `Thm1569SlabRadiusBackwardChartStatement'`,
every regular `z` with `𝔱(z) < 0` and `r̃(z) ≥ r > 0` is `c(p, 𝔱(z))` for a regular chart `c`
of dimension `n` with `(𝔱(z) - r²/2, 𝔱(z)] ⊆ int c.times` whose ball `B_{g_{𝔱(z)}}(p, r/2)` has
compact closure.

*Why true.* Fix `r' ∈ (3r/4, r)`, so `r'² > r²/2`. On a far window with its `Setting`
(`selbrWindowSetting_of_isLimitRowSlabLimit`), the proved `lem1516g_finite` (Bamler II Theorem
9.24, over `lem1516gRowGeometry`) at radius `r'` gives the unscathed `P°(z; r', -r'², T')`; its
backward part, transported to `ℛ` as `thm1560SlabRadiusBackwardSurvival_of_lt` does for `z`
itself, lets every point of `B(z, 3r/4)` survive back to every time of
`(𝔱(z) - r'², 𝔱(z)] ⊇ (𝔱(z) - r²/2, 𝔱(z)]`, and `B(z, 3r/4)` is relatively compact in `ℛ`. Its
closure at time `𝔱(z)` is a compact subset of the open set `ℛ`, so it has a product
neighbourhood reaching to `𝔱(z) + ε` (this puts `𝔱(z)` in the interior of the chart times; no
forward survival clause of (g) is used). The chart is the realization of this neighbourhood on
the carrier `B(z, 3r/4)` (dimension `n` by smooth convergence of the `n`-dimensional rows; the
chart conditions (3)–(5) by restriction of the charts of `ℛ`, compatible by `hcompat`). The
intrinsic ball of radius `r/2` lies in the slice ball `B(z, r/2)`, whose closure is compact
inside the carrier. The frozen (r1) implies this child (drop its curvature clause; its interval
`(𝔱(z) - r²/2, 𝔱(z) + ε₀)` contains `(𝔱(z) - r²/2, 𝔱(z)]`), so it is no stronger than (r1).
Estimated 150–200 lines (split next: backward chart over `(𝔱(z) - r²/2, 𝔱(z)]` on `B(z, 3r/4)`;
forward product neighbourhood of the compact closure; intrinsic-ball inclusion). -/
def Thm1569SlabBackwardChartRealizationStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
        ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
          (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
          ∀ r : ℝ, 0 < r →
            ∀ z ∈ R.flow.regularPart, (z.time : ℝ) < 0 → ENNReal.ofReal r ≤ Rad z →
              ∃ (c : R.flow.RegularChart) (p : c.Carrier), c.dim = n ∧
                Ioc ((z.time : ℝ) - r ^ 2 / 2) (z.time : ℝ) ⊆ interior c.times ∧
                (∀ h : (z.time : ℝ) ∈ c.times, c.toSpaceTime (p, ⟨z.time, h⟩) = z) ∧
                IsCompact (closure (riemannianBallOf (c.metric z.time) p (r / 2)))

variable (E) in
/-- **Child (r1c): the curvature bound in every such chart** (Bamler III, `Lem_tdrrm` (a),
TeX l.4743–4745, with the smooth convergence on `ℛ`, Bamler II Theorem 9.31 via the proved
`limitRowSmoothConvergenceAlong'`). In the setting of `Thm1569SlabRadiusBackwardChartStatement'`,
for each `r > 0` there is `Λ` such that for every regular `z` with `𝔱(z) < 0` and `r̃(z) ≥ r`,
every `n`-dimensional regular chart `c` through `z = c(p, 𝔱(z))` with
`(𝔱(z) - r²/2, 𝔱(z)] ⊆ int c.times` and compact closure of `B_{g_{𝔱(z)}}(p, r/2)` satisfies
`|Rm_{g_s}|(q) ≤ Λ` for `q ∈ B_{g_{𝔱(z)}}(p, r/2)` and `s ∈ (𝔱(z) - r²/2, 𝔱(z)]`.

*Why true.* Take `r'' = 3r/4`, so `r/2 < r''` and `r²/2 < r''²`. For `q` in the intrinsic ball,
the slice map is a local isometry, so `d_{𝔱(z)}(z, c(q, 𝔱(z))) < r/2`; `c(q, s)` lies on the
chart worldline of `c(q, 𝔱(z))`, inside `ℛ`. Row points `x_k → z` (`Thm1560IsSlabWindowRadius`)
have `r_Rm(x_k) → r̃(z) ≥ r > r''`, so for large `k`, `|Rm| ≤ r''⁻²` on `P(x_k; r'')`, which
contains the row points converging to `c(q, s)` under the smooth convergence on the compact
chart image (`limitRowSmoothConvergenceAlong'`). Curvature passes to the limit, and the chart
metric agrees with the flow metric near `c(q, s)` (compatibility `hcompat`), so `Λ = r''⁻²`
works, uniformly in `z`. Estimated 120–180 lines (split next: intrinsic ball into the slice
ball; chart worldline as the backward survivor; curvature limit through smooth convergence). -/
def Thm1569SlabChartCurvatureBoundStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
        ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
          (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
          ∀ r : ℝ, 0 < r → ∃ Λ : ℝ,
            ∀ z ∈ R.flow.regularPart, (z.time : ℝ) < 0 → ENNReal.ofReal r ≤ Rad z →
              ∀ (c : R.flow.RegularChart) (p : c.Carrier), c.dim = n →
                Ioc ((z.time : ℝ) - r ^ 2 / 2) (z.time : ℝ) ⊆ interior c.times →
                (∀ h : (z.time : ℝ) ∈ c.times, c.toSpaceTime (p, ⟨z.time, h⟩) = z) →
                IsCompact (closure (riemannianBallOf (c.metric z.time) p (r / 2))) →
                ∀ s ∈ Ioc ((z.time : ℝ) - r ^ 2 / 2) (z.time : ℝ),
                  ∀ q ∈ riemannianBallOf (c.metric z.time) p (r / 2),
                    curvDerivNorm 0 (c.metric s) q ≤ Λ

/-! ## Glue (r1d) -/

/-- **(r1) over (r1a) and (r1c)**: `Λ` from (r1c) at `r`, the chart from (r1a), and `ε₀` from
the proved forward step `thm1569SlabForwardWindow_of_Ioc`. -/
theorem thm1569SlabRadiusBackwardChart'_of_children {n Δ : ℕ}
    (ha : Thm1569SlabBackwardChartRealizationStatement'.{u} E n Δ)
    (hc : Thm1569SlabChartCurvatureBoundStatement'.{u} E n Δ) :
    Thm1569SlabRadiusBackwardChartStatement'.{u} E n Δ := by
  intro _ hn hCS h3Δ Y Z hlim φ R C hZ hWS hI hIn hcompat ψ Rad hRad r hr
  obtain ⟨Λ, hΛ⟩ := hc hn hCS h3Δ Y Z hlim φ R C hZ hWS hI hIn hcompat ψ Rad hRad r hr
  refine ⟨Λ, fun z hz hz0 hzr => ?_⟩
  obtain ⟨c, p, hdim, hint, hp, hcpt⟩ :=
    ha hn hCS h3Δ Y Z hlim φ R C hZ hWS hI hIn hcompat ψ Rad hRad r hr z hz hz0 hzr
  have hat : (z.time : ℝ) - r ^ 2 / 2 < (z.time : ℝ) := by
    have := pow_pos hr 2
    linarith
  obtain ⟨ε₀, hε₀, hwin⟩ := thm1569SlabForwardWindow_of_Ioc hat hint
  exact ⟨c, p, ε₀, hdim, hε₀, hwin, hp, hcpt, hΛ z hz hz0 hzr c p hdim hint hp hcpt⟩

end RicciFlow.Bamler.Structure
