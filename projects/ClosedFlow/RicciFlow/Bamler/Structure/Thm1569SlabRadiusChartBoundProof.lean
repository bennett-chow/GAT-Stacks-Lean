/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusBackwardExistenceProof

/-! # Theorem 15.69, child (FL-a) of `hcut`: a regular chart with a uniform speed bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16 (`Lem_tdrrm`(a),(b) and the
backward half of (g), TeX l.4741–4760), (15.70) (TeX l.5585–5586), Theorem 15.69, proof paragraph
"Next, suppose that `Δ ≥ 3`" (TeX l.5722–5724).

`Thm1569SlabRadiusChartBoundStatement'` (`Thm1569SlabRadiusBackwardExistenceProof.lean`) is
proved here (`thm1569SlabRadiusChartBound'_of_children`) over three children:

* (a1) `Thm1569SlabRadiusChartRicciStatement'`: the chart of (FL-a) with compact ball closure and
  a uniform lower bound `Ric_{g_s} ≥ -K g_s`, `R_{g_s} ≥ -K` on the ball over the backward window
  (chart realization of the backward unscathed neighbourhood, `|Rm| ≤ r̃⁻²` there);
* (a2) `RicciFlowMetricGrowthStatement`: generic, `Ric ≥ -K g` along a Ricci flow gives
  `g_t ≤ e^{2K(t-s)} g_s` (Grönwall for `∂_u g = -2 Ric`);
* (a3) `Thm1569ChartPotentialGradientBoundStatement'`: under `R ≥ -K` on the ball over the
  window, `|∇f|_{g_s}` is bounded on the ball over the window in terms of `f(z)` (the trace of
  (15.70) gives `τ(R + |∇f|²) = f - W`, and `∂_s f = |∇f|² ≥ 0`).

The glue multiplies the `g_s`-bound of (a3) by the distortion constant of (a2). No forward
survival clause of `Lem_tdrrm`(g), `Thm1569Statement`, box 2.18 hypothesis or `NashTransferCore`
is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (a1): the chart of (FL-a) with a uniform Ricci lower bound** (Bamler III,
`Lem_tdrrm`(a),(b) and the backward half of (g), TeX l.4743–4752). In the setting of
`Thm1569SlabRadiusChartBoundStatement'`, for every `r > 0` and window `a ≤ 𝔱 ≤ b < 0` there are
`ρ, δ₀, K > 0` such that every regular `z` with `a ≤ 𝔱(z) ≤ b` and `r̃(z) ≥ r` is `c(p, 𝔱(z))`
for a regular chart `c` whose interior times contain `(𝔱(z) - δ₀, 𝔱(z) + ε₀)` for some
`ε₀ > 0`, whose ball `B_{g_{𝔱(z)}}(p, ρ)` has compact closure, and on whose ball
`Ric_{g_s} ≥ -K g_s` and `R_{g_s} ≥ -K` for `s ∈ (𝔱(z) - δ₀, 𝔱(z)]`.

*Why true.* `r̃(z) ≥ r > 0` puts `z` in `ℛ*` (`Lem_tdrrm`(b)); the backward part
`P°(z; r̃, -r̃²) ∩ {𝔱 ≤ 𝔱(z)}` of `Lem_tdrrm`(g) lies in `ℛ*`, `B(z, r')` is relatively compact in
`ℛ*` for `r' < r̃`, and every point of `B(z, r̃)` survives back to every time of
`(𝔱(z) - r̃², 𝔱(z)]`; smooth convergence and `Lem_tdrrm`(a) give `|Rm| ≤ r̃⁻² ≤ r⁻²` there.
The forward part `(𝔱(z), 𝔱(z) + ε₀)` needs no survival clause: `ε₀` may depend on `z`, and the
compact closure of `B(z, 3r/4)` in `ℛ_{𝔱(z)}` has a product neighbourhood in the open set `ℛ`.
Take `ρ = r/2`, `δ₀ = r²/2`, `K = n² r⁻²` (`Ric ≥ -(n-1)|Rm| g`, `R ≥ -n(n-1)|Rm|`); the chart is
the unscathed chart realization on the carrier `B(z, 3r/4)`. Estimated 200–300 lines (split:
chart realization of the backward unscathed neighbourhood; curvature bound from `Lem_tdrrm`(a)
through the smooth convergence; compactness of the intrinsic ball closure). -/
def Thm1569SlabRadiusChartRicciStatement' (n Δ : ℕ) : Prop :=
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
          ∀ r : ℝ, 0 < r → ∀ a b : ℝ, b < 0 →
            ∃ ρ δ₀ K : ℝ, 0 < ρ ∧ 0 < δ₀ ∧ 0 < K ∧
            ∀ z ∈ R.flow.regularPart, a ≤ (z.time : ℝ) → (z.time : ℝ) ≤ b →
              ENNReal.ofReal r ≤ Rad z →
              ∃ (c : R.flow.RegularChart) (p : c.Carrier) (ε₀ : ℝ), 0 < ε₀ ∧
                Ioo ((z.time : ℝ) - δ₀) (z.time + ε₀) ⊆ interior c.times ∧
                (∀ h : (z.time : ℝ) ∈ c.times, c.toSpaceTime (p, ⟨z.time, h⟩) = z) ∧
                IsCompact (closure (riemannianBallOf (c.metric z.time) p ρ)) ∧
                ∀ s ∈ Ioc ((z.time : ℝ) - δ₀) z.time,
                  ∀ q ∈ riemannianBallOf (c.metric z.time) p ρ,
                    (∀ v : TangentSpace (𝓡 c.dim) q,
                      -K * (c.metric s).inner q v v ≤ ricciTensor (c.metric s) q v v) ∧
                    -K ≤ metricScalarAt (c.metric s) q

/-- **Child (a2): metric growth under a Ricci lower bound** (generic; the curvature-to-metric
equivalence of `Lem_tdrrm`'s chart). Along a smooth Ricci flow on `J ⊇ [s, t]`, if
`Ric_{g_u} ≥ -K g_u` at `x` for `u ∈ [s, t]`, then `g_t ≤ e^{2K(t-s)} g_s` at `x`.

*Why true.* `y(u) = g_u(v, v)` has `y' = -2 Ric_{g_u}(v, v) ≤ 2K y` within `J`, so
`e^{-2K(u-s)} y(u)` is antitone on `[s, t]` (Grönwall). Estimated 40–70 lines. -/
def RicciFlowMetricGrowthStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : ℝ → SmoothRiemannianMetric (𝓡 d) M) (J : Set ℝ),
    RicciFlow.Geometry.IsRicciFlowOn g J → ∀ s t : ℝ, s ≤ t → Icc s t ⊆ J →
    ∀ (K : ℝ) (x : M),
      (∀ u ∈ Icc s t, ∀ v : TangentSpace (𝓡 d) x,
        -K * (g u).inner x v v ≤ ricciTensor (g u) x v v) →
      ∀ v : TangentSpace (𝓡 d) x, (g t).inner x v v ≤ Real.exp (2 * K * (t - s)) * (g s).inner x v v

variable (E) in
/-- **Child (a3): the speed bound for `∇f` in the `g_s`-norm** (Bamler III, (15.70), TeX
l.5585–5586, and `∂_𝔱 f = |∇f|²`). In the setting of `Thm1569SlabRadiusChartBoundStatement'`,
for `ρ, δ₀, K > 0`, a window `a ≤ 𝔱 ≤ b < 0` and a level `F₀` there is `V > 0` such that: for
every regular chart `c`, `p`, and `t ∈ [a, b]` with `(t - δ₀, t] ⊆ interior c.times`,
`f(c(p, t)) ≤ F₀` and `R_{g_s} ≥ -K` on `B_{g_t}(p, ρ)` for `s ∈ (t - δ₀, t]`, one has
`|∇_{g_s} f(·, s)|_{g_s} ≤ V` on that ball for those `s`.

*Why true.* The trace of (15.70) first line is `R + Δf = n/(2τ)`; with the second line,
`τ(R + |∇f|²) = f - W`, `τ = -s > 0`. So `h = (f - W + τK)^{1/2}` satisfies
`|∇h|_{g_t} ≤ 1/(2√τ)` at time `t` on the ball (`R ≥ -K`), and integrating along curves of
`g_t`-length `< ρ` from `p` gives `f(·, t) ≤ F₁ = F₁(F₀, W, K, ρ, a, b)` on the ball. The
conjugate heat equation for `K(x₀; ·)` with the trace gives `∂_s f = |∇f|² ≥ 0` in charts, so
`f(q, s) ≤ f(q, t) ≤ F₁` for `s ≤ t`, and `|∇f|²_{g_s} = (f - W)/τ_s - R ≤
max(F₁ - W, 0)/(-b) + K`. Estimated 150–250 lines (split: the trace identity; the chart time
derivative `∂_s f = |∇f|²`; the spatial integration along curves). -/
def Thm1569ChartPotentialGradientBoundStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
          (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
          ∀ ρ δ₀ K : ℝ, 0 < ρ → 0 < δ₀ → 0 < K → ∀ a b F₀ : ℝ, b < 0 →
            ∃ V : ℝ, 0 < V ∧
            ∀ (c : R.flow.RegularChart) (p : c.Carrier) (t : ℝ), a ≤ t → t ≤ b →
              Ioc (t - δ₀) t ⊆ interior c.times →
              (∀ h : t ∈ c.times, thm1569Potential R.flow n x₀ (c.toSpaceTime (p, ⟨t, h⟩)) ≤ F₀) →
              (∀ s ∈ Ioc (t - δ₀) t, ∀ q ∈ riemannianBallOf (c.metric t) p ρ,
                -K ≤ metricScalarAt (c.metric s) q) →
              ∀ s ∈ Ioc (t - δ₀) t, ∀ q ∈ riemannianBallOf (c.metric t) p ρ,
                (c.metric s).inner q
                  (gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q)
                  (gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q) ≤
                  V ^ 2

/-! ## Glue -/

/-- **(FL-a) over (a1), (a2), (a3)**: the chart of (a1), the `g_s`-speed bound of (a3), and the
distortion `g_t ≤ e^{2Kδ₀} g_s` of (a2) give `|∇_{g_s} f|_{g_t} ≤ e^{Kδ₀} V`. -/
theorem thm1569SlabRadiusChartBound'_of_children {n Δ : ℕ}
    (h1 : Thm1569SlabRadiusChartRicciStatement'.{u} E n Δ)
    (h2 : RicciFlowMetricGrowthStatement.{u})
    (h3 : Thm1569ChartPotentialGradientBoundStatement'.{u} E n Δ) :
    Thm1569SlabRadiusChartBoundStatement'.{u} E n Δ := by
  intro _ hn hCS h3Δ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK hI hIn hcompat ψ Rad hRad
    r hr a b F₀ hb
  obtain ⟨ρ, δ₀, K, hρ, hδ₀, hK0, h1'⟩ :=
    h1 hn hCS h3Δ Y Z hlim φ R C hZ hWS hI hIn hcompat ψ Rad hRad r hr a b hb
  obtain ⟨V, hV, h3'⟩ := h3 hn hCS h3Δ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK hI hIn
    hcompat ρ δ₀ K hρ hδ₀ hK0 a b F₀ hb
  refine ⟨ρ, δ₀, Real.exp (K * δ₀) * V, hρ, hδ₀, by positivity,
    fun z hz hza hzb hzr hzf => ?_⟩
  obtain ⟨c, p, ε₀, hε₀, hwin, hp, hcpt, hcurv⟩ := h1' z hz hza hzb hzr
  refine ⟨c, p, ε₀, hε₀, hwin, hp, hcpt, fun s hs q hq => ?_⟩
  set t : ℝ := (z.time : ℝ) with ht
  have hIoc : Ioc (t - δ₀) t ⊆ interior c.times := fun u hu =>
    hwin ⟨hu.1, lt_of_le_of_lt hu.2 (by linarith)⟩
  have hgrad := h3' c p t hza hzb hIoc (fun h => by rw [hp h]; exact hzf)
    (fun u hu q' hq' => (hcurv u hu q' hq').2) s hs q hq
  have hst : Icc s t ⊆ c.times := fun u hu =>
    interior_subset (hIoc ⟨lt_of_lt_of_le hs.1 hu.1, hu.2⟩)
  set w := gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q
  have hgrow := h2 c.dim c.Carrier c.metric c.times c.isRicciFlowOn s t hs.2 hst K q
    (fun u hu v => (hcurv u ⟨lt_of_lt_of_le hs.1 hu.1, hu.2⟩ q hq).1 v) w
  have hnn : 0 ≤ (c.metric s).inner q w w := by
    rcases eq_or_ne w 0 with h0 | h0
    · rw [h0]; simp
    · exact ((c.metric s).pos q w h0).le
  have hexp : Real.exp (2 * K * (t - s)) ≤ Real.exp (K * δ₀) ^ 2 := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have := hs.1
    push_cast
    nlinarith
  calc (c.metric t).inner q w w ≤ Real.exp (2 * K * (t - s)) * (c.metric s).inner q w w :=
        hgrow
    _ ≤ Real.exp (K * δ₀) ^ 2 * V ^ 2 := by
        gcongr
    _ = (Real.exp (K * δ₀) * V) ^ 2 := by ring

end RicciFlow.Bamler.Structure
