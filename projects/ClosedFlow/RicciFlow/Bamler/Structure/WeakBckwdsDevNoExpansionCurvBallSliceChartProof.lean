/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvBallInitialGeometryProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevPseudolocalFlatBallChildrenProof

/-! # (IG-SC) of `Cl_x_pp_no_expansion`: an early flat chart, pseudolocality, row geometry

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7258–7288; Perelman 2002, 10.3 (pseudolocality); Bamler I (heat kernel), Cor. 9.6.

The frozen target is `WeakBckwdsDevNoExpansionCurvBallSliceChartStatement` (IG-SC,
`WeakBckwdsDevNoExpansionCurvBallInitialGeometryProof.lean`). It is closed here by a direct route
that follows the source and does not pass through the guarded far-kernel producers (SC, FX, K1,
K1-a), the past-wide bounds (PW-*), `CurvBall` or `Lem_weak_bckwds_pseudo`:

* **(SC-E)** `WeakBckwdsDevNoExpansionFarEarlyChartStatement` (limit level, lines 7244–7283):
  near the far points there is, at the convergence slice `tᵢ`, a large `η₀`-controlled chart with
  `|Rm| ≤ η₀` over `[Tᵢ - 131, tᵢ]`, centred at a point `z'ᵢ` with `d_{tᵢ}(z'ᵢ, x'ᵢ) ≤ C₀`, where
  `C₀` is fixed before the chart's radius and tolerance;
* the proved row-level pseudolocality `weakBckwdsDevPseudolocalFlatBall` (SC-P, a hypothesis-free
  theorem about one closed flow, Perelman 10.3) turns such a chart into `|Rm| ≤ κ` on
  `B_{s'}(z'ᵢ, ρ₁)` at all times `s, s' ∈ [Tᵢ - 131, Tᵢ]`;
* **(SC-R)** `WeakBckwdsDevNoExpansionRowSliceChartStatement` (one closed flow, no limits):
  that curvature bound and a second large controlled chart at `tᵢ` give the charts of (IG-SC)
  (distance distortion under bounded curvature, chart containment and recentring).

`weakBckwdsDevNoExpansionCurvBallSliceChart_of_children` is the closure: (SC-E) is used twice, at
the tolerance and radius that (SC-P) asks for and at the tolerance and radius that (SC-R) asks
for; the two centres are not identified, each is within `C₀` of `x'ᵢ` at time `tᵢ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (SC-E): an early flat chart near the far points** (Bamler III, Claim
`Cl_x_pp_no_expansion`, lines 7244–7283). For a row-maximal cone limit `L` there is `C₀` such
that for every tolerance `η₀ > 0` and radius `r₁ > 0` there is `A₀` with: for `A ≥ A₀` and far
points `x'ᵢ` (hypotheses as in (IG-SC)), eventually along `L`'s indices there are `z'ᵢ` and a chart
`Φ : B(0, r₁) → M`, `Φ 0 = z'ᵢ`, which for every `s ∈ [Tᵢ - 131, tᵢ]` is `η₀`-controlled for
`g_s` with `|Rm|(g_s) ≤ η₀` on `Φ(B(0, r₁))`, and `d_{tᵢ}(z'ᵢ, x'ᵢ) ≤ C₀`.

*Why true (route, lines 7244–7283).* Argue along an arbitrary subsequence (the thresholds do not
depend on it). The kernels `ν_{x'ᵢ, Tᵢ; ·}` converge within `𝔽` to a conjugate heat flow `μ`
(Bamler II Thm 9.21 / strict convergence), `Var μ_{t*} ≤ 2Hₙ`; the offsets `∫ yⱼ dν_{x'ᵢ} = 0`
and Poincaré give `∫ y∞² dμ ≤ 4`; so `μ_{t*}` is concentrated near `z'∞ ∈ ℛ_{t*}` with
`W₁(ν_{x∞}, δ_{z'∞}) ≥ A/2` and `|y∞(z'∞)|² ≤ C` (eq. `eq_bounds_limit_mu`). In the static
split cone (`θ ≥ 2π e^{-Y}`, Thm 15.80) the cone radius of `z'∞` is `≥ A/2 - C(n)`, so for
`A ≥ A₀(r₁)` the static ball `B(z'∞, 2 r₁)` is Euclidean and relatively compact in `ℛ` over
`[-131, -1]`; smooth convergence there (Bamler II Thm 9.31, cf. the Bamler II input (B2)
`WeakBckwdsDevSlabFlatRegionRowChartsStatement`) gives `Φ` and `z'ᵢ → z'∞`. The mass
`μ_{t*}(B(z'∞, A'/8)) ≥ .9` with `A'` universal, pseudolocality on `P(z'ᵢ, t*; A'/2, |t*|)` and
`P*`-containment (Bamler I Cor. 9.6(b); the proved row-level `weakBckwdsDevFarPStarContainment`
is its additive form) put `x'ᵢ ∈ B(z'ᵢ, t*, A'/2)`; so `C₀ = A'/2` depends on `n` only and is
fixed before `η₀, r₁`.

*Guard.* The proof must copy these arguments; it may not use SC, FX, K1, K1-a, WC1/WC2, PW-*,
`CurvBall` or `Lem_weak_bckwds_pseudo` as lemmas. Bamler II enters only through named input
Props. *Size.* 300–450 lines; split first: (E1) far limit point and flat static region of the
slab limit, (E2) row charts from (B2), (E3) the `C₀`-location via `P*`-containment.

*Refute note.* Static flat rows `ℝⁿ`: `z'ᵢ = x'ᵢ`, `Φ = x'ᵢ + id`, `Rm ≡ 0`, `C₀ = 0`. -/
def WeakBckwdsDevNoExpansionFarEarlyChartStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ C₀ : ℝ, ∀ η₀ : ℝ, 0 < η₀ → ∀ r₁ : ℝ, 0 < r₁ →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∃ (z' : (X (L.subsequence i)).data.M)
      (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (ModelChanged E (X (L.subsequence i)).data.M) ∞),
      Φ.source = Metric.ball 0 r₁ ∧
      Φ 0 = (z' : ModelChanged E (X (L.subsequence i)).data.M) ∧
      (∀ s ∈ Icc ((X (L.subsequence i)).time - 131) (t (L.subsequence i)),
        WideSlabChartControlled (X (L.subsequence i)) s η₀ Φ ∧
        ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₁,
          Real.sqrt (normSq0S ((X (L.subsequence i)).data.S.base.metric s) (Φ v) 4
            ((X (L.subsequence i)).data.S.base.rm04 s (Φ v))) ≤ η₀) ∧
      weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) z'
        (x' (L.subsequence i)) ≤ C₀

variable (E) in
/-- **Child (SC-R): the slice charts of one closed flow under a curvature bound** (Bamler III,
lines 7280–7288; no limits). For `η ∈ (0, 1)` and `C₀` there are `κ, ρ₁, η₁, r₁ > 0` and `r₀ > 0`
such that for `r ∈ (0, r₀]` and `t₂ ∈ (-1, 0)` some `ρ > 0` has: for every closed flow regular on
`[T - 131, T]`, `t₀ ∈ [T - 2, T - 1]` and points `z₁, z₂, x'` with `d_{t₀}(zₖ, x') ≤ C₀`, if
`|Rm|(g_s) ≤ κ` on `B_{s'}(z₁, ρ₁)` for all `s, s' ∈ [T - 131, T]` and `Φ : B(0, r₁) → M`,
`Φ 0 = z₂`, is `η₁`-controlled for `g_{t₀}`, then for `d_T(x', z) < 10`,
`σ ∈ [T + t₂/2, T]` and `d_σ(z, q) ≤ ρ` there is a chart `Ψ : B(0, 3r) → M`, `Ψ 0 = q`, with image
in `B_T(x', 20)`, `η`-controlled for `g_{t₀}`.

*Why true.* Take `κ` small (`e^{4(n-1)κ} ≤ 2`), `ρ₁ ≥ 8 C₀ + 200`, `η₁ ≤ min(η, 1/10)`,
`r₁ ≥ 4 C₀ + 100`, `r₀ = 1/2`, `ρ = 1`. A curve inside `B_{s'}(z₁, ρ₁)` has `|Ric| ≤ (n-1)κ` at
all times, so its length changes by a factor `≤ 2` over `[t₀, T]` (length `≤ 2`). Hence
`d_T(z₁, x') ≤ 2 C₀`, `d_σ(z₁, z) ≤ 4 C₀ + 20`, `d_T(z, q) ≤ 2ρ`, `d_T(x', q) < 10 + 2ρ` and
`d_{t₀}(z₂, q) ≤ C₀ + 2(10 + 2ρ)` (each time along a minimizing curve that stays in the
controlled region). Chart containment (`Φ*g_{t₀} ≥ (1 - η₁)² δ`, as in (SC-P)'s step (i)) puts
`q = Φ c` with `‖c‖ < r₁ - 3`; `Ψ v = Φ (c + v)` (`wideSlabRecentredChart`) is `η₁`-, hence
`η`-controlled, and `Ψ(B(0, 3r)) ⊆ B_{t₀}(q, 4r)` lies in `B_T(q, 8r) ⊆ B_T(x', 20)`.

*Size.* 200–300 lines; the length-distortion step is shared with (SC-P)'s step (iii)
(`weakBckwdsDevLaterChartBallCapture`), the containment with its step (i).

*Refute note.* Static flat `ℝⁿ`: `Ψ v = q + v`, `d_T = d_σ = d_{t₀}`; the margins
`10 + 2 + 3` hold. -/
def WeakBckwdsDevNoExpansionRowSliceChartStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∀ C₀ : ℝ,
  ∃ κ ρ₁ η₁ r₁ : ℝ, 0 < κ ∧ 0 < ρ₁ ∧ 0 < η₁ ∧ 0 < r₁ ∧
  ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioc (0 : ℝ) r₀, ∀ t₂ ∈ Ioo (-1 : ℝ) 0, ∃ ρ : ℝ, 0 < ρ ∧
  ∀ X : ClosedUnitRicciSource.{u} E, Icc (X.time - 131) X.time ⊆ X.domain.regular →
  ∀ t₀ ∈ Icc (X.time - 2) (X.time - 1), ∀ z₁ z₂ x' : X.data.M,
    weakBckwdsDevDist X t₀ z₁ x' ≤ C₀ → weakBckwdsDevDist X t₀ z₂ x' ≤ C₀ →
    (∀ s ∈ Icc (X.time - 131) X.time, ∀ s' ∈ Icc (X.time - 131) X.time, ∀ w : X.data.M,
      weakBckwdsDevDist X s' z₁ w < ρ₁ →
      Real.sqrt (normSq0S (X.data.S.base.metric s) w 4 (X.data.S.base.rm04 s w)) ≤ κ) →
  ∀ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞,
    Φ.source = Metric.ball 0 r₁ → Φ 0 = (z₂ : ModelChanged E X.data.M) →
    WideSlabChartControlled X t₀ η₁ Φ →
  ∀ z : X.data.M, weakBckwdsDevDist X X.time x' z < 10 →
  ∀ σ ∈ Icc (X.time + t₂ / 2) X.time, ∀ q : X.data.M,
    riemannianEDistOf (X.data.S.base.metric σ) z q ≤ ENNReal.ofReal ρ →
  ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞,
    Ψ.source = Metric.ball 0 (3 * r) ∧ Ψ 0 = (q : ModelChanged E X.data.M) ∧
    (∀ w ∈ Ψ.source, ∃ w' : X.data.M, Ψ w = (w' : ModelChanged E X.data.M) ∧
      weakBckwdsDevDist X X.time x' w' < 20) ∧
    WideSlabChartControlled X t₀ η Ψ

/-! ## The closure -/

/-- **(IG-SC) over (SC-E) and (SC-R)**, with the proved pseudolocality (SC-P)
`weakBckwdsDevPseudolocalFlatBall`. (SC-R) at `(η, C₀)` gives `κ, ρ₁, η₁, r₁, r₀`; (SC-P) at
`(κ, ρ₁)` gives the chart size `(r_P, η_P)` it needs; (SC-E) at `(η_P, r_P)` and at `(η₁, r₁)`
gives two early charts; the first feeds (SC-P) at `t₀ = tᵢ`, the second (SC-R). The rows are
regular on `[Tᵢ - 131, Tᵢ]` once the window is `≥ 131`. -/
theorem weakBckwdsDevNoExpansionCurvBallSliceChart_of_children
    (hE : WeakBckwdsDevNoExpansionFarEarlyChartStatement.{u} E)
    (hR : WeakBckwdsDevNoExpansionRowSliceChartStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L hL η hη hη1
  obtain ⟨C₀, hC₀⟩ := hE n hdim h2n Y X D ε y U ψ h t ht L hL
  obtain ⟨κ, ρ₁, η₁, r₁, hκ, hρ₁, hη₁, hr₁, r₀, hr₀, hrest⟩ := hR η hη hη1 C₀
  obtain ⟨rP, ηP, hrP, hηP, hP⟩ := weakBckwdsDevPseudolocalFlatBall (E := E) κ hκ ρ₁ hρ₁
  obtain ⟨A₁, hA₁⟩ := hC₀ ηP hηP rP hrP
  obtain ⟨A₂, hA₂⟩ := hC₀ η₁ hη₁ r₁ hr₁
  refine ⟨max A₁ A₂, fun A hA R x' hx' => ⟨r₀, hr₀, fun r hr t₂ ht₂ => ?_⟩⟩
  obtain ⟨ρ, hρ, hrow⟩ := hrest r hr t₂ ht₂
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hA₁ A (le_trans (le_max_left _ _) hA) R x' hx',
    hA₂ A (le_trans (le_max_right _ _) hA) R x' hx',
    L.strictMono.tendsto_atTop.eventually (h.window_tendsto.eventually_ge_atTop 131)]
    with i hi₁ hi₂ hwin z hz σ hσ q hq
  obtain ⟨z₁, Φ₁, hs₁, h0₁, hctl₁, hd₁⟩ := hi₁
  obtain ⟨z₂, Φ₂, hs₂, h0₂, hctl₂, hd₂⟩ := hi₂
  have hts := ht (L.subsequence i)
  have hreg : Icc ((X (L.subsequence i)).time - 131) (X (L.subsequence i)).time ⊆
      (X (L.subsequence i)).domain.regular := fun s hs =>
    h.regular _ ⟨by linarith [h.kernel_start (L.subsequence i), hs.1], hs.2⟩
  have ht₀ : t (L.subsequence i) ∈
      Icc ((X (L.subsequence i)).time - 2) ((X (L.subsequence i)).time - 1) :=
    ⟨by linarith [hts.2], by linarith [hts.1]⟩
  have hcurv := hP (X (L.subsequence i)) hreg (t (L.subsequence i)) ht₀ z₁ Φ₁ hs₁ h0₁ hctl₁
  have hctl₂' := (hctl₂ (t (L.subsequence i)) ⟨by linarith [hts.2], le_rfl⟩).1
  obtain ⟨Ψ, hΨs, hΨ0, hΨimg, hΨc⟩ := hrow (X (L.subsequence i)) hreg (t (L.subsequence i))
    ht₀ z₁ z₂ (x' (L.subsequence i)) hd₁ hd₂ hcurv Φ₂ hs₂ h0₂ hctl₂' z hz σ hσ q hq
  exact ⟨Ψ, hΨs, hΨ0, hΨimg, hΨc⟩

end RicciFlow.Bamler.Structure
