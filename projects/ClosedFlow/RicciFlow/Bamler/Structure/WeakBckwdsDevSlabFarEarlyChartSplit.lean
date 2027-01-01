/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarEarlyChartProof

/-! # (R1a-1P) far early charts: split into anchor, pseudolocality and recentring (job J739)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
Claim `Cl_x_pp_no_expansion`, lines 7240–7277; `Thm_limit_from_almost_cone` (Thm 15.80),
lines 5742–5828; Perelman 2002, 10.3; Bamler I, Cor 9.6.

Target: J630's (R1a-1P) `WeakBckwdsDevSlabFarEarlyChartOfEarlyFarStatement`
(`WeakBckwdsDevSlabFarEarlyChartProof.lean`).

## Over-strength check

The target asks, for an early-far row point `(z, s₀)`, for one chart `Φ` about `z` of radius `ρ`
that is `η`-controlled with `|Rm| ≤ η` at every `s ∈ [T - 132, t]`. Static flat rows: the
translated identity chart. Smoothed cone rows: the tip has early separation `≤ C(n)`, so it is
excluded once `A₀` is large. Far from the tip the rows are flat on balls of radius
`≍ r sin(θ₀/2)`. No over-strength found.

## Split

(R1a-1P) ⇐ (P-a) + (P-b) + (P-c), by `weakBckwdsDevSlabFarEarlyChartOfEarlyFar_of_children`:

* **(P-a)** `WeakBckwdsDevSlabFarEarlyAnchorStatement`, the limit argument. An early-far row point
  has a row anchor `z′` at time `T - 133`. A chart of any prescribed radius `A′` about `z′` is
  `η′`-controlled with `|Rm| ≤ η′` at `T - 133`, and `ν_{z, s₀; T-133}` gives mass `≥ 4/5` to
  `B_{T-133}(z′, R₀)`. Here `R₀` is chosen before `A′`.
* **(P-b)** `WeakBckwdsDevEarlyAnchorPseudolocalStatement`, generic. It is pseudolocality forward
  from `T - 133` on the cylinder `B_{T-133}(z′, R) × [T - 133, T]`.
* **(P-c)** `WeakBckwdsDevEarlyAnchorRecentreStatement`, generic. `P*`-containment puts `z`
  inside the flat cylinder. The anchor chart, recentred at `z`, stays controlled on
  `[T - 132, t₀]`. It is split further by `weakBckwdsDevEarlyAnchorRecentre_of_children` into
  (P-c1) `WeakBckwdsDevEarlyAnchorContainmentStatement` and (P-c2)
  `WeakBckwdsDevEarlyAnchorRecentreNearStatement`. The four-leaf closer is
  `weakBckwdsDevSlabFarEarlyChartOfEarlyFar_of_leaves`.

Order of choices in the glue: `R₀` from (P-a); `(R, η″, η₁)` from (P-c) at `(η, ρ, R₀)`;
`(A₁, η′)` from (P-b) at `(η″, R)`; and `A₀` from (P-a) at `A′ = max A₁ R`, `min η′ η₁`.

Nothing here uses hDevWA, any spine box, hFS, (F-reg), (R-1), (R-1a), (R1a-1T), `hstar`,
`NashRow*`, `hessTensorAt`, `Box216BridgeTransport`, (SC), (SC-a), (SC-P), (FX), (WC1), (WC2),
(PW-*), (K′), (D), (D-K), (K1), (K1-a), `LemWeakBckwdsPseudo` or the `CurvBall` leaves. No
single-circle link, no time-shift invariance and no `d_s|ℛ = d_g` is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **(P-a) the regular early anchor** (Bamler III, lines 7262–7277; Thm 15.80, lines
5742–5828). Fix `C`. Then there is `R₀ > 0` with the following property. For every `A′, η′ > 0`
there is `A₀` such that for every `D'`, eventually along `L`, every row point `(z, s₀)` with
`s₀ ∈ [T - 131, t]`, early separation `≥ A₀`, own-time far-ness `≤ D'` and `|yⱼ| ≤ C` has an
anchor `z′` and a chart `Ψ : B(0, A′) → M` with `Ψ 0 = z′`. At `T - 133` the chart is
`η′`-controlled with `|Rm| ≤ η′` on its image, and
`ν_{z, s₀; T-133}(B_{T-133}(z′, R₀)) ≥ 4/5`.

*Why true* (contradiction, `A₀` fixed first). Take a sub-subsequence with an `𝔽`-limit. By
Thm 15.80 (`k = n - 2`) the regular part is static: `ℛ = (M′ × ℝⁿ⁻²) × ℝ₋`, where `M′ ⊇ C(N′)`
minus its vertex and `N′` is a finite union of circles. Bounded own-time far-ness `≤ D'` keeps the
points in a compact region. Pass `ν_{zₖ, s₀ₖ}` to a conjugate heat flow `μ`. Then
`Var μ_{-133} ≤ 133 Hₙ`, so with `R₀ = 4 √(10 · 133 Hₙ)` some ball `B(c, R₀/4)` carries mass
`≥ 9/10`. The separation of `μ_{-133}` from `ν_{x∞; -133}` is `≥ A₀`, and
`∫ |y∞|² dμ_{-133} ≤ C² + 266`. So the cone radius of `c` is `≥ A₀ - C(n, C)`. Since `ℛ` has full
`μ`-measure (Bamler II), pick a **regular** `z′∞ ∈ B(c, R₀/4) ∩ ℛ`. The angle floor
`θⱼ ≥ θ₀(n, Y)` comes from noncollapsing in the Thm 15.80 Claim (line 5804), not from `L.Link`.
With it, `B(z′∞, 2A′)` is Euclidean and relatively compact in `ℛ` once
`A₀ ≥ C(n, C) + 2A′ / sin(θ₀/2) + R₀`. Smooth convergence on compact subsets of `ℛ`
(`limitRowSmoothConvergenceAlong'`) gives row points `z′ₖ → z′∞` and charts that are
`η′`-controlled with `|Rm| ≤ η′`. Timewise convergence at `-133` (the limit is static) gives
`ν_{zₖ, s₀ₖ; T-133}(B(z′ₖ, R₀)) ≥ 4/5`. This contradicts badness. The limit point of the `zₖ`
is never claimed to be regular, and only `d ≤` the length metric is used.

*Refute note.* Static flat rows: `z′` is a centre of `ν_{z, s₀; T-133}` and `Ψ` is a translated
identity chart. Smoothed cone rows of angle `< 2π`: the tip has separation `≤ C(n)` and is
excluded. Size: 300–450. Split further: (P-a1) the limit anchor `z′∞` with its Euclidean ball;
(P-a2) the transfer to rows (charts, and mass by timewise `𝔽`-convergence). -/
def WeakBckwdsDevSlabFarEarlyAnchorStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C : ℝ, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ A' : ℝ, 0 < A' → ∀ η' : ℝ, 0 < η' → ∃ A₀ : ℝ, ∀ D' : ℝ,
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ z : (X (L.subsequence k)).data.M,
      A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k)) s₀ z →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ≤ D' →
      (∀ j, |y (L.subsequence k) j s₀ z| ≤ C) →
      ∃ z' : (X (L.subsequence k)).data.M,
      ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Ψ.source = Metric.ball 0 A' ∧
        Ψ 0 = (z' : ModelChanged E (X (L.subsequence k)).data.M) ∧
        WideSlabChartControlled (X (L.subsequence k)) ((X (L.subsequence k)).time - 133) η' Ψ ∧
        (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) A',
          Real.sqrt (normSq0S ((X (L.subsequence k)).data.S.base.metric
              ((X (L.subsequence k)).time - 133)) (Ψ v) 4
            ((X (L.subsequence k)).data.S.base.rm04 ((X (L.subsequence k)).time - 133) (Ψ v)))
            ≤ η') ∧
        (4 / 5 : ℝ≥0∞) ≤
          conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel s₀ z ((X (L.subsequence k)).time - 133)
            {w | weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - 133)
              z' w < R₀}

variable (E) in
/-- **(P-b) pseudolocality forward from `T - 133`** (Perelman 2002, 10.3; closed form
`RicciFlow.Pseudolocality.closed_pseudolocality`; Bamler III, lines 7270–7274). For `η″, R > 0`
there are `A₁ > 0` and `0 < η′ ≤ 1` with the following property. Let `X` be regular on
`[T - 133, T]`, and let `Ψ : B(0, A′) → M`, `A′ ≥ A₁`, `Ψ 0 = z′`, be `η′`-controlled for
`g_{T-133}` with `|Rm|(g_{T-133}) ≤ η′` on its image. Then `|Rm|(g_s)(w) ≤ η″` for all
`s ∈ [T - 133, T]` and all `w` with `d_{T-133}(z′, w) < R`.

*Why true.* Put `r = A₁/4` and take `A₁ ≥ 8(R + 1)`. (i) Chart containment, as in J620's
(P1) argument: `B_{T-133}(z′, R + r) ⊆ Ψ(B(0, (R + r)/(1 - η′)))`. So for
`w ∈ B_{T-133}(z′, R)` the ball `B_{T-133}(w, r)` lies in the image, carries `|Rm| ≤ η′ ≤ r⁻²`,
and has volume `≥ (1 - η′)ⁿ(1 + η′)⁻ⁿ ωₙ rⁿ ≥ (1 - δ_P) ωₙ rⁿ`. (ii) Perelman 10.3 at `w` gives
`|Rm|(w, s) ≤ (ε_P r)⁻²` for `s ∈ [T - 133, T - 133 + (ε_P r)²]`. Take
`r ≥ ε_P⁻¹ max(√133, η″^{-1/2})`. The bound is pointwise at `w`, so no distance distortion is
needed.

*Refute note.* Static flat `ℝⁿ`, or a flat torus of large injectivity radius: `Rm ≡ 0`. The
curvature hypothesis at `T - 133` is kept; without it one needs Perelman 10.1. Size: 150–250.
Copy the chart-containment and volume steps of the proved (SC-P) children
(`WeakBckwdsDevPseudolocalFlatBallChildrenProof.lean`) with the window shifted. -/
def WeakBckwdsDevEarlyAnchorPseudolocalStatement : Prop :=
  ∀ η'' : ℝ, 0 < η'' → ∀ R : ℝ, 0 < R → ∃ A₁ η' : ℝ, 0 < A₁ ∧ 0 < η' ∧ η' ≤ 1 ∧
  ∀ A' : ℝ, A₁ ≤ A' →
  ∀ X : ClosedUnitRicciSource.{u} E, Icc (X.time - 133) X.time ⊆ X.domain.regular →
  ∀ (z' : X.data.M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞),
    Ψ.source = Metric.ball 0 A' → Ψ 0 = (z' : ModelChanged E X.data.M) →
    WideSlabChartControlled X (X.time - 133) η' Ψ →
    (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) A',
      Real.sqrt (normSq0S (X.data.S.base.metric (X.time - 133)) (Ψ v) 4
        (X.data.S.base.rm04 (X.time - 133) (Ψ v))) ≤ η') →
    ∀ s ∈ Icc (X.time - 133) X.time, ∀ w : X.data.M,
      weakBckwdsDevDist X (X.time - 133) z' w < R →
      Real.sqrt (normSq0S (X.data.S.base.metric s) w 4 (X.data.S.base.rm04 s w)) ≤ η''

variable (E) in
/-- **(P-c) `P*`-containment and recentring** (Bamler I, Cor 9.6; Bamler III, lines 7274–7277).
For `η, ρ, R₀ > 0` there are `R, η″ > 0` and `0 < η₁ ≤ 1` with the following property. Let `X`
have its kernel slab regular and starting by `T - 133`, and let `t₀ ∈ [T - 2, T - 1]` and
`s₀ ∈ [T - 131, t₀]`. Let `Ψ : B(0, A′) → M`, `A′ ≥ R`, `Ψ 0 = z′`, be `η₁`-controlled for
`g_{T-133}`. Suppose `|Rm|(g_s) ≤ η″` on `B_{T-133}(z′, R) × [T - 133, T]` and
`ν_{z, s₀; T-133}(B_{T-133}(z′, R₀)) ≥ 4/5`. Then some chart `Φ : B(0, ρ) → M`, `Φ 0 = z`, is
`η`-controlled with `|Rm| ≤ η` on its image at every `s ∈ [T - 132, t₀]`.

*Why true.* (i) Containment by barriers: let `u` solve the heat equation from `T - 133` with a
cutoff of `B_{T-133}(z′, 2R₀)` as initial data, so `u(z, s₀) ≥ 4/5`. In the almost flat, almost
static cylinder, `u ≤ G + |Ψ⁻¹|²/R² + 2n·133/R²`, where `G` is the Euclidean solution. So
`u ≤ 1/3` on `∂B_{T-133}(z′, R/2)` and, by the maximum principle outside, everywhere off
`B_{T-133}(z′, R₁)`, where `R₁ = 4R₀ + C(n)`. Hence `d_{T-133}(z′, z) < R₁`. (ii) Recentring:
`Φ(v) = Ψ(Ψ⁻¹ z + v)` on `B(0, ρ)` (compare the proved `wideSlabChartRecentre`,
`WideSlabChartRecentreProof.lean`). Its image lies in `B_{T-133}(z′, 2(R₁ + ρ)) ⊆ B(z′, R)`. There
`|∂ₛ g| ≤ C(n) η″`, so over time `≤ 133` the pullback metrics stay within `e^{± 133 C(n) η″}` of
`Ψ*g_{T-133}`. Take `η₁, η″` small and `R ≥ 4(R₁ + ρ)`.

*Refute note.* Static flat `ℝⁿ`: `ν_{z, s₀; T-133}` is the Gaussian about `z`, and mass `4/5` in
`B(z′, R₀)` forces `|z - z′| ≤ R₀ + √(266 n · 5)`. The kernel slab hypotheses are kept: off its
slab `X.kernel` is unconstrained. Size: 200–300. Split as (P-c1) containment and (P-c2)
recentring. -/
def WeakBckwdsDevEarlyAnchorRecentreStatement : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ → ∀ R₀ : ℝ, 0 < R₀ →
  ∃ R η'' η₁ : ℝ, 0 < R ∧ 0 < η'' ∧ 0 < η₁ ∧ η₁ ≤ 1 ∧
  ∀ A' : ℝ, R ≤ A' →
  ∀ X : ClosedUnitRicciSource.{u} E, Icc X.kernelStart X.time ⊆ X.domain.regular →
  X.kernelStart ≤ X.time - 133 →
  ∀ t₀ ∈ Icc (X.time - 2) (X.time - 1), ∀ s₀ ∈ Icc (X.time - 131) t₀,
  ∀ (z z' : X.data.M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞),
    Ψ.source = Metric.ball 0 A' → Ψ 0 = (z' : ModelChanged E X.data.M) →
    WideSlabChartControlled X (X.time - 133) η₁ Ψ →
    (∀ s ∈ Icc (X.time - 133) X.time, ∀ w : X.data.M,
      weakBckwdsDevDist X (X.time - 133) z' w < R →
      Real.sqrt (normSq0S (X.data.S.base.metric s) w 4 (X.data.S.base.rm04 s w)) ≤ η'') →
    (4 / 5 : ℝ≥0∞) ≤
      conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z (X.time - 133)
        {w | weakBckwdsDevDist X (X.time - 133) z' w < R₀} →
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (ModelChanged E X.data.M) ∞,
      Φ.source = Metric.ball 0 ρ ∧ Φ 0 = (z : ModelChanged E X.data.M) ∧
      ∀ s ∈ Icc (X.time - 132) t₀,
        WideSlabChartControlled X s η Φ ∧
        ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ,
          Real.sqrt (normSq0S (X.data.S.base.metric s) (Φ v) 4
            (X.data.S.base.rm04 s (Φ v))) ≤ η

/-! ## (P-c) split: containment and recentring -/

variable (E) in
/-- **(P-c1) `P*`-containment** (Bamler I, Cor 9.6). For `R₀ > 0` there are
`0 < R₁ ≤ R₂` and `0 < η₂ ≤ 1` with the following property. Let `X` have its kernel slab regular
and starting by `T - 133`, and let `s₀ ∈ [T - 131, T - 1]`. Let `Ψ : B(0, A′) → M`, `A′ ≥ R₂`,
`Ψ 0 = z′`, be `η₂`-controlled for `g_{T-133}`. Suppose `|Rm|(g_s) ≤ η₂` on
`B_{T-133}(z′, R₂) × [T - 133, T]` and `ν_{z, s₀; T-133}(B_{T-133}(z′, R₀)) ≥ 4/5`. Then
`d_{T-133}(z′, z) < R₁`.

*Why true.* This is the barrier argument (i) of (P-c), with `R₁ = 4R₀ + C(n)` and `R₂ ≥ 8R₁`.
*Refute note.* Static flat `ℝⁿ`: mass `4/5` of the Gaussian about `z` in `B(z′, R₀)` forces
`|z - z′| ≤ R₀ + √(1330 n)`. Size: 150–250. -/
def WeakBckwdsDevEarlyAnchorContainmentStatement : Prop :=
  ∀ R₀ : ℝ, 0 < R₀ → ∃ R₁ R₂ η₂ : ℝ, 0 < R₁ ∧ R₁ ≤ R₂ ∧ 0 < η₂ ∧ η₂ ≤ 1 ∧
  ∀ A' : ℝ, R₂ ≤ A' →
  ∀ X : ClosedUnitRicciSource.{u} E, Icc X.kernelStart X.time ⊆ X.domain.regular →
  X.kernelStart ≤ X.time - 133 →
  ∀ s₀ ∈ Icc (X.time - 131) (X.time - 1),
  ∀ (z z' : X.data.M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞),
    Ψ.source = Metric.ball 0 A' → Ψ 0 = (z' : ModelChanged E X.data.M) →
    WideSlabChartControlled X (X.time - 133) η₂ Ψ →
    (∀ s ∈ Icc (X.time - 133) X.time, ∀ w : X.data.M,
      weakBckwdsDevDist X (X.time - 133) z' w < R₂ →
      Real.sqrt (normSq0S (X.data.S.base.metric s) w 4 (X.data.S.base.rm04 s w)) ≤ η₂) →
    (4 / 5 : ℝ≥0∞) ≤
      conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z (X.time - 133)
        {w | weakBckwdsDevDist X (X.time - 133) z' w < R₀} →
    weakBckwdsDevDist X (X.time - 133) z' z < R₁

variable (E) in
/-- **(P-c2) recentring the anchor chart** (Bamler III, lines 7275–7277). For `η, ρ, R₁ > 0`
there are `R, η″ > 0` and `0 < η₁ ≤ 1` with the following property. Let `X` be regular on
`[T - 133, T]` and `t₀ ∈ [T - 2, T - 1]`. Let `Ψ : B(0, A′) → M`, `A′ ≥ R`, `Ψ 0 = z′`, be
`η₁`-controlled for `g_{T-133}`, with `|Rm|(g_s) ≤ η″` on `B_{T-133}(z′, R) × [T - 133, T]`
and `d_{T-133}(z′, z) < R₁`. Then some chart `Φ : B(0, ρ) → M`, `Φ 0 = z`, is `η`-controlled
with `|Rm| ≤ η` on its image at every `s ∈ [T - 132, t₀]`.

*Why true.* This is step (ii) of (P-c): `Φ(v) = Ψ(Ψ⁻¹ z + v)`, by chart containment
`|Ψ⁻¹ z| ≤ R₁/(1 - η₁)`, and the metric distortion `e^{± 133 C(n) η″}` from `|∂ₛ g| ≤ C(n) η″`
on the cylinder. Take `R ≥ 4(R₁ + ρ + 1)`. Compare the proved `wideSlabChartRecentre`.
*Refute note.* Static flat `ℝⁿ`: `Φ = z + id`. Size: 150–250. -/
def WeakBckwdsDevEarlyAnchorRecentreNearStatement : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ → ∀ R₁ : ℝ, 0 < R₁ →
  ∃ R η'' η₁ : ℝ, 0 < R ∧ 0 < η'' ∧ 0 < η₁ ∧ η₁ ≤ 1 ∧
  ∀ A' : ℝ, R ≤ A' →
  ∀ X : ClosedUnitRicciSource.{u} E, Icc (X.time - 133) X.time ⊆ X.domain.regular →
  ∀ t₀ ∈ Icc (X.time - 2) (X.time - 1),
  ∀ (z z' : X.data.M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞),
    Ψ.source = Metric.ball 0 A' → Ψ 0 = (z' : ModelChanged E X.data.M) →
    WideSlabChartControlled X (X.time - 133) η₁ Ψ →
    (∀ s ∈ Icc (X.time - 133) X.time, ∀ w : X.data.M,
      weakBckwdsDevDist X (X.time - 133) z' w < R →
      Real.sqrt (normSq0S (X.data.S.base.metric s) w 4 (X.data.S.base.rm04 s w)) ≤ η'') →
    weakBckwdsDevDist X (X.time - 133) z' z < R₁ →
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (ModelChanged E X.data.M) ∞,
      Φ.source = Metric.ball 0 ρ ∧ Φ 0 = (z : ModelChanged E X.data.M) ∧
      ∀ s ∈ Icc (X.time - 132) t₀,
        WideSlabChartControlled X s η Φ ∧
        ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ,
          Real.sqrt (normSq0S (X.data.S.base.metric s) (Φ v) 4
            (X.data.S.base.rm04 s (Φ v))) ≤ η

/-- **(P-c) over (P-c1) and (P-c2).** (P-c1) at `R₀` gives `(R₁, R₂, η₂)`, and (P-c2) at
`(η, ρ, R₁)` gives `(R, η″, η₁)`. The output is `(max R R₂, min η″ η₂, min η₁ η₂)`. -/
theorem weakBckwdsDevEarlyAnchorRecentre_of_children
    (h1 : WeakBckwdsDevEarlyAnchorContainmentStatement.{u} E)
    (h2 : WeakBckwdsDevEarlyAnchorRecentreNearStatement.{u} E) :
    WeakBckwdsDevEarlyAnchorRecentreStatement.{u} E := by
  intro η hη ρ hρ R₀ hR₀
  obtain ⟨R₁, R₂, η₂, hR₁, hR₁₂, hη₂, hη₂1, h1'⟩ := h1 R₀ hR₀
  obtain ⟨R, η'', η₁, hR, hη'', hη₁, hη₁1, h2'⟩ := h2 η hη ρ hρ R₁ hR₁
  refine ⟨max R R₂, min η'' η₂, min η₁ η₂, lt_of_lt_of_le hR (le_max_left _ _),
    lt_min hη'' hη₂, lt_min hη₁ hη₂, (min_le_left _ _).trans hη₁1, ?_⟩
  intro A' hA' X hslab hstart t₀ ht₀ s₀ hs₀ z z' Ψ hsrc h0 hctl hcyl hmass
  have hmin : 0 ≤ min η₁ η₂ := le_of_lt (lt_min hη₁ hη₂)
  have hreg : Icc (X.time - 133) X.time ⊆ X.domain.regular := fun s hs =>
    hslab ⟨by linarith [hs.1], hs.2⟩
  have hnear : weakBckwdsDevDist X (X.time - 133) z' z < R₁ :=
    h1' A' ((le_max_right _ _).trans hA') X hslab hstart s₀ ⟨hs₀.1, hs₀.2.trans ht₀.2⟩
      z z' Ψ hsrc h0 (hctl.mono hmin (min_le_right _ _) hη₂1)
      (fun s hs w hw => (hcyl s hs w (lt_of_lt_of_le hw (le_max_right _ _))).trans
        (min_le_right _ _)) hmass
  exact h2' A' ((le_max_left _ _).trans hA') X hreg t₀ ht₀ z z' Ψ hsrc h0
    (hctl.mono hmin (min_le_left _ _) hη₁1)
    (fun s hs w hw => (hcyl s hs w (lt_of_lt_of_le hw (le_max_left _ _))).trans
      (min_le_left _ _)) hnear

/-! ## The glue -/

/-- **(R1a-1P) over (P-a), (P-b) and (P-c).** `R₀` comes from (P-a). Then (P-c) at
`(η, ρ, R₀)` gives `(R, η″, η₁)`, and (P-b) at `(η″, R)` gives `(A₁, η′)`. Finally (P-a) at
`A′ = max A₁ R` and `min η′ η₁` gives `A₀`. Eventually the rows have kernel slab start
`≤ T - 133` (`hrows.window_tendsto`). The anchor chart then feeds (P-b), whose flat cylinder,
together with the anchor mass, feeds (P-c) at `t₀ = t`. -/
theorem weakBckwdsDevSlabFarEarlyChartOfEarlyFar_of_children
    (ha : WeakBckwdsDevSlabFarEarlyAnchorStatement.{u} E)
    (hb : WeakBckwdsDevEarlyAnchorPseudolocalStatement.{u} E)
    (hc : WeakBckwdsDevEarlyAnchorRecentreStatement.{u} E) :
    WeakBckwdsDevSlabFarEarlyChartOfEarlyFarStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨R₀, hR₀, ha'⟩ := ha n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  obtain ⟨R, η'', η₁, hR, hη'', hη₁, hη₁1, hc'⟩ := hc η hη ρ hρ R₀ hR₀
  obtain ⟨A₁, η', hA₁, hη', hη'1, hb'⟩ := hb η'' hη'' R hR
  obtain ⟨A₀, hA₀⟩ := ha' (max A₁ R) (lt_of_lt_of_le hA₁ (le_max_left _ _))
    (min η' η₁) (lt_min hη' hη₁)
  refine ⟨A₀, fun D' => ?_⟩
  filter_upwards [hA₀ D',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 133)]
    with k hk hwin s₀ hs₀ z hlo hup hy
  obtain ⟨z', Ψ, hsrc, h0, hctl, hcurv, hmass⟩ := hk s₀ hs₀ z hlo hup hy
  have hts := ht (L.subsequence k)
  have hstart : (X (L.subsequence k)).kernelStart ≤ (X (L.subsequence k)).time - 133 := by
    linarith [hrows.kernel_start (L.subsequence k)]
  have hreg : Icc ((X (L.subsequence k)).time - 133) (X (L.subsequence k)).time ⊆
      (X (L.subsequence k)).domain.regular := fun s hs =>
    hrows.regular _ ⟨by linarith [hs.1], hs.2⟩
  have hmin : 0 ≤ min η' η₁ := le_of_lt (lt_min hη' hη₁)
  have hcyl := hb' (max A₁ R) (le_max_left _ _) (X (L.subsequence k)) hreg z' Ψ hsrc h0
    (hctl.mono hmin (min_le_left _ _) hη'1)
    (fun v hv => (hcurv v hv).trans (min_le_left _ _))
  exact hc' (max A₁ R) (le_max_right _ _) (X (L.subsequence k)) (hrows.regular _) hstart
    (t (L.subsequence k)) ⟨by linarith [hts.2], by linarith [hts.1]⟩ s₀ hs₀ z z' Ψ hsrc h0
    (hctl.mono hmin (min_le_right _ _) hη₁1) hcyl hmass

/-- **(R1a-1P) over its four leaves** (P-a), (P-b), (P-c1), (P-c2). -/
theorem weakBckwdsDevSlabFarEarlyChartOfEarlyFar_of_leaves
    (ha : WeakBckwdsDevSlabFarEarlyAnchorStatement.{u} E)
    (hb : WeakBckwdsDevEarlyAnchorPseudolocalStatement.{u} E)
    (hc1 : WeakBckwdsDevEarlyAnchorContainmentStatement.{u} E)
    (hc2 : WeakBckwdsDevEarlyAnchorRecentreNearStatement.{u} E) :
    WeakBckwdsDevSlabFarEarlyChartOfEarlyFarStatement.{u} E :=
  weakBckwdsDevSlabFarEarlyChartOfEarlyFar_of_children ha hb
    (weakBckwdsDevEarlyAnchorRecentre_of_children hc1 hc2)

end RicciFlow.Bamler.Structure
