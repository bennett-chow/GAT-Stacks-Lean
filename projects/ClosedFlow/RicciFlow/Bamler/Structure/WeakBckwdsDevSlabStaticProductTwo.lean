/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarEarlyAnchorSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevLimitFarMomentSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabWorldlineSurvivalBandRedesign

/-! # (SP2) the slab-limit static product at `k = n - 2` (job J764)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Thm_limit_from_almost_cone` (Thm 15.80)
at `k = n - Δ`, `Δ = 2` (statement l.5754, Claim l.5812–5822, completeness l.5826–5833), used
in `Lem_weak_bckwds_pseudo` at l.7186–7199 and l.7262–7282. Audit: J756,
the project notes, §5.

* **(SP2)** `WeakBckwdsDevSlabStaticProductTwoStatement`. Along every `𝔽`-limit of the slab
  rows, every regular point `x` at a time `< 0` in a row radial band `(q₀, G)`, `q₀ > 0`,
  survives (worldline of `∂_𝔱` inside `ℛ`) at every time of `(-∞, 0)`. This is the
  `ℛ ∩ {q∞ > 0} = (C(N)∖vertex × ℝⁿ⁻²) × ℝ₋` part of Thm 15.80 at `Δ = 2`. It is hsv_band
  (J624) with the window `[-131, -1]` / `(-132, -1/2)` widened to `(-∞, 0)`. The widening is
  needed: (P-a2) anchors at `T - 133`, i.e. at limit time `-133`, and (KC-c-mv) integrates over
  `ℛ_s` for `s ∈ [-132, 𝔱(q∞)]`.
* `weakBckwdsDevSlabLimitBandWorldlineSurvival_of_staticProductTwo` (proved): hsv_band ⇐ (SP2).
* `weakBckwdsDevSlabStaticProductTwo_of_children` (proved): (SP2) ⇐ (SP2-bwd) + (SP2-fwd).
* `weakBckwdsDevSlabFarEarlyCentreAnchor_of_staticProductTwo` (proved): (P-a2) ⇐ (SP2) +
  (P-a2-P) `WeakBckwdsDevSlabFarEarlyCentreAnchorOfProductStatement`.
* `weakBckwdsDevLimitGaussRadiusMeanValue_of_staticProductTwo` (proved): (KC-c-mv) ⇐ (SP2) +
  (KC-mv-P) `WeakBckwdsDevLimitGaussRadiusMeanValueOfProductStatement`.

The `Δ = 2` inputs of the children are only the proved, hypothesis-free
`workingAssumptionTwo`, `canonicalSplittingRegularity_two_proved` and
`splitConeLimitStatementGen'_two_proved` (coordinator decision after J756). Nothing here uses
hDevWA, any spine box, CSR(n, Δ ≥ 3), structure theory at `Δ ≥ 3`, `hstar`,
`NashRowOriginalRadius*`, `hessTensorAt`, `Box216BridgeTransport`, SC, SC-a, FX, WC1, WC2,
PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, the `CurvBall` leaves,
`Thm1569PoleNashConvergenceStatement`, `Thm1569PoleTopSingularNullStatement`, `d_s|ℛ = d_g`,
a single-circle link or time-shift invariance. The (F2-a) witness is not reused across
statements; hKSL is not touched.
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

/-! ## Survival on a window along every slab limit of `L` -/

/-- **Band points survive on `J(𝔱(x))` along every slab limit of `L`.** For every
`𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows of `L` and any compatibility witness, every regular
point `x` with `𝔱(x) < 0` lying in a row radial band `(q₀, G)` with `q₀ > 0` survives at every
time of `J(𝔱(x))`. (SP2) is the case `J = (-∞, 0)`. -/
def WeakBckwdsDevSlabBandSurvivesOn [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (L : SplitConeLimitGen n (n - 2) 1 X y t) (J : ℝ → Set ℝ) : Prop :=
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (hI : Rl.times.OrdConnected) (hIn : Rl.times.Nontrivial)
    (hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart)
    (x : Rl.flow.regularPart), ((x : Rl.flow.SpaceTime).time : ℝ) < 0 →
  ∀ q₀ G : ℝ, 0 < q₀ →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j))) x.val q₀ G →
    J ((x : Rl.flow.SpaceTime).time : ℝ) ⊆
      (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x

/-! ## (SP2) and its two halves -/

variable (E) in
/-- **(SP2) the slab-limit static product at `k = n - 2`** (Bamler III, Thm 15.80 at
`k = n - Δ`, `Δ = 2`, l.5754, l.5812–5833; l.7186–7199). For hDevWA rows and every
row-maximal `L` of age `[1, 2]`, along every `𝔽`-limit of the slab rows, every regular point
`x` with `𝔱(x) < 0` in a row radial band `(q₀, G)`, `q₀ > 0`, survives at every time of
`(-∞, 0)`.

*Why true.* Claim l.5812–5822 with `Aspt_working_ass` at `Δ = 2` (`workingAssumptionTwo`,
proved) and `Lem_tdrrm`: points with `q∞ > r²` have `r̃_Rm ≥ c(Y) r`. By
`eq_q_infty_idenitities`, `∂_𝔱 q∞ = 0` and `∂_𝔱 y∞ = 0` on `ℛ`, so along the worldline of `x`
the radius stays `≥ c(Y) √q₀`. l.5826–5833: every trajectory of `∂_𝔱` is defined on some
`(-∞, t*)`, and `t* < 0` would force `f∞ → ∞`, contradicting the static form of
`f∞ = W∞ + (q∞ + |y∞|²)/(4|t|)`; "any such trajectory is defined over `ℝ₋`". The almost-static
tolerance `ε i → 0` controls every compact subwindow of `(-∞, 0)`.

*Refute note.* Static `ℝⁿ` (`N = S¹` of length `2π`): every worldline survives forever. Static
cone `C(S¹_θ) × ℝⁿ⁻²`, `θ < 2π`: band points stay at cone radius `≥ √q₀`, off the singular
axis. Size: 400–600, via (SP2-bwd) and (SP2-fwd). -/
def WeakBckwdsDevSlabStaticProductTwoStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
    WeakBckwdsDevSlabBandSurvivesOn h L fun _ => Iio 0

variable (E) in
/-- **(SP2-bwd) backward survival of band points** (Bamler III, l.5826–5828, "defined on an
interval of the form `(-∞, t*)`"). Setting of (SP2); every band point `x` survives at every
time `≤ 𝔱(x)`.

*Why true.* `Lem_tdrrm` (g) steps backward by `r̃²`, with `r̃ ≥ c(Y) √q₀` along the worldline
(Claim l.5812–5822 at `Δ = 2`, `workingAssumptionTwo`; `∂_𝔱 q∞ = 0`). The hsv_band children
(B-1) `WeakBckwdsDevSlabBackwardRadiusStepStatement`, (B-2) and (B-3) do this on
`(-132, 𝔱(x)]`; here on `(-∞, 𝔱(x)]`. Size: 200–300 (the window-free version of (B-1)–(B-3)). -/
def WeakBckwdsDevSlabStaticProductTwoBackwardStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
    WeakBckwdsDevSlabBandSurvivesOn h L fun a => Iic a

variable (E) in
/-- **(SP2-fwd) forward survival of band points** (Bamler III, l.5826–5833). Setting of (SP2);
every band point `x` survives at every time of `[𝔱(x), 0)`.

*Why true.* First exit: a first death `T* < 0` gives `K(x∞; γ(t)) → 0` as `t ↗ T*`
(`Lem_tdrrm`, radius floor `c(Y) √q₀` from the Claim at `Δ = 2`), while
`K(x∞; γ(t)) = (4π|t|)^{-n/2} e^{-f∞}` with `f∞ = W∞ + (q∞ + |y∞|²)/(4|t|)` and `q∞`, `y∞`
constant along `γ` stays bounded below. The hsv_band children (F1-R-band), (F1-0a/b),
(G-a/b) do this up to `-1/2`; here up to `0`. Size: 250–350. -/
def WeakBckwdsDevSlabStaticProductTwoForwardStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
    WeakBckwdsDevSlabBandSurvivesOn h L fun a => Ico a 0

/-- **(SP2) ⇐ (SP2-bwd) + (SP2-fwd)**: `(-∞, 0) ⊆ (-∞, a] ∪ [a, 0)`. -/
theorem weakBckwdsDevSlabStaticProductTwo_of_children
    (hB : WeakBckwdsDevSlabStaticProductTwoBackwardStatement.{u} E)
    (hF : WeakBckwdsDevSlabStaticProductTwoForwardStatement.{u} E) :
    WeakBckwdsDevSlabStaticProductTwoStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G hq₀
    hb s hs
  rcases le_or_gt s ((x : Rl.flow.SpaceTime).time : ℝ) with hle | hlt
  · exact hB n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G
      hq₀ hb hle
  · exact hF n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G
      hq₀ hb ⟨hlt.le, hs⟩

/-- **hsv_band ⇐ (SP2).** The window `(-132, -1/2)` lies in `(-∞, 0)`. -/
theorem weakBckwdsDevSlabLimitBandWorldlineSurvival_of_staticProductTwo
    (hSP : WeakBckwdsDevSlabStaticProductTwoStatement.{u} E) :
    WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G hq₀
    hb s hs
  exact hSP n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x
    (by linarith [hx.2]) q₀ G hq₀ hb (mem_Iio.2 (by linarith [hs.2]))

/-! ## (P-a2) over (SP2) -/

variable (E) in
/-- **(P-a2-P) the regular anchor, given the static product** (Bamler III, l.7262–7282,
`Cl_x_pp_no_expansion`). The statement of (P-a2) `WeakBckwdsDevSlabFarEarlyCentreAnchorStatement`
for rows whose slab limits satisfy the (SP2) conclusion.

*Why true* (contradiction, as in (P-a2)). Pass to a sub-subsequence with an `𝔽`-limit; the
centres converge to `c∞ ∈ 𝒳_{-133}` with `μ_{-133}(B̄(c∞, R₁)) ≥ 4/5`, at cone radius
`≥ A₀ - C(n, C, R₁)` (W₁-separation, variance, `|y∞| ≤ C`). `ℛ` has full measure, so there is a
regular `z′∞` with `d(c∞, z′∞) < R₁`, in a band `q∞ ≥ q₀ > 0` for `A₀` large. On the slice at
`t∞ ∈ [-2, -1]` the band region is a flat cone sector times `ℝⁿ⁻²`
(`splitConeLimitStatementGen'_two_proved`, Thm 15.80 at `(n - 2, 1, 2)`, slice level). The
hypothesis (SP2) carries it along `∂_𝔱` to `-133`; the flow is Ricci flat on `ℛ`
(`eq_q_infty_idenitities`), so the metric is static and `B(z′∞, 2A′)` is Euclidean and
relatively compact in `ℛ_{-133}`. Smooth convergence on `ℛ` gives `z′ₖ → z′∞` with
`η′`-controlled charts and `|Rm| ≤ η′`, and timewise convergence gives `d(cₖ, z′ₖ) < R₁`.
Split: (P-a2-P-lim) the limit anchor with its Euclidean ball (150–250), (P-a2-P-row) the
transfer to rows (150–250). -/
def WeakBckwdsDevSlabFarEarlyCentreAnchorOfProductStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  WeakBckwdsDevSlabBandSurvivesOn h L (fun _ => Iio 0) →
  ∀ C R₁ : ℝ, 0 < R₁ → ∀ A' : ℝ, 0 < A' → ∀ η' : ℝ, 0 < η' → ∃ A₀ : ℝ, ∀ D' : ℝ,
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ z : (X (L.subsequence k)).data.M,
      A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k)) s₀ z →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ≤ D' →
      (∀ j, |y (L.subsequence k) j s₀ z| ≤ C) →
      ∀ c : (X (L.subsequence k)).data.M,
      (4 / 5 : ℝ≥0∞) ≤
          conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel s₀ z ((X (L.subsequence k)).time - 133)
            {w | weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - 133)
              c w < R₁} →
      ∃ z' : (X (L.subsequence k)).data.M,
      ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - 133) c z' < R₁ ∧
        Ψ.source = Metric.ball 0 A' ∧
        Ψ 0 = (z' : ModelChanged E (X (L.subsequence k)).data.M) ∧
        WideSlabChartControlled (X (L.subsequence k)) ((X (L.subsequence k)).time - 133) η' Ψ ∧
        (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) A',
          Real.sqrt (normSq0S ((X (L.subsequence k)).data.S.base.metric
              ((X (L.subsequence k)).time - 133)) (Ψ v) 4
            ((X (L.subsequence k)).data.S.base.rm04 ((X (L.subsequence k)).time - 133) (Ψ v)))
            ≤ η')

/-- **(P-a2) ⇐ (SP2) + (P-a2-P).** `2 ≤ n = dim E` gives the `NeZero` instance. -/
theorem weakBckwdsDevSlabFarEarlyCentreAnchor_of_staticProductTwo
    (hSP : WeakBckwdsDevSlabStaticProductTwoStatement.{u} E)
    (hP : WeakBckwdsDevSlabFarEarlyCentreAnchorOfProductStatement.{u} E) :
    WeakBckwdsDevSlabFarEarlyCentreAnchorStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  exact hP n hdim h2n Y X D ε y U ψ hrows t ht L hL
    (hSP n hdim h2n Y X D ε y U ψ hrows t ht L hL)

/-! ## (KC-c-mv) over (SP2) -/

variable (E) in
/-- **(KC-mv-P) the Gaussian-radius mean value, given the static product** (Bamler III,
l.7262–7277; Thm 15.80, l.5742–5770; J756 audit §4). The statement of (KC-c-mv)
`WeakBckwdsDevLimitGaussRadiusMeanValueStatement` for rows whose slab limits satisfy the (SP2)
conclusion.

*Why true* (J756 §4). On `ℛ`, by (F2-a) (`WeakBckwdsDevSlabPoleKernelGaussianStatement`, one
witness, obtained once) `K(o; ·) = (4πτ)^{-n/2} e^{-W - Q/(4τ)}` with `W ∈ [-Y, 0]` and
`Q = q∞ + |y∞|²` static, `∇²Q = 2g`, `|∇Q|² = 4Q` (`eq_q_infty_idenitities`). So
`u = Q^{1/2}` has `□u = -(n - 1) Q^{-1/2} ≤ 0`, and on `ℛ_s`, `τ ≤ 132`:
`Q^{1/2} - (528 Y)^{1/2} ≤ ρ(o; s, ·) ≤ Q^{1/2}`. Test the conjugate heat kernel
`ν_{q∞; s}` against `φ_R(u) η_ε(r) u`, compactly supported in `ℛ_s ∩ {q∞ > ε⁴}`, a band:
the far cutoff error is `≤ C/R` (`|∇u| = 1`, mass `≤ 1`), the 2D log cutoff errors are
`O(ε / log(1/ε))` and `O(1/log(1/ε))` by the `Δ`-free `L∞` kernel bound. The weak identity on
these compact sets uses survival over `[s, 𝔱(q∞)]`, which is the hypothesis (SP2) (band points
of `ℛ_s`). Letting `R → ∞`, `ε → 0`: `Q(q∞)^{1/2} ≤ ∫_{ℛ_s} Q^{1/2} dν_{q∞; s}`, and
`C_m = (528 Y)^{1/2}` (`ρ = 0` off `ℛ` only lowers the right side). Size: 300–500; split:
(MV-a) the sandwich from (F2-a) (80–120), (MV-b) the cutoff mean value for the static
subsolution (200–350). -/
def WeakBckwdsDevLimitGaussRadiusMeanValueOfProductStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  WeakBckwdsDevSlabBandSurvivesOn h L (fun _ => Iio 0) →
  ∃ Cm : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ qlim : Rl.flow.SpaceTime, qlim ∈ Rl.flow.regularPart →
    (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
  ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
  ∀ (s : Rl.times) (hs : s ≤ qlim.time), -132 ≤ (s : ℝ) →
    weakBckwdsDevGaussRadius Rl n o qlim - Cm ≤
      ∫ w, weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩ ∂(Rl.flow.kernel s qlim.time hs qlim.point)

/-- **(KC-c-mv) ⇐ (SP2) + (KC-mv-P).** -/
theorem weakBckwdsDevLimitGaussRadiusMeanValue_of_staticProductTwo
    (hSP : WeakBckwdsDevSlabStaticProductTwoStatement.{u} E)
    (hM : WeakBckwdsDevLimitGaussRadiusMeanValueOfProductStatement.{u} E) :
    WeakBckwdsDevLimitGaussRadiusMeanValueStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L hL
  exact hM n hdim h2n Y X D ε y U ψ h t ht L hL (hSP n hdim h2n Y X D ε y U ψ h t ht L hL)

end RicciFlow.Bamler.Structure
