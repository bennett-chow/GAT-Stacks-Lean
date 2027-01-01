/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarEarlyChartSplit

/-! # (P-a) the regular early anchor: split into a kernel centre and a centred anchor (job J750)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
Claim `Cl_x_pp_no_expansion`, lines 7240–7277; `Thm_limit_from_almost_cone` (Thm 15.80),
lines 5742–5828; Bamler I (`H_n`-concentration).

Target: J739's (P-a) `WeakBckwdsDevSlabFarEarlyAnchorStatement`
(`WeakBckwdsDevSlabFarEarlyChartSplit.lean`).

## Guard check (Thm 15.80)

The static-`ℛ` conclusion of Thm 15.80 (`ℛ = (M′ × ℝᵏ) × ℝ₋` a constant flow, line 5754) holds
only "if `Δ ≥ 3` or `k = n - Δ`". At `k = n - 2` this is the case `Δ = 2`. Its proof (Claim,
line 5819) uses `Aspt_working_ass` at that `Δ`, for strongly `(n + 3 - Δ)`-split points. So the
time transfer from the slices `t` to `T - 133` in (P-a)'s *Why true* rests on the working
assumption at `Δ = 2`. The binder `L` encodes only the slice at `t`, with a short time window
in `metric_converges`, so it does not supply this transfer. The `Δ = 1` inputs that were checked
(`limitRowSlabKernelBridge`, a row-level kernel identity) do not replace it. The remaining
child (P-a2) below carries this conflict; the generic child (P-a1) does not.

## Split

(P-a) ⇐ (P-a1) + (P-a2), by `weakBckwdsDevSlabFarEarlyAnchor_of_children`, with `R₀ = 2 R₁`:

* **(P-a1)** `WeakBckwdsDevEarlyKernelCentreStatement`, generic and `Δ`-free. It is
  `H_n`-concentration plus Chebyshev. Every conjugate heat kernel `ν_{z, s₀; T-133}` of the
  slab puts mass `≥ 4/5` on some ball `B_{T-133}(c, R₁)`, with `R₁ = R₁(n)`.
* **(P-a2)** `WeakBckwdsDevSlabFarEarlyCentreAnchorStatement`, the limit argument. Every such
  centre `c` of an early-far row point has a regular anchor `z′` with `d_{T-133}(c, z′) < R₁`
  and an `η′`-controlled flat chart of radius `A′` about `z′`.

The glue only uses the triangle inequality for `d_{T-133}` and monotonicity of measures.

Nothing here uses hDevWA, any spine box, CSR(n, Δ ≥ 2), `WorkingAssumptionStatement`, `hstar`,
`NashRow*`, `hessTensorAt`, `Box216BridgeTransport`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1), (K1-a), `LemWeakBckwdsPseudo` or the `CurvBall` leaves. No single-circle
link, no time-shift invariance and no `d_s|ℛ = d_g` is assumed.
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
/-- **(P-a1) a kernel centre at `T - 133`** (Bamler I, `H_n`-concentration,
`Var ν_{z, s₀; s} ≤ H_n (s₀ - s)`). There is `R₁ > 0` with the following property. Let `X`
have its kernel slab regular and starting by `T - 133`. Then for `s₀ ∈ [T - 131, T]` and
every `z`, some `c` has `ν_{z, s₀; T-133}(B_{T-133}(c, R₁)) ≥ 4/5`.

*Why true.* Put `τ = s₀ - (T - 133) ∈ [2, 133]` and `V = 133 Hₙ`. On the regular slab, `X.kernel`
is the conjugate heat kernel of a Ricci flow on a closed manifold, so `ν = ν_{z, s₀; T-133}` is a
probability measure with `∫∫ d²_{T-133} dν dν ≤ Hₙ τ ≤ V`. Hence some `c` has
`∫ d²_{T-133}(c, ·) dν ≤ V`. By Chebyshev, `ν(d(c, ·) ≥ R₁) ≤ V / R₁² ≤ 1/5` for
`R₁ = √(5V) + 1`.

*Refute note.* Flat tori of large injectivity radius: `ν` is close to a Gaussian of variance
`2nτ`, which concentrates in a ball of radius `O(√(nτ))`. The slab hypotheses are needed: off
its slab, `X.kernel` is unconstrained. Size: 60–120, given a variance bound for
`conjugateKernelMeasure` on the regular slab. -/
def WeakBckwdsDevEarlyKernelCentreStatement : Prop :=
  ∃ R₁ : ℝ, 0 < R₁ ∧
  ∀ X : ClosedUnitRicciSource.{u} E, Icc X.kernelStart X.time ⊆ X.domain.regular →
  X.kernelStart ≤ X.time - 133 →
  ∀ s₀ ∈ Icc (X.time - 131) X.time, ∀ z : X.data.M,
    ∃ c : X.data.M, (4 / 5 : ℝ≥0∞) ≤
      conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z (X.time - 133)
        {w | weakBckwdsDevDist X (X.time - 133) c w < R₁}

variable (E) in
/-- **(P-a2) a regular anchor near every kernel centre** (Bamler III, lines 7262–7277;
Thm 15.80, lines 5742–5828). Fix `C` and `R₁ > 0`. For every `A′, η′ > 0` there is `A₀` with the
following property. For every `D'`, eventually along `L`, take a row point `(z, s₀)` with
`s₀ ∈ [T - 131, t]`, early separation `≥ A₀`, own-time far-ness `≤ D'` and `|yⱼ| ≤ C`. Then every
`c` with `ν_{z, s₀; T-133}(B_{T-133}(c, R₁)) ≥ 4/5` has an anchor `z′` with
`d_{T-133}(c, z′) < R₁`, and a chart `Ψ : B(0, A′) → M` with `Ψ 0 = z′`. At `T - 133` the chart
is `η′`-controlled with `|Rm| ≤ η′` on its image.

*Why true* (contradiction, as in (P-a)). Take a sub-subsequence with an `𝔽`-limit, and pass
`ν_{zₖ, s₀ₖ}` to a conjugate heat flow `μ`, and `cₖ` to `c∞ ∈ 𝒳_{-133}`. Then
`μ_{-133}(B̄(c∞, R₁)) ≥ 4/5`. The separation `≥ A₀`, the variance bound and `∫ |y∞|² dμ ≤ C′`
give `c∞` cone radius `≥ A₀ - C(n, C, R₁)`. Since `ℛ` has full `μ`-measure, there is a regular
`z′∞` with `d(c∞, z′∞) < R₁`. The angle floor and the static product `ℛ = (M′ × ℝⁿ⁻²) × ℝ₋` of
Thm 15.80 at `k = n - 2` make `B(z′∞, 2A′)` Euclidean and relatively compact in `ℛ`. Smooth
convergence then gives `z′ₖ → z′∞` with controlled charts, and timewise convergence at `-133`
gives `d(cₖ, z′ₖ) < R₁`.

*Guard.* The static product at `k = n - 2` is Thm 15.80 in the case `k = n - Δ`, `Δ = 2`, which
uses `Aspt_working_ass` at `Δ = 2` (line 5819). This is not admissible on the hDevWA side, and
no `Δ = 1` replacement is known here. Size: 300–400. Split further: the limit anchor `z′∞`
with its Euclidean ball, and the transfer to rows. -/
def WeakBckwdsDevSlabFarEarlyCentreAnchorStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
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

/-! ## Distances of a row (local copies) -/

private theorem earlyAnchorDist_triangle (X : ClosedUnitRicciSource.{u} E) (s : ℝ)
    (a b c : X.data.M) :
    weakBckwdsDevDist X s a c ≤ weakBckwdsDevDist X s a b + weakBckwdsDevDist X s b c :=
  ENNReal.toReal_le_add (DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _)
    (DifferentialGeometry.riemannianEDistOf_ne_top _ _ _)
    (DifferentialGeometry.riemannianEDistOf_ne_top _ _ _)

private theorem earlyAnchorDist_comm (X : ClosedUnitRicciSource.{u} E) (s : ℝ)
    (a b : X.data.M) : weakBckwdsDevDist X s a b = weakBckwdsDevDist X s b a := by
  unfold weakBckwdsDevDist
  rw [DifferentialGeometry.riemannianEDistOf_comm]

/-! ## The glue -/

/-- **(P-a) over (P-a1) and (P-a2).** Take `R₁` from (P-a1) and put `R₀ = 2 R₁`. For `A′, η′`,
(P-a2) at `(C, R₁, A′, η′)` gives `A₀`. Eventually the rows have kernel slab start `≤ T - 133`
(`hrows.window_tendsto`). For a row point, (P-a1) gives a centre `c`, and (P-a2) an anchor `z′`
with `d(c, z′) < R₁` and its chart. By the triangle inequality
`B_{T-133}(c, R₁) ⊆ B_{T-133}(z′, 2R₁)`, so the anchor mass is `≥ 4/5`. -/
theorem weakBckwdsDevSlabFarEarlyAnchor_of_children
    (h1 : WeakBckwdsDevEarlyKernelCentreStatement.{u} E)
    (h2 : WeakBckwdsDevSlabFarEarlyCentreAnchorStatement.{u} E) :
    WeakBckwdsDevSlabFarEarlyAnchorStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  obtain ⟨R₁, hR₁, hcen⟩ := h1
  refine ⟨2 * R₁, by positivity, fun A' hA' η' hη' => ?_⟩
  obtain ⟨A₀, hA₀⟩ := h2 n hdim h2n Y X D ε y U ψ hrows t ht L hL C R₁ hR₁ A' hA' η' hη'
  refine ⟨A₀, fun D' => ?_⟩
  filter_upwards [hA₀ D',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 133)]
    with k hk hwin s₀ hs₀ z hlo hup hy
  have hts := ht (L.subsequence k)
  have hstart : (X (L.subsequence k)).kernelStart ≤ (X (L.subsequence k)).time - 133 := by
    linarith [hrows.kernel_start (L.subsequence k)]
  obtain ⟨c, hc⟩ := hcen (X (L.subsequence k)) (hrows.regular _) hstart s₀
    ⟨hs₀.1, by linarith [hs₀.2, hts.1]⟩ z
  obtain ⟨z', Ψ, hcz, hsrc, h0, hctl, hcurv⟩ := hk s₀ hs₀ z hlo hup hy c hc
  refine ⟨z', Ψ, hsrc, h0, hctl, hcurv, hc.trans (measure_mono fun w hw => ?_)⟩
  have hw' : weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - 133) c w
      < R₁ := hw
  have htri := earlyAnchorDist_triangle (X (L.subsequence k))
    ((X (L.subsequence k)).time - 133) z' c w
  rw [earlyAnchorDist_comm _ _ z' c] at htri
  change weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - 133) z' w
    < 2 * R₁
  linarith

end RicciFlow.Bamler.Structure
