/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeSlabLimitSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabChildren

/-! # The slab-limit input split into Bamler II and Bamler III parts (design)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (the `𝔽`-limit of the rows is the static split cone) and 7262–7277 (far limit
points); Bamler II (arXiv:2102.07055) Cor 7.5, Thm 7.6 (compactness) and Thm 9.31 (smooth
convergence on `ℛ`, with its point clause).

J195's input `WeakBckwdsDevSlabLimitStatement` mixes Bamler II compactness and smooth
convergence with the Bamler III identification of the slab limit. Here it is split over the
`𝔽`-limit object already in Lean, `IsLimitRowSlabLimit`, of the slab rows
`weakBckwdsDevSlabRows h L hξ hD` (the rows as limit rows, pole `(xᵢ, Tᵢ)`, slab
`[kernelStart, Tᵢ]`, translated so the pole time is `0`):

* compactness (Bamler II Cor 7.5 / Thm 7.6) is `LimitRowSubseqSlabLimitStatement`, already
  PROVED (`limitRowSubseqSlabLimit`);
* **(B2) Bamler II input** `WeakBckwdsDevSlabFlatRegionRowChartsStatement`: a flat static region
  of a regular chart of the limit, through which points converge within the correspondence,
  pulls back to row charts that are almost isometric with `|Rm| → 0` at every time of the
  region (Thm 9.31 in space-time form, with its point clause; no Bamler III content);
* **(B3) Bamler III obligation** `WeakBckwdsDevSlabFarLimitFlatRegionStatement`: along every
  `𝔽`-limit of the slab rows, far points converge (along a further subsequence) into a flat static
  region of radius `4R + 2` over the times `[-131, -1]` (static split cone, lines 7186–7199,
  far-point capture, lines 7270–7277; uses J117 `weakBckwdsDevSlabRowsAlmostStatic`);
* **(G) glue** `WeakBckwdsDevSlabLimitGlueStatement`, PROVED here (`weakBckwdsDevSlabLimitGlue`):
  compactness, (B2) and (B3) give the input. Steps: shift the index by `M` so that `D > 1`
  (`h.window_tendsto`); compactness along `φ ∘ (· + M)`; (B3) gives `κ`, `c`, `e`, `w∞`, `s∞`;
  (B2) at `ρ = 4R + 2`, `ρ' = 4R + 1`, `[a, b] = [-131, -1]` gives `χₖ`, `wₖ → w∞`; re-centre
  `χₖ(· + w∞)` on `B(0, 4R)` (`wideSlabRecentredChart`), `wₖ - w∞ → 0`; the slab
  `[Tₖ - 131, tₖ] ⊆ Tₖ + [-131, -1]` since `Tₖ - tₖ ≥ 1`; `φ' k = M + κ₀ (κ k)`.

`weakBckwdsDevSlabLimit_of_flatRegion` closes the input, and
`weakBckwdsDevStaticConeFarFlat_of_flatRegion` closes (SC), over (B2) and (B3) alone.

**Sanity check of the input (J215).** TRUE as stated, no counterexample. Flat tori of growing
size (forced by the strong splitting and the selfsimilarity at `ε → 0`; for fixed size the
heat flow kills `∇y` and `∫ τ |g/(2τ)|²` diverges): `χₖ` translations, `ηₖ = 0`, any `A₀`.
Smoothed cone rows: far points have cone radius `≥ A₀ - C - C(n)`, and the ball `B(z, 4R)`
embeds once `θ (A₀ - C - C(n)) > 8R`, `θ ≥ 2π e^{-Y}` (`A₀` is chosen after `Y`). The offset of
`y` is controlled: `∫ yⱼ(s) dν_{x, T; s} = yⱼ(T, x) → 0` (`SplitCoordinatesConverge`), so
`|y| ≤ C` with `∫ d dν ≥ A₀` keeps far points off the axis. Almost static rows: the limit is
static on `(-∞, 0)` (scale-1 static window `[T - ε⁻¹, T - ε]`, `ε → 0`), and Thm 9.31 gives the
uniform-in-time chart control; `[T - 131, t]` lies in the regular slab once `D > 131`.

**Reuse for J190's children** (sketch only):
* (FC-M) far-pole entropy and moments: entropy needs no limit (monotonicity and the kernel
  comparison at `τ ≫ R²`); the moment bound `∫ yⱼ² dν_{x'}` is row-level. Neither needs (B2)
  or (B3); if a limit is used, compactness alone suffices.
* (KP-up) far kernel stays near slice-`t` points: compactness (with `𝔽`-convergence of the
  far kernels `ν_{x'ₖ}`, Bamler II Thm 6.45 point/kernel compactness, a further Bamler II
  input of the same shape as (B2)'s point clause), then (B3) at the limit `q∞` (flat static
  region, so the heat kernel moment bound `√(262 n)` on the static cone), then `W₁` lower
  semicontinuity back to the rows.
* (KP-lo) base-kernel moments persist backward: compactness, (B3) for `q∞` (off the axis,
  static cone), the static-cone moment comparison (Bamler III, `Δ d² ≤ 2n` on the `RCD(0, n)`
  cone, a further Bamler III obligation), and `W₁` continuity of `∫ d(q, ·) dν` under
  `𝔽`-convergence within `C` (Bamler II).
So (B3) is shared by KP-lo, KP-up and SC; (B2) is used by SC only.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-S/P/R/W), (K′), (D-K), (D),
(K1), (K1-a), (SC) or (FX) is used.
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

/-! ## Vocabulary -/

/-- **A flat static region of a regular chart.** `e : ℝᴺ → M'` is smooth and injective on
`B(0, ρ)` and pulls back every chart metric `g'_s`, `s ∈ [a, b]`, to the Euclidean metric
there (so the region is flat and, the chart time being `∂_t`, static over `[a, b]`). -/
def LimitChartFlatStaticRegion {I : Set ℝ} {F : MetricFlow.{u} I} {N : ℕ}
    (c : F.RegularChart) (e : EuclideanSpace ℝ (Fin N) → c.Carrier) (ρ a b : ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 c.dim) ∞ e (Metric.ball 0 ρ) ∧
    InjOn e (Metric.ball 0 ρ) ∧
    ∀ s ∈ Icc a b, ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ρ,
      ∀ u : EuclideanSpace ℝ (Fin N),
        (c.metric s).inner (e v) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 c.dim) e v u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 c.dim) e v u) = ‖u‖ ^ 2

/-! ## (B2) Bamler II input -/

variable (E) in
/-- **(B2) Bamler II input: row charts over a flat static region of the slab limit**
(Bamler II, arXiv:2102.07055, Thm 9.31 (smooth convergence on `ℛ` in space-time, with
`ψₖ^* ∂_t → ∂_t`) and its point clause). For rows satisfying (i)–(v), windows `D > 1` along
`L.subsequence ∘ ξ`, and an `𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows: if a regular chart `c`
with `[a, b] ⊆ interior c.times`, `b < 0`, carries a flat static region `e : B(0, ρ) → M'`, and
row points `xₖ` at shifted times `sₖ → s∞ ∈ [a, b]` converge within `Cr` (along `κ`) to
`c(e w∞, s∞)`, `‖w∞‖ < ρ`, then for every `ρ' < ρ` there are row charts `χₖ : B(0, ρ') → M`
with `χₖ(wₖ) = xₖ`, `wₖ → w∞`, `ηₖ → 0`, eventually `ηₖ`-controlled with `|Rm| ≤ ηₖ` for every
metric `g_{Tₖ + s'}`, `s' ∈ [a, b]`.

*Why true.* `e(B̄(0, ρ')) × [a, b]` is compact in `ℛ` (`c` is an open embedding of
`M' × times`). Thm 9.31 gives time-preserving diffeomorphisms `ψₖ` onto open subsets of the rows
converging smoothly there, `ψₖ^* g → g'` and `ψₖ^* ∂_t → ∂_t`. Put
`χₖ = ψₖ(c(e(·), s∞))` read in `M`: the region is static Euclidean, so `χₖ^* g_{Tₖ + s'} → δ` in
`C²` uniformly in `s' ∈ [a, b]` and `|Rm| → 0`; injectivity and openness pass from `e` (an
injective local isometry between manifolds of dimension `dim E`: the engine
`limitRowSliceEngine` gives `c.dim = dim E`). The point clause puts `xₖ` in the image of `χₖ`
for large `k` with preimages `wₖ → w∞`. Junk charts for small `k`.

*Refute note.* Flat tori of growing size, `Cr` the identity correspondence, `e` a Euclidean
chart: `χₖ` translations, `ηₖ = 0`. No Bamler III content: the flat static region is a
hypothesis. -/
def WeakBckwdsDevSlabFlatRegionRowChartsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ (t : ℕ → ℝ) (L : SplitConeLimitGen n (n - 2) 1 X y t),
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (c : Rl.flow.RegularChart) (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier)
    (ρ a b : ℝ), Icc a b ⊆ interior c.times → b < 0 → LimitChartFlatStaticRegion c e ρ a b →
  ∀ (wlim : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (slim : ℝ) (hslim : slim ∈ c.times),
    wlim ∈ Metric.ball 0 ρ → slim ∈ Icc a b →
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ (s : ℕ → ℝ) (x : ∀ k, (X (L.subsequence (ξ (κ₀ (κ k))))).data.M),
    Tendsto s atTop (𝓝 slim) →
    CentredLimitPointsConverge Cr κ s x (c.toSpaceTime (e wlim, ⟨slim, hslim⟩)) →
  ∀ ρ' : ℝ, ρ' < ρ →
    ∃ (χ : ∀ k, PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence (ξ (κ₀ (κ k))))).data.M) ∞)
      (w : ℕ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (η : ℕ → ℝ),
      Tendsto w atTop (𝓝 wlim) ∧ Tendsto η atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
        (χ k).source = Metric.ball 0 ρ' ∧
        χ k (w k) = (x k : ModelChanged E (X (L.subsequence (ξ (κ₀ (κ k))))).data.M) ∧
        ∀ s' ∈ Icc a b,
          WideSlabChartControlled (X (L.subsequence (ξ (κ₀ (κ k)))))
            ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s') (η k) (χ k) ∧
          ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ',
            Real.sqrt (normSq0S ((X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
                ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s')) (χ k v) 4
              ((X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.rm04
                ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s') (χ k v))) ≤ η k

/-! ## (B3) Bamler III obligation -/

variable (E) in
/-- **(B3) Bamler III obligation: far points converge into a flat static region of the slab
limit** (Bamler III, `Lem_weak_bckwds_pseudo`, lines 7186–7199 and 7270–7277). Hypotheses on
the rows and the far points as in `WeakBckwdsDevSlabLimitStatement`, along `L.subsequence ∘ ξ`
with windows `D > 1`. For every `𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows there are a further
subsequence `κ`, a regular chart `c` with `[-131, -1] ⊆ interior c.times`, a flat static region
`e : B(0, 4R + 2) → M'` over `[-131, -1]`, `‖w∞‖ < 1` and `s∞ ∈ [-131, -1]` such that the shifted
far times converge to `s∞` and the far points converge within `Cr` to `c(e w∞, s∞)`.

*Why true.* The slab rows are almost static and almost selfsimilar with tolerances `→ 0`
(J117 `weakBckwdsDevSlabRowsAlmostStatic`), strongly `(n-2)`-split, so the limit is static on
`(-∞, 0)` with `ℛ_s = C(S¹_θ) × ℝⁿ⁻²`, `θ ∈ [2π e^{-Y}, 2π]` (lines 7186–7199), the cone `L`
being its slice at `s = lim (tₖ - Tₖ)`. The far kernels `ν_{zₖ, s₀ₖ}` stay at bounded `W₁`
distance (`≤ D'`), so the far points converge within `Cr` along a further subsequence to
`z∞ ∈ 𝒳_{s∞}` (future continuity, `IsLimitRowSlabLimit`). `∫ d(z∞, ·) dν_{x∞; s∞} ≥ A₀`,
`|y∞(z∞)| ≤ C` (the offset `∫ yⱼ dν = yⱼ(T, x) → 0`) give cone radius `≥ A₀ - C - C(n)`; for
`A₀ = A₀(n, Y, C, R)` the ball `B(z∞, 4R + 3)` avoids the axis and, `θ (A₀ - C - C(n)) > 8R + 6`,
is a Euclidean ball; static worldlines carry it over `(-132, -1/2)` inside `ℛ`, which gives the
chart `c` and the region `e` (a developing map at `z∞`).

*Refute note.* Flat tori of growing size: `Rl` the static `ℝⁿ` flow, `c` the identity chart,
`e = z∞ + ·`. Not vacuous: `κ`, the chart and the convergence are produced. -/
def WeakBckwdsDevSlabFarLimitFlatRegionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C R : ℝ, 0 < R → ∃ A₀ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k)))) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k))) ≤ D') →
    (∀ k j, |y (L.subsequence (ξ k)) j (s₀ k) (z k)| ≤ C) →
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ (c : Rl.flow.RegularChart)
      (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier)
      (wlim : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (slim : ℝ) (hslim : slim ∈ c.times),
      Icc (-131 : ℝ) (-1) ⊆ interior c.times ∧ slim ∈ Icc (-131 : ℝ) (-1) ∧ ‖wlim‖ < 1 ∧
      LimitChartFlatStaticRegion c e (4 * R + 2) (-131) (-1) ∧
      Tendsto (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop
        (𝓝 slim) ∧
      CentredLimitPointsConverge Cr κ
        (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
        (fun k => z (κ₀ (κ k))) (c.toSpaceTime (e wlim, ⟨slim, hslim⟩))

/-! ## (G) the glue, and the closer -/

variable (E) in
/-- **(G) glue** (pure Lean, proved below as `weakBckwdsDevSlabLimitGlue`): compactness, (B2)
and (B3) give the slab-limit input. Route in the module docstring: index shift for `D > 1`,
compactness, (B3), (B2) at
`ρ = 4R + 2`, `ρ' = 4R + 1`, `[a, b] = [-131, -1]`, re-centring at `w∞`, and the inclusion
`[Tₖ - 131, tₖ] ⊆ Tₖ + [-131, -1]`. -/
def WeakBckwdsDevSlabLimitGlueStatement : Prop :=
  LimitRowSubseqSlabLimitStatement.{u} E →
    WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E →
    WeakBckwdsDevSlabFarLimitFlatRegionStatement.{u} E →
    WeakBckwdsDevSlabLimitStatement.{u} E

/-- **The slab-limit input over (G), (B2), (B3)**, compactness supplied by the proved
`limitRowSubseqSlabLimit`. -/
theorem weakBckwdsDevSlabLimit_of_children
    (hG : WeakBckwdsDevSlabLimitGlueStatement.{u} E)
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hB3 : WeakBckwdsDevSlabFarLimitFlatRegionStatement.{u} E) :
    WeakBckwdsDevSlabLimitStatement.{u} E :=
  hG limitRowSubseqSlabLimit hB2 hB3

/-- **(SC) over (G), (B2), (B3)**, through J195's `weakBckwdsDevStaticConeFarFlat_of_slabLimit`. -/
theorem weakBckwdsDevStaticConeFarFlat_of_slabChildren
    (hG : WeakBckwdsDevSlabLimitGlueStatement.{u} E)
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hB3 : WeakBckwdsDevSlabFarLimitFlatRegionStatement.{u} E) :
    WeakBckwdsDevStaticConeFarFlatStatement.{u} E :=
  weakBckwdsDevStaticConeFarFlat_of_slabLimit (weakBckwdsDevSlabLimit_of_children hG hB2 hB3)

/-- **(G) proved.** Index shift for `D > 1`, compactness, (B3), (B2) at `ρ = 4R + 2`,
`ρ' = 4R + 1`, `[a, b] = [-131, -1]`, re-centring at `w∞`. -/
theorem weakBckwdsDevSlabLimitGlue : WeakBckwdsDevSlabLimitGlueStatement.{u} E := by
  intro hcpt hB2 hB3 n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨A₀, hA⟩ := hB3 n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  refine ⟨A₀, fun D' φ hφ s₀ z hs₀ hlo hup hy => ?_⟩
  have hσ : Tendsto (fun j => L.subsequence (φ j)) atTop atTop :=
    (L.strictMono.comp hφ).tendsto_atTop
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((hrows.window_tendsto.comp hσ).eventually_gt_atTop 1)
  have hξ : StrictMono (fun j => φ (j + M)) := fun a b hab => hφ (by omega)
  have hD : ∀ j, 1 < D (L.subsequence ((fun j => φ (j + M)) j)) := fun j => hM (j + M) (by omega)
  have htol := (hrows.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨κ₀, hκ₀, Rl, Cr, hlim⟩ := hcpt Y (weakBckwdsDevSlabRows hrows L hξ hD) htol id
    strictMono_id
  obtain ⟨κ, hκ, c, e, wl, sl, hsl, hint, hslI, hwl, hreg, hst, hconv⟩ :=
    hA D' (fun j => φ (j + M)) hξ hD (fun k => s₀ (k + M)) (fun k => z (k + M))
      (fun k => hs₀ (k + M)) (fun k => hlo (k + M)) (fun k => hup (k + M))
      (fun k j => hy (k + M) j) (id ∘ κ₀) Rl Cr hlim
  have hwl2 : wl ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R + 2) := by
    rw [mem_ball_zero_iff]
    linarith
  obtain ⟨χ, w, η, hw, hη, hev⟩ := hB2 n hdim h2n Y X D ε y U ψ hrows t L
    (fun j => φ (j + M)) hξ hD (id ∘ κ₀) Rl Cr hlim c e (4 * R + 2) (-131) (-1) hint
    (by norm_num) hreg wl sl hsl hwl2 hslI κ hκ _ _ hst hconv (4 * R + 1) (by linarith)
  have hmono : StrictMono (fun k => (id ∘ κ₀) (κ k) + M) :=
    fun a b hab => by
      have := (hκ₀.comp hκ) hab
      simp only [Function.comp_apply, id] at this ⊢
      omega
  refine ⟨fun k => (id ∘ κ₀) (κ k) + M, hmono,
    fun k => wideSlabRecentredChart (χ k) wl (Metric.ball 0 (4 * R)) Metric.isOpen_ball,
    fun k => w k - wl, η, ?_, hη, ?_⟩
  · simpa using hw.sub_const wl
  filter_upwards [hev] with k hk
  obtain ⟨hsrc, hzk, hctl⟩ := hk
  have hsub : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R),
      x + wl ∈ (χ k).source := by
    intro x hx
    rw [hsrc, mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hx
    calc ‖x + wl‖ ≤ ‖x‖ + ‖wl‖ := norm_add_le _ _
      _ < 4 * R + 1 := by linarith
  refine ⟨wideSlabRecentredChart_source (χ k) wl _ Metric.isOpen_ball hsub, ?_, ?_⟩
  · rw [wideSlabRecentredChart_apply, sub_add_cancel]
    exact hzk
  intro s hs
  have hts := ht (L.subsequence (φ ((id ∘ κ₀) (κ k) + M)))
  have hs' : s - (X (L.subsequence (φ ((id ∘ κ₀) (κ k) + M)))).time ∈ Icc (-131 : ℝ) (-1) :=
    ⟨by linarith [hs.1], by linarith [hs.2, hts.1]⟩
  obtain ⟨hc, hrm⟩ := hctl _ hs'
  have hT : (X (L.subsequence (φ ((id ∘ κ₀) (κ k) + M)))).time +
      (s - (X (L.subsequence (φ ((id ∘ κ₀) (κ k) + M)))).time) = s := by ring
  rw [hT] at hc hrm
  refine ⟨?_, fun v hv => ?_⟩
  · intro x hx u
    rw [wideSlabRecentredChart_source (χ k) wl _ Metric.isOpen_ball hsub] at hx
    rw [wideSlabRecentredChart_mfderiv (χ k) wl _ Metric.isOpen_ball (hsub x hx)]
    exact hc (x + wl) (hsub x hx) u
  · have hv' : v + wl ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (4 * R + 1) := hsrc ▸ hsub v hv
    rw [wideSlabRecentredChart_apply]
    exact hrm (v + wl) hv'

/-- **The slab-limit input over (B2) and (B3) alone.** -/
theorem weakBckwdsDevSlabLimit_of_flatRegion
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hB3 : WeakBckwdsDevSlabFarLimitFlatRegionStatement.{u} E) :
    WeakBckwdsDevSlabLimitStatement.{u} E :=
  weakBckwdsDevSlabLimit_of_children weakBckwdsDevSlabLimitGlue hB2 hB3

/-- **(SC) over (B2) and (B3) alone.** -/
theorem weakBckwdsDevStaticConeFarFlat_of_flatRegion
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hB3 : WeakBckwdsDevSlabFarLimitFlatRegionStatement.{u} E) :
    WeakBckwdsDevStaticConeFarFlatStatement.{u} E :=
  weakBckwdsDevStaticConeFarFlat_of_slabLimit (weakBckwdsDevSlabLimit_of_flatRegion hB2 hB3)

end RicciFlow.Bamler.Structure
