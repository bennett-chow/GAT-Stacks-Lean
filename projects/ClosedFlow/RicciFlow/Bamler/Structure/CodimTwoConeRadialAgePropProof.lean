/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeRadialChartsProof

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # Age propagation of the radial cone charts of Prop 16.1

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935): by almost staticity the limit is static and Ricci flat on `ℛ`, which is
invariant under the flow of `∂_t`, so the same spatial charts serve every age.

The frozen child `CodimTwoConeRadialAgePropagationStatementGen E n` of
`CodimTwoConeRadialChartsProof.lean` is closed here
(`codimTwoConeRadialAgePropagationGen_of_children`) with the **same chart maps** at every
age. A row is a Ricci flow on one fixed manifold `Mᵢ`; the flow of `∂_t` on `Mᵢ × I` is the
identity on `Mᵢ`, and the limit maps `ψᵢ` of Paper II, Theorems 9.31 and 9.58, satisfy
`ψᵢ^* ∂_t → ∂_t`. So the age-`a` charts are the age-`a₀` maps `G₀.chart`, and the field
`chart_local`, which does not mention the age, is inherited verbatim. The four age-dependent
fields are the named children:

* `CodimTwoConeSameChartsCoordStatementGen` (`∂_t yⁱ = Δyⁱ → 0` on the chart images);
* `CodimTwoConeSameChartsRadialStatementGen` (`∂_t qᵢ → 0`, and `q∞ = s²` at every age);
* `CodimTwoConeSameChartsMetricStatementGen` (`∂_t g = -2 Ric → 0`);
* `CodimTwoConeSameChartsExhaustionStatementGen` (controlled points at `Tᵢ - a` are
  controlled at `Tᵢ - a₀`, with a smaller `ρ'`).

Each child is a strengthening of the frozen statement (it names the witness charts).

Proved outright: the statement for `n ≤ 1` (no bad rows,
`codimTwoConeRadialAgePropagationGen_of_le_one`) and the trivial age `a = a₀`
(`CodimTwoConeRadialAgeChartsGen.nonempty_self`).

## Refutation notes

* *No further subsequence.* The hypothesis is charts at one age along `φ ∘ s`, not a slice
  limit. Still no subsequence is needed: the smooth convergence on `ℛ` of Paper II holds
  along the whole `𝔽`-convergent sequence `φ` (the correspondence `C` is fixed in
  `IsBadRowSlabLimit`), hence along `φ ∘ s`. Arbitrary charts satisfying the fields at `a₀`
  land, for large `i`, in `ψᵢ(ℛ_{-a₀})`: by `radial_converges`, `coordinate_converges`,
  `qᵢ = 4a₀(fᵢ - Wᵢ) - |yⁱ|²` and `yⁱ` are bounded on `chart i b '' K`, so `fᵢ` is bounded
  there; the charts are near-isometric (`metric_converges`) on the connected set
  `{s > 0}`; on `ψᵢ(Θ(K'))` the pair `(qᵢ, yⁱ)` is close to the model `(s², y)`, so a chart
  path with model values away from the boundary of `K'` cannot leave `ψᵢ(Θ(K'))`, and joint
  injectivity plus the `ν`-mass bound `#Link · e^{-W∞}/2 ≤ 1` exclude extra copies. Then
  `chart i b ≈ ψᵢ ∘ Θ ∘ (b ↦ π b)`, and the space-time convergence on the compact
  `∂_t`-orbit between ages `a₀` and `a` gives the four fields along the same sequence.
* *Empty link.* `Link` is not assumed nonempty. For real bad rows the exhaustion at `a₀`
  then fails for small `ρ` (the cone part has `ν`-mass one), so the hypothesis is
  inconsistent and the children hold; no counterexample arises.

We found no counterexample; the statement and the children are believed true.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (coordinates at every age, lines 5915–5935).** Under the hypotheses of
`CodimTwoConeRadialAgePropagationStatementGen`, the age-`a₀` charts satisfy the coordinate
convergence at every age `a ∈ (1, 2)` along the same sequence.

Why true: for large `i` the chart image of a compact `K ⊂ {s > 0}` lies in `ψᵢ` of a compact
subset of `ℛ_{-a₀}` (see the refutation notes of the module), whose `∂_t`-orbit between the
times `-a₀` and `-a` is a compact subset of `ℛ` (static limit, `ℛ` invariant under `∂_t`).
There `yⁱ → y∞` in `C^∞` in space-time, `∂_t yⁱ = Δ yⁱ → Δ y∞ = 0` (`∇² y∞ = 0`), and
`ψᵢ^* ∂_t → ∂_t`; integrating in time from `Tᵢ - a₀` to `Tᵢ - a` at fixed points of `Mᵢ`
gives `yⁱ(Tᵢ - a) ∘ chart → z.2` in `C^∞` on compacts. -/
def CodimTwoConeSameChartsCoordStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ s : ℕ → ℕ, StrictMono s → ∀ (Link : Type) [Fintype Link], ∀ a₀ ∈ Ioo (1 : ℝ) 2,
        ∀ G₀ : CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s i)) Link a₀,
        ∀ a ∈ Ioo (1 : ℝ) 2,
          ∀ (b : Link) (j : Fin (codimTwoSplitDim n)),
            MapCInfConvergenceOnCompacts {z | 0 < z.1}
              (fun i z => y (φ (s i)) j ((X (φ (s i))).T - a) (G₀.chart i b z))
              (fun z => z.2 j)

variable (E) in
/-- **Child (radial functions at every age, lines 5915–5935).** Under the hypotheses of
`CodimTwoConeRadialAgePropagationStatementGen`, the age-`a₀` charts satisfy
`qᵢ(Tᵢ - a) ∘ chart → s²` in `C^∞` on compacts at every age `a ∈ (1, 2)`, along the same
sequence.

Why true: as for the coordinates, the chart images lie in `ψᵢ` of compacta of `ℛ` whose
`∂_t`-orbits stay in `ℛ`; on the static self-similar limit `f∞ = W∞ + (s² + |y|²)/(4τ)` at
age `τ`, so `q∞ = 4τ(f∞ - W∞) - |y∞|² = s²` at every age, i.e. `∂_t q∞ = 0`, and the
unit entropies `Wᵢ` do not depend on the age. Smooth space-time convergence `qᵢ → q∞` on
the orbit then transports the convergence from age `a₀` to age `a`. -/
def CodimTwoConeSameChartsRadialStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ s : ℕ → ℕ, StrictMono s → ∀ (Link : Type) [Fintype Link], ∀ a₀ ∈ Ioo (1 : ℝ) 2,
        ∀ G₀ : CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s i)) Link a₀,
        ∀ a ∈ Ioo (1 : ℝ) 2,
          ∀ b : Link,
            MapCInfConvergenceOnCompacts {z | 0 < z.1}
              (fun i z => (X (φ (s i))).radial (y (φ (s i))) ((X (φ (s i))).T - a)
                (G₀.chart i b z))
              (fun z => z.1 ^ 2)

variable (E) in
/-- **Child (metrics at every age, lines 5915–5935).** Under the hypotheses of
`CodimTwoConeRadialAgePropagationStatementGen`, the pull-backs by the age-`a₀` charts of the
metrics at time `Tᵢ - a` converge in every `C^p` to `ds² + |dy|²` on compacta of `{s > 0}`.

Why true: on the `∂_t`-orbits of the chart images (compact subsets of `ℛ` of the static,
Ricci-flat limit) `Ricᵢ → 0` in `C^∞`, so `∂_t gᵢ = -2 Ricᵢ → 0` there, and integrating at
fixed points of `Mᵢ` between `Tᵢ - a₀` and `Tᵢ - a` transports `metric_converges` from age
`a₀` to age `a`. -/
def CodimTwoConeSameChartsMetricStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ s : ℕ → ℕ, StrictMono s → ∀ (Link : Type) [Fintype Link], ∀ a₀ ∈ Ioo (1 : ℝ) 2,
        ∀ G₀ : CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s i)) Link a₀,
        ∀ a ∈ Ioo (1 : ℝ) 2,
          ∀ b : Link,
            ∀ K : Set (ConeHalfModel (codimTwoSplitDim n)), IsCompact K → K ⊆ {z | 0 < z.1} →
            ∀ p : ℕ, MapCPConvergenceOn
              (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) p
              (fun i => coneChartMetricCoord ((X (φ (s i))).S.base.metric
                ((X (φ (s i))).T - a)) (G₀.chart i b))
              (coneEuclideanMetricCoord (codimTwoSplitDim n))

variable (E) in
/-- **Child (exhaustion at every age, lines 5915–5935).** Under the hypotheses of
`CodimTwoConeRadialAgePropagationStatementGen`, for every `ρ > 0` the controlled row points
at time `Tᵢ - a` lie eventually in the images under the age-`a₀` charts of one compact
subset of `{s > 0}`.

Why true: controlled points (`r_Rm ≥ ρ`, `fᵢ ≤ ρ⁻¹`, `qᵢ ≥ ρ` at `Tᵢ - a`) subconverge to
cone points of `ℛ_{-a}` with `q∞ ≥ ρ`, `f∞ ≤ ρ⁻¹`; their `∂_t`-translates to time `-a₀` are
cone points with `q∞ ≥ ρ` and `f∞ ≤ ρ'⁻¹` for some `ρ' = ρ'(ρ, Y) > 0`, and with curvature
radius bounded below. Hence for large `i` the same points of `Mᵢ` at time `Tᵢ - a₀` are
controlled with `ρ'/2`, so lie in `⋃ b, chart i b '' K'` for the compact `K'` that the
exhaustion of `G₀` gives at `ρ'/2`; this holds eventually along the whole sequence by the
usual contradiction argument. -/
def CodimTwoConeSameChartsExhaustionStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ s : ℕ → ℕ, StrictMono s → ∀ (Link : Type) [Fintype Link], ∀ a₀ ∈ Ioo (1 : ℝ) 2,
        ∀ G₀ : CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s i)) Link a₀,
        ∀ a ∈ Ioo (1 : ℝ) 2,
          ∀ ρ : ℝ, 0 < ρ →
            ∃ K : Set (ConeHalfModel (codimTwoSplitDim n)),
              IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
                (X (φ (s i))).coneGoodSet (y (φ (s i))) ((X (φ (s i))).T - a) ρ ⊆
                  ⋃ b, G₀.chart i b '' K

/-! ## The glue -/

/-- **Age propagation over the same-chart children.** The age-`a` charts are the age-`a₀`
maps; `chart_local` does not depend on the age. -/
theorem codimTwoConeRadialAgePropagationGen_of_children {n : ℕ}
    (hCoord : CodimTwoConeSameChartsCoordStatementGen.{u} E n)
    (hRad : CodimTwoConeSameChartsRadialStatementGen.{u} E n)
    (hMet : CodimTwoConeSameChartsMetricStatementGen.{u} E n)
    (hExh : CodimTwoConeSameChartsExhaustionStatementGen.{u} E n) :
    CodimTwoConeRadialAgePropagationStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha
  exact ⟨{
    chart := G₀.chart
    chart_local := G₀.chart_local
    coordinate_converges :=
      hCoord hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀ a ha
    radial_converges :=
      hRad hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀ a ha
    metric_converges :=
      hMet hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀ a ha
    exhausts := hExh hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀ a ha }⟩

/-- **The trivial age.** At `a = a₀` the given charts serve. -/
theorem CodimTwoConeRadialAgeChartsGen.nonempty_self {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y} {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ}
    {σ : ℕ → ℕ} {Link : Type} [Fintype Link] {a₀ : ℝ}
    (G₀ : CodimTwoConeRadialAgeChartsGen X y σ Link a₀) :
    Nonempty (CodimTwoConeRadialAgeChartsGen X y σ Link a₀) :=
  ⟨G₀⟩

/-- **Dimension at most one**: there are no bad rows, so the statement holds outright. -/
theorem codimTwoConeRadialAgePropagationGen_of_le_one {n : ℕ} (hn : n ≤ 1) :
    CodimTwoConeRadialAgePropagationStatementGen.{u} E n := by
  intro _ hE Y X
  exact ((X 0).not_finrank_le_one hE hn).elim

end RicciFlow.Bamler.Structure
