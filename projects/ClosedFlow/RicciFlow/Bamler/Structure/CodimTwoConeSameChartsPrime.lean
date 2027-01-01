/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsGlue

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # The same-chart children of Prop 16.1 for limit-compatible charts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorems 9.31 and 9.58.

The four frozen same-chart children of `CodimTwoConeRadialAgePropProof.lean` quantify over an
**arbitrary** family of age-`a₀` charts `G₀ : CodimTwoConeRadialAgeChartsGen`, which carries no
link to the space-time limit. The primed children `CodimTwoConeSameCharts…StatementGen'` are
the frozen ones with one extra hypothesis, `G₀.LimitCompatible R C`:

* glued maps `maps` of Theorem 9.31 along the **same** sequence `φ ∘ s` on a window `Ioo w 0`,
  `w < -2` (`LimitRowSpacetimeMapsAlong'` along `s`);
* a cone map `cone : Link × {s > 0} × ℝ^{n-1} → R.flow.SpaceTime` at time `-a₀` with
  `G₀.chart i b z = maps.map i (cone b z)` for `s > 0`;
* local regular-chart patches: near each cone point, `cone b = c(c'⁻¹ ∘ θ, -a₀)` for a regular
  chart `c` whose times contain `[-2, -1]` in their interior, a chart `c'` of its carrier and a
  smooth `θ`, with values in an open `V ⊆ c'.target` whose `∂_t`-orbits over `[-2, -1]` lie in
  `ℛ*` of the window.

Why Lane A's construction delivers it (`CodimTwoConeRadialAtAgeProof.lean`). There the charts
are `G.conv.chart i ∘ G.cone b` (`CodimTwoSliceConeLimitGen.toAgeCharts`, lines 562–567) for a
slice convergence onto an abstract `ℛ_{-a₀}` (`CodimTwoSliceConeLimitGen.conv`, line 404),
whose source is the time slice `-a₀` of the maps of Theorems 9.31/9.58 (docstring, lines
454–457). Building `conv` as the slice `-a₀` of B's glued maps `D` (from
`LimitRowSpacetimeGlueAlongStatement`, after the further subsequence the at-age statement
already allows) and `Θ` into `ℛ*_{-a₀}` gives `chart_eq` by definition. The patch field is the
static product structure `ℛ ⊇ M' × (w, 0)` of the source's limit (line 5917: the limit is
static), read in one regular chart covering the times `[-2, -1]`, and the `∂_t`-invariance of
the convergence region on the cone part (the previous refutation notes of
`CodimTwoConeRadialAgePropProof.lean`, lines 36–51).

Proved here: the primed children are implied by the frozen ones
(`codimTwoConeSameCharts…Prime_of_frozen`), so they are no stronger.

## Refutation notes

* *Satisfiable.* On a static flat cone row sequence the whole regular part is one regular chart
  over `(w, 0)`, `ℛ* = ℛ`, and `cone` is the identification; all fields hold.
* *Not vacuous for the conclusions.* `LimitCompatible` speaks only of age `a₀` and of the limit;
  the transport to age `a` (integrating `∂_t` along `maps`) is still the content.
* The structure is data (it contains `maps`); the primed statements take it as a binder.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Limit compatibility of age-`a₀` charts** (see the module docstring): glued maps of
Theorem 9.31 along the same sequence on a window `Ioo w 0`, `w < -2`, a cone map into the
space-time of the limit at time `-a₀` through which the charts factor, and regular-chart patches
of the cone map whose `∂_t`-orbits over `[-2, -1]` stay in `ℛ*`. -/
structure CodimTwoConeRadialAgeChartsGen.LimitCompatible [NeZero (Module.finrank ℝ E)] {n : ℕ}
    {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} {φ s : ℕ → ℕ} {Link : Type}
    [Fintype Link] {a₀ : ℝ} (G₀ : CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s i)) Link a₀)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))) where
  /-- The window start. -/
  w : ℝ
  w_lt : w < -2
  /-- The window tail. -/
  M : ℕ
  shiftStart_lt : ∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w
  setting : Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
    (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
    (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E))
  hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected
  hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial
  hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
  /-- The glued maps of Theorem 9.31 along `φ ∘ s`. -/
  maps : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat s
  /-- The cone map `Link × {s > 0} × ℝ^{n-1} → ℛ*_{-a₀}`. -/
  cone : Link → ConeHalfModel (codimTwoSplitDim n) → R.flow.SpaceTime
  /-- The charts factor through the glued maps. -/
  chart_eq : ∀ i b (z : ConeHalfModel (codimTwoSplitDim n)), 0 < z.1 →
    G₀.chart i b z = maps.map i (cone b z)
  /-- Regular-chart patches of the cone map with `∂_t`-orbits over `[-2, -1]` in `ℛ*`. -/
  patch : ∀ b (z : ConeHalfModel (codimTwoSplitDim n)), 0 < z.1 →
    ∃ (c : R.flow.RegularChart) (c' : OpenPartialHomeomorph c.Carrier
        (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier ∧
      Icc (-2 : ℝ) (-1) ⊆ interior c.times ∧
      ∃ (U : Set (ConeHalfModel (codimTwoSplitDim n))) (V : Set (EuclideanSpace ℝ (Fin c.dim)))
        (θ : ConeHalfModel (codimTwoSplitDim n) → EuclideanSpace ℝ (Fin c.dim)),
        IsOpen U ∧ z ∈ U ∧ U ⊆ {z | 0 < z.1} ∧ IsOpen V ∧ V ⊆ c'.target ∧
        ContDiffOn ℝ ∞ θ U ∧ MapsTo θ U V ∧
        (∀ z' ∈ U, ∃ h : -a₀ ∈ c.times, cone b z' = c.toSpaceTime (c'.symm (θ z'), ⟨-a₀, h⟩)) ∧
        ∀ v ∈ V, ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ h : t ∈ c.times,
          c.toSpaceTime (c'.symm v, ⟨t, h⟩) ∈
            limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat

/-! ## The primed children -/

variable (E) in
/-- **Primed child (coord; lines 5915–5935).** `CodimTwoConeSameChartsCoordStatementGen`
with the extra hypothesis `G₀.LimitCompatible R C`: limit-compatible age-`a₀` charts satisfy
the coordinate convergence at every age `a ∈ (1, 2)` along the same sequence. -/
def CodimTwoConeSameChartsCoordStatementGen' (n : ℕ) : Prop :=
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
        ∀ _hL : G₀.LimitCompatible R C,
        ∀ a ∈ Ioo (1 : ℝ) 2,
          ∀ (b : Link) (j : Fin (codimTwoSplitDim n)),
            MapCInfConvergenceOnCompacts {z | 0 < z.1}
              (fun i z => y (φ (s i)) j ((X (φ (s i))).T - a) (G₀.chart i b z))
              (fun z => z.2 j)

variable (E) in
/-- **Primed child (radial; lines 5915–5935).** `CodimTwoConeSameChartsRadialStatementGen`
with the extra hypothesis `G₀.LimitCompatible R C`: limit-compatible age-`a₀` charts satisfy
`qᵢ(Tᵢ - a) ∘ chart → s²` in `C^∞` on compacts at every age `a ∈ (1, 2)`. -/
def CodimTwoConeSameChartsRadialStatementGen' (n : ℕ) : Prop :=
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
        ∀ _hL : G₀.LimitCompatible R C,
        ∀ a ∈ Ioo (1 : ℝ) 2,
          ∀ b : Link,
            MapCInfConvergenceOnCompacts {z | 0 < z.1}
              (fun i z => (X (φ (s i))).radial (y (φ (s i))) ((X (φ (s i))).T - a)
                (G₀.chart i b z))
              (fun z => z.1 ^ 2)

variable (E) in
/-- **Primed child (metric; lines 5915–5935).** `CodimTwoConeSameChartsMetricStatementGen`
with the extra hypothesis `G₀.LimitCompatible R C`: limit-compatible age-`a₀` charts satisfy
the metric convergence at time `Tᵢ - a` for every age `a ∈ (1, 2)`. -/
def CodimTwoConeSameChartsMetricStatementGen' (n : ℕ) : Prop :=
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
        ∀ _hL : G₀.LimitCompatible R C,
        ∀ a ∈ Ioo (1 : ℝ) 2,
          ∀ b : Link,
            ∀ K : Set (ConeHalfModel (codimTwoSplitDim n)), IsCompact K → K ⊆ {z | 0 < z.1} →
            ∀ p : ℕ, MapCPConvergenceOn
              (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) p
              (fun i => coneChartMetricCoord ((X (φ (s i))).S.base.metric
                ((X (φ (s i))).T - a)) (G₀.chart i b))
              (coneEuclideanMetricCoord (codimTwoSplitDim n))

variable (E) in
/-- **Primed child (exhaustion; lines 5915–5935).** `CodimTwoConeSameChartsExhaustionStatementGen`
with the extra hypothesis `G₀.LimitCompatible R C`: limit-compatible age-`a₀` charts satisfy
the exhaustion at time `Tᵢ - a` for every age `a ∈ (1, 2)`. -/
def CodimTwoConeSameChartsExhaustionStatementGen' (n : ℕ) : Prop :=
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
        ∀ _hL : G₀.LimitCompatible R C,
        ∀ a ∈ Ioo (1 : ℝ) 2,
          ∀ ρ : ℝ, 0 < ρ →
            ∃ K : Set (ConeHalfModel (codimTwoSplitDim n)),
              IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
                (X (φ (s i))).coneGoodSet (y (φ (s i))) ((X (φ (s i))).T - a) ρ ⊆
                  ⋃ b, G₀.chart i b '' K

/-! ## The primed children are no stronger than the frozen ones -/

/-- The primed coordinate child follows from the frozen one. -/
theorem codimTwoConeSameChartsCoordPrime_of_frozen {n : ℕ}
    (h : CodimTwoConeSameChartsCoordStatementGen.{u} E n) :
    CodimTwoConeSameChartsCoordStatementGen'.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ _ a ha
  exact h hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀ a ha

/-- The primed radial child follows from the frozen one. -/
theorem codimTwoConeSameChartsRadialPrime_of_frozen {n : ℕ}
    (h : CodimTwoConeSameChartsRadialStatementGen.{u} E n) :
    CodimTwoConeSameChartsRadialStatementGen'.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ _ a ha
  exact h hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀ a ha

/-- The primed metric child follows from the frozen one. -/
theorem codimTwoConeSameChartsMetricPrime_of_frozen {n : ℕ}
    (h : CodimTwoConeSameChartsMetricStatementGen.{u} E n) :
    CodimTwoConeSameChartsMetricStatementGen'.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ _ a ha
  exact h hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀ a ha

/-- The primed exhaustion child follows from the frozen one. -/
theorem codimTwoConeSameChartsExhaustionPrime_of_frozen {n : ℕ}
    (h : CodimTwoConeSameChartsExhaustionStatementGen.{u} E n) :
    CodimTwoConeSameChartsExhaustionStatementGen'.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ _ a ha
  exact h hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀ a ha

end RicciFlow.Bamler.Structure
