/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeRadialAgePropProof
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlue
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # The same-chart children of Prop 16.1 from the space-time glue

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorems 9.31 and 9.58.

The four same-chart children of `CodimTwoConeRadialAgePropProof.lean` ask for convergence of
the **fixed** age-`a₀` charts `G₀.chart` at an age `a` along the **same** sequence `φ ∘ s`.
Lane B's gluing child `LimitRowSpacetimeGlueAlongStatement E` gives the space-time maps of
Theorem 9.31 only along a further subsequence of every subsequence. Each target field is of
"eventually" type about fixed charts, so it follows from its subsequential form
(`eventually_of_forall_subseq`). This module proves that reduction:

* `eventually_of_sameChartsGlue`: the window `Ioo (-3) 0` of the bad-row slab limit, read as a
  limit-row slab limit (`isLimitRowSlabLimit_of_isBadRowSlabLimit`), satisfies `Setting`
  (`IsLimitRowSlabLimit.exists_setting_restrict`); with the glue, a property that holds along
  a further subsequence of every subsequence carrying glued maps holds eventually;
* `mapCPConvergenceOn_iff_eventually`: `C^p` convergence on a set is "for all `ε`, eventually";
* the headlines `codimTwoConeSameChartsCoord_of_glue`, `codimTwoConeSameChartsRadial_of_glue`,
  `codimTwoConeSameChartsMetric_of_glue`, `codimTwoConeSameChartsExhaustion_of_glue`, and
  `codimTwoConeRadialAgePropagationGen_of_glue` (the frozen age-propagation child);
* `codimTwoConeSameChartsCoordTransfer_of_target` and its three siblings: each transfer child
  follows from its target, so the children are no stronger than the frozen statements.

The geometric content sits in four **transfer children**, one per field. Each says: given glued
maps `D` along `φ ∘ s ∘ ν` on a window `Ioo w 0` with `w < -2`, the field holds along a
further subsequence `ν ∘ μ`. Each is implied by its target (take `μ = id`), so it is no
stronger than the frozen child it serves; it is the target localized to a subsequence that
carries Theorem 9.31 maps.

## Faithfulness notes

* The exhaustion child chooses its compact set `K` **before** the window data and the
  subsequence, as the subsequence principle needs (`ρ' = ρ'(ρ, Y, a, a₀)` up front).
* The window start `w` and tail `M` are arbitrary in the children (`w < -2`, so the times
  `-a`, `-a₀ ∈ (-2, -1)` lie in the window); the headlines use `w = -3` and the tail of
  `IsLimitRowSlabLimit.exists_setting_restrict`.
* `RegularPartsCompatible` of the window is `Setting.regularPartsCompatible'`.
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

/-! ## Subsequence principles -/

/-- `C^p` convergence on `K` is: for every `ε > 0`, eventually the derivative defects of order
`≤ p` are `≤ ε` on `K`. -/
theorem mapCPConvergenceOn_iff_eventually {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set V} {p : ℕ}
    {Φ : ℕ → V → W} {Φinf : V → W} :
    MapCPConvergenceOn K p Φ Φinf ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ r : ℕ, r ≤ p → ∀ x ∈ K, mapDerivNorm r (Φ k) Φinf x ≤ ε :=
  forall₂_congr fun _ _ => eventually_atTop.symm

/-! ## The transfer children -/

variable (E) in
/-- **Transfer child (coordinates; lines 5915–5935, Paper II Theorems 9.31 and 9.58).** Under
the hypotheses of `CodimTwoConeSameChartsCoordStatementGen`, given glued space-time maps `D`
of Theorem 9.31 along `φ ∘ s ∘ ν` on a window `Ioo w 0` with `w < -2`, the age-`a₀` charts
satisfy the coordinate convergence at age `a` along a further subsequence `ν ∘ μ`.

Why true: it follows from the target with `μ = id`. Directly: by the age-`a₀` fields the
charts are near-isometric injective local diffeomorphisms whose images contain almost
Euclidean balls on which `fᵢ` is bounded, so (point compactness, pseudolocality) the chart
image of a compact `K ⊂ {s > 0}` lies eventually in `D.map` of a compact subset of `ℛ*`
whose `∂_t`-orbit between times `-a₀` and `-a` stays in `ℛ*` (the static limit has `ℛ`
invariant under `∂_t`; the window contains both times since `w < -2`). After a further
subsequence `yⁱ ∘ D.map` converges smoothly in space-time to a static `y∞'` with
`∇² y∞' = 0` (strong splitting), and `D.time_vector` gives `ψᵢ^* ∂_t → ∂_t`; integrating
`∂_t yⁱ = Δ yⁱ → 0` at fixed points of `Mᵢ` transports `coordinate_converges` from age `a₀`
to age `a`, with the same limit `z.2 j`. -/
def CodimTwoConeSameChartsCoordTransferStatementGen (n : ℕ) : Prop :=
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
          ∀ w : ℝ, w < -2 → ∀ M : ℕ, (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
          Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
            (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
            (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
          ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
            (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
            (hcompat : RegularPartsCompatible
              (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
          ∀ ν : ℕ → ℕ, StrictMono ν →
          LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
            (s ∘ ν) →
          ∃ μ : ℕ → ℕ, StrictMono μ ∧
            MapCInfConvergenceOnCompacts {z | 0 < z.1}
              (fun k z => y (φ (s (ν (μ k)))) j ((X (φ (s (ν (μ k))))).T - a)
                (G₀.chart (ν (μ k)) b z))
              (fun z => z.2 j)

variable (E) in
/-- **Transfer child (radial functions; lines 5915–5935, Paper II Theorems 9.31 and 9.58).**
Under the hypotheses of `CodimTwoConeSameChartsRadialStatementGen`, given glued maps `D` along
`φ ∘ s ∘ ν` on a window `Ioo w 0` with `w < -2`, the age-`a₀` charts satisfy
`qᵢ(Tᵢ - a) ∘ chart → s²` along a further subsequence `ν ∘ μ`.

Why true: it follows from the target with `μ = id`. Directly: as in the coordinate transfer
child the chart images lie in `D.map` of compacta of `ℛ*` whose `∂_t`-orbits stay in `ℛ*`.
After a further subsequence `fᵢ ∘ D.map`, `yⁱ ∘ D.map` and `Wᵢ` converge; on the static
self-similar limit `f∞ = W∞ + (s² + |y|²)/(4τ)` at age `τ`, so `q∞ = s²` at every age, and
`W∞` is pinned by `radial_converges` at age `a₀`, hence is the same at age `a`. -/
def CodimTwoConeSameChartsRadialTransferStatementGen (n : ℕ) : Prop :=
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
          ∀ w : ℝ, w < -2 → ∀ M : ℕ, (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
          Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
            (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
            (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
          ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
            (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
            (hcompat : RegularPartsCompatible
              (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
          ∀ ν : ℕ → ℕ, StrictMono ν →
          LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
            (s ∘ ν) →
          ∃ μ : ℕ → ℕ, StrictMono μ ∧
            MapCInfConvergenceOnCompacts {z | 0 < z.1}
              (fun k z => (X (φ (s (ν (μ k))))).radial (y (φ (s (ν (μ k)))))
                ((X (φ (s (ν (μ k))))).T - a) (G₀.chart (ν (μ k)) b z))
              (fun z => z.1 ^ 2)

variable (E) in
/-- **Transfer child (metrics; lines 5915–5935, Paper II Theorems 9.31 and 9.58).** Under the
hypotheses of `CodimTwoConeSameChartsMetricStatementGen`, given glued maps `D` along
`φ ∘ s ∘ ν` on a window `Ioo w 0` with `w < -2`, for every compact `K ⊂ {s > 0}` and order
`p` the pull-backs by the age-`a₀` charts of the metrics at time `Tᵢ - a` converge in `C^p`
to `ds² + |dy|²` along a further subsequence `ν ∘ μ`.

Why true: it follows from the target with `μ = id`. Directly: on the `∂_t`-orbits of the
chart images (compact subsets of `ℛ*` of the static, Ricci-flat limit) `D.joint_metric` and
`D.time_vector` give `Ricᵢ → 0` in `C^∞`, so `∂_t gᵢ = -2 Ricᵢ → 0`; integrating at fixed
points of `Mᵢ` between `Tᵢ - a₀` and `Tᵢ - a` transports `metric_converges`. -/
def CodimTwoConeSameChartsMetricTransferStatementGen (n : ℕ) : Prop :=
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
            ∀ p : ℕ,
          ∀ w : ℝ, w < -2 → ∀ M : ℕ, (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
          Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
            (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
            (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
          ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
            (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
            (hcompat : RegularPartsCompatible
              (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
          ∀ ν : ℕ → ℕ, StrictMono ν →
          LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
            (s ∘ ν) →
          ∃ μ : ℕ → ℕ, StrictMono μ ∧
            MapCPConvergenceOn (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) p
              (fun k => coneChartMetricCoord ((X (φ (s (ν (μ k))))).S.base.metric
                ((X (φ (s (ν (μ k))))).T - a)) (G₀.chart (ν (μ k)) b))
              (coneEuclideanMetricCoord (codimTwoSplitDim n))

variable (E) in
/-- **Transfer child (exhaustion; lines 5915–5935, Paper II Theorems 9.31 and 9.58).** Under
the hypotheses of `CodimTwoConeSameChartsExhaustionStatementGen`, for every `ρ > 0` there is
**one** compact `K ⊂ {s > 0}`, chosen before the window and the subsequence, such that given
glued maps `D` along `φ ∘ s ∘ ν` on a window `Ioo w 0` with `w < -2`, the controlled row
points at time `Tᵢ - a` lie eventually in `⋃ b, G₀.chart i b '' K` along a further
subsequence `ν ∘ μ`.

Why true: it follows from the target with `μ = id`. Directly: choose `ρ' = ρ'(ρ, Y, a, a₀)`
and take `K` from `G₀.exhausts ρ'`. Controlled points (`r_Rm ≥ ρ`, `fᵢ ≤ ρ⁻¹`, `qᵢ ≥ ρ`)
at `Tᵢ - a` subconverge (point compactness) to cone points of `ℛ_{-a}`; their
`∂_t`-translates to time `-a₀` are cone points with `q∞ ≥ ρ`, `f∞ ≤ ρ'⁻¹` and curvature
radius bounded below, so the same points of `Mᵢ` at `Tᵢ - a₀` are controlled with `ρ'`
(through `D.radius_lower` and the convergence of `fᵢ`, `qᵢ` along a further subsequence);
the usual contradiction argument along the subsequence gives the inclusion eventually. -/
def CodimTwoConeSameChartsExhaustionTransferStatementGen (n : ℕ) : Prop :=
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
              IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧
          ∀ w : ℝ, w < -2 → ∀ M : ℕ, (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
          Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
            (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
            (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
          ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
            (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
            (hcompat : RegularPartsCompatible
              (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
          ∀ ν : ℕ → ℕ, StrictMono ν →
          LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
            (s ∘ ν) →
          ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∀ᶠ k in atTop,
            (X (φ (s (ν (μ k))))).coneGoodSet (y (φ (s (ν (μ k)))))
                ((X (φ (s (ν (μ k))))).T - a) ρ ⊆
              ⋃ b, G₀.chart (ν (μ k)) b '' K

/-! ## The window and the glue -/

/-- **The glue along every subsequence, on the window `Ioo (-3) 0`.** For a bad-row slab limit
with tolerances tending to zero, if a property `P` of indices holds eventually along a further
subsequence `ν ∘ μ` of every subsequence `ν` that carries glued maps along `φ ∘ s ∘ ν` (on some
window tail), then `P` holds eventually. -/
theorem eventually_of_sameChartsGlue (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))}
    (hRC : IsBadRowSlabLimit X φ R C) {s : ℕ → ℕ} (hs : StrictMono s) (P : ℕ → Prop)
    (hP : ∀ (M : ℕ), (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < -3) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M (-3))
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M (-3))
        (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M (-3) o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M (-3) o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M (-3))),
      ∀ ν : ℕ → ℕ, StrictMono ν →
      LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M (-3) hI hIn hcompat
        (s ∘ ν) →
      ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∀ᶠ k in atTop, P (ν (μ k))) :
    ∀ᶠ i in atTop, P i := by
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict
    (Z := fun i => (X i).toLimitRow) htol hZ (-3)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := fun o => hS.ordConnected_times o
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  refine eventually_of_forall_subseq fun σ hσ => ?_
  obtain ⟨ns, hns, ⟨D⟩⟩ :=
    hG Y (fun i => (X i).toLimitRow) htol φ R C hZ (-3) N hlt hS hI hIn hcompat (s ∘ σ)
      (hs.comp hσ)
  obtain ⟨μ, hμ, hev⟩ := hP N hlt hS hI hIn hcompat (σ ∘ ns) (hσ.comp hns) D
  exact ⟨ns ∘ μ, hns.comp hμ, hev⟩

/-! ## The headlines -/

/-- **Coordinates at every age, from the glue and the coordinate transfer child.** -/
theorem codimTwoConeSameChartsCoord_of_glue {n : ℕ}
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hT : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n) :
    CodimTwoConeSameChartsCoordStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b j
    K hK hKU p
  refine mapCPConvergenceOn_iff_eventually.2 fun ε hε => ?_
  refine eventually_of_sameChartsGlue hG htol hRC hs _
    fun M hlt hS hI hIn hcompat ν hν D => ?_
  obtain ⟨μ, hμ, hc⟩ := hT hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀
    a ha b j (-3) (by norm_num) M hlt hS hI hIn hcompat ν hν D
  exact ⟨μ, hμ, mapCPConvergenceOn_iff_eventually.1 (hc K hK hKU p) ε hε⟩

/-- **Radial functions at every age, from the glue and the radial transfer child.** -/
theorem codimTwoConeSameChartsRadial_of_glue {n : ℕ}
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n) :
    CodimTwoConeSameChartsRadialStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b
    K hK hKU p
  refine mapCPConvergenceOn_iff_eventually.2 fun ε hε => ?_
  refine eventually_of_sameChartsGlue hG htol hRC hs _
    fun M hlt hS hI hIn hcompat ν hν D => ?_
  obtain ⟨μ, hμ, hc⟩ := hT hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀
    a ha b (-3) (by norm_num) M hlt hS hI hIn hcompat ν hν D
  exact ⟨μ, hμ, mapCPConvergenceOn_iff_eventually.1 (hc K hK hKU p) ε hε⟩

/-- **Metrics at every age, from the glue and the metric transfer child.** -/
theorem codimTwoConeSameChartsMetric_of_glue {n : ℕ}
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hT : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n) :
    CodimTwoConeSameChartsMetricStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b
    K hK hKU p
  refine mapCPConvergenceOn_iff_eventually.2 fun ε hε => ?_
  refine eventually_of_sameChartsGlue hG htol hRC hs _
    fun M hlt hS hI hIn hcompat ν hν D => ?_
  obtain ⟨μ, hμ, hc⟩ := hT hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀
    a ha b K hK hKU p (-3) (by norm_num) M hlt hS hI hIn hcompat ν hν D
  exact ⟨μ, hμ, mapCPConvergenceOn_iff_eventually.1 hc ε hε⟩

/-- **Exhaustion at every age, from the glue and the exhaustion transfer child.** The compact
set is the one the transfer child chooses before the subsequence. -/
theorem codimTwoConeSameChartsExhaustion_of_glue {n : ℕ}
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hT : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n) :
    CodimTwoConeSameChartsExhaustionStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha ρ hρ
  obtain ⟨K, hK, hKU, hc⟩ := hT hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀
    G₀ a ha ρ hρ
  exact ⟨K, hK, hKU, eventually_of_sameChartsGlue hG htol hRC hs _
    fun M hlt hS hI hIn hcompat ν hν D =>
      hc (-3) (by norm_num) M hlt hS hI hIn hcompat ν hν D⟩

/-- **Age propagation of Prop 16.1 from the glue and the four transfer children.** -/
theorem codimTwoConeRadialAgePropagationGen_of_glue {n : ℕ}
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hRad : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n) :
    CodimTwoConeRadialAgePropagationStatementGen.{u} E n :=
  codimTwoConeRadialAgePropagationGen_of_children (codimTwoConeSameChartsCoord_of_glue hG hCoord)
    (codimTwoConeSameChartsRadial_of_glue hG hRad) (codimTwoConeSameChartsMetric_of_glue hG hMet)
    (codimTwoConeSameChartsExhaustion_of_glue hG hExh)

/-! ## The transfer children are no stronger than the targets -/

/-- The coordinate transfer child follows from its target (`μ = id`). -/
theorem codimTwoConeSameChartsCoordTransfer_of_target {n : ℕ}
    (h : CodimTwoConeSameChartsCoordStatementGen.{u} E n) :
    CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b j
    _ _ _ _ _ _ _ _ ν hν _
  exact ⟨id, strictMono_id,
    (h hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀ a ha b j).comp_subseq hν⟩

/-- The radial transfer child follows from its target (`μ = id`). -/
theorem codimTwoConeSameChartsRadialTransfer_of_target {n : ℕ}
    (h : CodimTwoConeSameChartsRadialStatementGen.{u} E n) :
    CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b
    _ _ _ _ _ _ _ _ ν hν _
  exact ⟨id, strictMono_id,
    (h hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀ a ha b).comp_subseq hν⟩

/-- The metric transfer child follows from its target (`μ = id`). -/
theorem codimTwoConeSameChartsMetricTransfer_of_target {n : ℕ}
    (h : CodimTwoConeSameChartsMetricStatementGen.{u} E n) :
    CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b K hK hKU p
    _ _ _ _ _ _ _ _ ν hν _
  exact ⟨id, strictMono_id,
    (h hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀ a ha b K hK hKU
      p).comp_subseq hν⟩

/-- The exhaustion transfer child follows from its target (`μ = id`). -/
theorem codimTwoConeSameChartsExhaustionTransfer_of_target {n : ℕ}
    (h : CodimTwoConeSameChartsExhaustionStatementGen.{u} E n) :
    CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha ρ hρ
  obtain ⟨K, hK, hKU, hev⟩ :=
    h hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀ a ha ρ hρ
  exact ⟨K, hK, hKU, fun _ _ _ _ _ _ _ _ ν hν _ =>
    ⟨id, strictMono_id, hν.tendsto_atTop.eventually hev⟩⟩

end RicciFlow.Bamler.Structure
