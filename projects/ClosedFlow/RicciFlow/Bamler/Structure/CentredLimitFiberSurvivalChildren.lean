/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatComponentChildren
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal

/-! # Children of child 7a, the complete surviving fiber with the coordinate limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7142. Units and pointing as in `CentredLimitFlatComponentChildren.lean`: the forward rows
`CentredPastRows.limitRow` are pointed at `(pᵢ, zᵢ + 1/2)`, shifted time is paper time divided
by two, and the centre `(pᵢ, zᵢ)` sits at shifted time `-1/2`. The paper's survival window
`(-3/2, -1/2)` is the shifted window `(-3/4, -1/4)`; the fiber floor `r̃ ≥ 1/2` of the rows
(row units, `IntrinsicFiberFloorAt`) is exactly what gives survival on it.

The frozen `CentredLimitFiberSurvivalStatement` (child 7a) is closed by
`centredLimitFiberSurvival_of_children` over five named children. The vocabulary
`CentredLimitSplitTie C κ y∞` says that a single function `y∞` on the space-time of the limit
is, at every point of every regular chart slice `-1/2` (interior chart time, dimension `4`), the
limit along `κ` of the rows' normalized splitting coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))`, and is
smooth in every such chart.

* `CentredLimitSplitTieStatement` (lines 7127–7129, `Lem_splitting_map_HE_control_beyond`,
  `Lem_conv_P_star`): a further subsequence `κ'` and the tied `y∞`;
* `CentredLimitTieIdentitiesStatement` (lines 7130–7131, `eq_y_infty_identities` at the slice
  `-1/2`): the tied `y∞` has orthonormal gradients and vanishing Hessian on every such chart;
* `CentredLimitFiberTubeStatement` (lines 7140–7142, completeness): a chart `c` through `x∞`
  whose fiber `{y∞ = 0}` is preconnected and meets every closed slice ball in a compact set;
* `CentredLimitFiberFloorLimitStatement` (line 7141 and the fiber floor, line 7142): every
  point of the component of `{y∞ = 0}` through `x∞` inside a chart is a within-`C` limit of row
  points of curvature radius `≥ 1/2` at row time `zᵢ`;
* `CentredLimitHalfRadiusChartStatement` (line 7142, `SYNConvParabNbhd`): every within-`C` limit
  of row points of curvature radius `≥ 1/2` at time `zᵢ` lies on a regular chart whose times
  contain `(-3/4, -1/4)`.

The assembly proves the zero `y∞(x∞) = 0` (the tie at the centres, whose normalized
coordinates vanish) and the survival clause (preconnected fiber, fiber floor, half-radius chart).
The fiber floor is used only in its source form (`CentredPastRows.fiber`); the over-strong
`firstRegular` clause is a row binder and no child needs more of it than the manifold structure
of the source fiber. Prop 16.1 is not used.

No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, an all-`φ`/all-`Δ` hypothesis,
`CentredPastRadiusFloorStatement`, `CentredPastWindowCurvatureBoundStatement`,
`CentredPastEnlarged*` or `CentredPastCurvatureDecayStatement`. No child reads
`FlatWindowConverges`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Two small facts -/

/-- The normalized splitting coordinates vanish at the pole point. -/
theorem centredSplitCoord_self {M : Type*} (B : Matrix (Fin 2) (Fin 2) ℝ)
    (y : Fin 2 → ℝ → M → ℝ) (t : ℝ) (q : M) (a : Fin 2) :
    centredSplitCoord B y t q a q = 0 := by
  simp [centredSplitCoord, splittingLinearAction, poleShiftedCoordinates]

/-- **Convergence within a centred-row correspondence passes to subsequences.** -/
theorem CentredLimitPointsConverge.comp [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {σ : ℕ → ℕ} {s : ℕ → ℝ} {x : ∀ n, (Z (φ (σ n))).M} {q : R.flow.SpaceTime}
    (h : CentredLimitPointsConverge C σ s x q) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    CentredLimitPointsConverge C (σ ∘ κ) (s ∘ κ) (fun k => x (κ k)) q := by
  obtain ⟨xs, hxs, hc⟩ := h
  exact ⟨fun k => xs (κ k), fun k => hxs (κ k),
    MetricFlow.SmoothConvergence.pointConvergesWithin_reindex_comp hκ hc⟩

/-! ## Vocabulary -/

/-- **The tie.** The function `yfun` on the space-time of the limit is, on the slice `-1/2` of
every regular chart of dimension `4` with `-1/2` an interior chart time, smooth, and the
pointwise limit along `κ` of the rows' normalized splitting coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))`
read at row time `zᵢ`, along every row sequence converging within `C` to the chart point. Values
of `yfun` off these chart slices are never read. -/
def CentredLimitSplitTie [NeZero (Module.finrank ℝ E)] {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
    {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
    {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i)}
    {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
    {h : CentredPastRows A X e y w T₀ L z p B δ D} {Y : ℝ} {hent : h.PoleEntropy Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (κ : ℕ → ℕ) (yfun : Fin 2 → R.flow.SpaceTime → ℝ) : Prop :=
  ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
    (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 →
    (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q' => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)))) ∧
    ∀ (q' : c.Carrier) (xs : ∀ n, (X (φ (κ n))).data.M),
      CentredLimitPointsConverge C κ (fun _ => -1 / 2) xs (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)) →
      ∀ a, Tendsto (fun n => centredSplitCoord (B (φ (κ n))) (y (φ (κ n))) (z (φ (κ n))).time
        (p (φ (κ n))) a (xs n)) atTop (𝓝 (yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))))

/-! ## The children -/

/-- **Child 7a-1: the tied coordinate limit** (Bamler III lines 7127–7129,
`Lem_splitting_map_HE_control_beyond` and `Lem_conv_P_star`). With all binders of 7a, along a
further subsequence `κ'` of the Claim's `κ` there is a single `y∞` on the limit space-time tied
to the rows (`CentredLimitSplitTie C (κ ∘ κ') y∞`).

*Why true (route).* `Lem_splitting_map_HE_control_beyond` bounds the normalized splitting maps
locally uniformly on `P*`-neighbourhoods around the pole (they are heat solutions on the regular
window `[zᵢ - δᵢ⁻¹, zᵢ + 1]`, `CentredPastRows.heat`, `smooth`). The slice convergence of the
forward rows on regular chart slices (`LimitRowSliceEngineStatement`, the proved
`limitRowSliceEngine`) with interior parabolic estimates gives local `C^k` bounds on the pulled
back coordinates. Arzelà–Ascoli along a countable exhaustion of `ℛ_{-1/2}` and a diagonal
subsequence `κ'` (`Lem_conv_P_star`) give the `C^∞_loc` limit `y∞`, smooth in every chart. The
tie: a row sequence converging within `C` to a chart point is eventually in the image of the
convergence diffeomorphisms with preimages converging (Bamler II Theorem 9.31), and the
coordinates are locally uniformly Lipschitz. Size: 300–450. Next split if needed: (i) the
uniform local bounds (`Lem_splitting_map_HE_control_beyond`); (ii) the diagonal extraction and
the tie through the slice convergence.

*Refute verdict (adversarial).* Not vacuous: on static flat `ℝ⁴` rows with linear `y`, `y∞` is
the linear limit. Subsequence: `κ'` comes after the Claim's `κ`; the tie is stated along
`κ ∘ κ'` only. Quantifier order: one `y∞` for all charts (chart-independent, which is what makes
the tube and the survival children read the same function); it is determined at chart points
of the slice `-1/2` by the tie. Junk values: the rows are read only at time `zᵢ`, inside the
regular splitting window; `y∞` off the chart slices is never read. -/
def CentredLimitSplitTieStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ yfun : Fin 2 → R.flow.SpaceTime → ℝ,
      CentredLimitSplitTie C (κ ∘ κ') yfun

/-- **Child 7a-2: the identities of the tied limit at the slice `-1/2`** (Bamler III lines
7130–7131, `Thm_limit_from_strong_splitting`, `eq_y_infty_identities`). For every tied `y∞`
(along any further subsequence `κ'`), on every regular chart of dimension `4` with `-1/2` an
interior chart time, the slice functions `y∞ ∘ c(·, -1/2)` have orthonormal gradients and
vanishing Hessians for `g'_{-1/2}`.

*Why true (route).* The tie determines `y∞` at every chart point of the slice `-1/2` (every
such point is a within-`C` limit of row points, `𝔽`-convergence on compact time intervals with
full support). So `y∞ ∘ c(·, -1/2)` is the `C^∞_loc` limit of `Lem_conv_P_star`, which extends
smoothly to the space-time neighbourhood `c × (-1/2 - ε, -1/2 + ε)`. On the slices `s < -1/2`
the strong splitting integrals (`CentredPastRows.split`, through `splitRow_split` and the
frozen `LimitFromStrongSplittingStatement` children `StrongSplittingSliceGramStatement`,
`StrongSplittingSliceHessianStatement`) give `⟨∇y∞ᵃ, ∇y∞ᵇ⟩ = δᵃᵇ` and `∇²y∞ = 0`; continuity in
time of the smooth limit carries both to `s = -1/2`. Size: 200–350 over the frozen strong
splitting children (identification of their coordinate limits with the tied `y∞` by uniqueness
of pointwise limits, and the continuity step).

*Refute verdict (adversarial).* Not vacuous (flat rows, linear `y`). Junk values: the
identities are read at the slice `-1/2` only, at genuine chart points; the chart's time `-1/2`
is interior, so the continuity step from `s < -1/2` is inside the chart. Quantifier order:
universal in `κ'` and `y∞`; this is true because the tie pins `y∞` on the chart slice.
`yfun` values off chart slices are not read. The dimension hypothesis `c.dim = 4` only weakens
the child. -/
def CentredLimitTieIdentitiesStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin 2 → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTie C (κ ∘ κ') yfun →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 →
      ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q'
          (gradientFun (c.metric (-1 / 2)) (fun q'' => yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)))
            q')
          (gradientFun (c.metric (-1 / 2)) (fun q'' => yfun b (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)))
            q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2))
          (fun q'' => yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩))) q' = 0

/-- **Child 7a-3: the tube chart with the complete fiber** (Bamler III lines 7140–7142). For
every tied `y∞`, there is a regular chart `c` of dimension `4` with `-1/2` an interior chart
time, through `x∞ = c₀(q₀, -1/2)`, whose fiber `{y∞ ∘ c(·, -1/2) = 0}` is preconnected and meets
every closed slice ball about the point over `x∞` in a compact set.

*Why true (route).* `Σ∞ = y∞⁻¹(0) ∩ ℛ_{-1/2}` is a totally geodesic surface (7a-2), and its
component `Σ⁰∞` through `x∞` has the uniform floor `r̃ ≥ 1/2` (children 7a-4 and 7a-5 at each of
its points). Hence a uniform `ρ > 0` with `B(x', ρ)` surviving on `(-1/2 - ρ², -1/2 + ρ²)` for
all `x' ∈ Σ⁰∞`, so `Σ⁰∞` is complete (a Cauchy sequence in `Σ⁰∞` eventually lies in one
`ρ`-ball inside `ℛ`, and `Σ∞` is closed in `ℛ_{-1/2}`). The normal exponential map
`Σ⁰∞ × B²_ρ → ℛ_{-1/2}` is an isometry onto an open set (flat, `∇²y∞ = 0`, so a local
product with `y∞` the second factor); flowing it along `∂_t` over `(-1/2 - ρ², -1/2 + ρ²)`
(`RegularChart.flowBox`, `ChartRealizationProof.lean`, and the chart of
`UnscathedChartRealizationK`) gives `c`. Its fiber is `Σ⁰∞ × {0}`, connected; a closed chart
ball meets it in a closed set bounded for the intrinsic distance of `Σ⁰∞` (the projection of a
Riemannian product is `1`-Lipschitz), compact by Hopf–Rinow. Size: beyond 400. Next split, at
the same binders: (i) the uniform floor and completeness of `Σ⁰∞` (over 7a-4, 7a-5);
(ii) the tube: the slice open set `Σ⁰∞ × B²_ρ` as an `Opens (SliceManifold …)` and its flow box.

*Refute verdict (adversarial).* Not vacuous: for flat `ℝ⁴` rows, `c` the whole `ℝ⁴` chart over
`(-1, 0)` and the fiber `ℝ²`. The chart is chosen by the producer, so a thin tube whose level
set is exactly `Σ⁰∞` witnesses it; no other component of `Σ∞` is claimed complete, and
preconnectedness is what keeps other components out. Junk values: the fiber and the balls are
read in the chart at the slice `-1/2`, an interior chart time. Subsequence: `κ'` and `y∞` are
given; no further subsequence is taken. Quantifier order: universal in the tied `y∞`, true
since the tie pins `y∞` at the chart slices. -/
def CentredLimitFiberTubeStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin 2 → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTie C (κ ∘ κ') yfun →
    ∃ (c : R.flow.RegularChart) (q : c.Carrier) (hq : (-1 / 2 : ℝ) ∈ c.times),
      c.dim = 4 ∧ (-1 / 2 : ℝ) ∈ interior c.times ∧
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) ∧
      IsPreconnected {q' | ∀ a, yfun a (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) = 0} ∧
      ∀ r : ℝ, IsCompact ({q' | ∀ a, yfun a (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))

/-- **Child 7a-4: the fiber floor in the limit** (Bamler III line 7141 and the first half of
line 7142; assumption (v) of `Lem_improve_rrm_10`, `CentredPastRows.fiber`). For every tied
`y∞` and every regular chart `c` of dimension `4` with `-1/2` an interior chart time and a point
`q` with `c(q, -1/2) = x∞`, every point `q'` of the connected component through `q` of the chart
fiber `{y∞ ∘ c(·, -1/2) = 0}` is, along a further subsequence `κ''`, a within-`C` limit of row
points `x'ᵢ` with `r_Rm(x'ᵢ, zᵢ) ≥ 1/2`.

*Why true (route).* The chart fiber is a surface (orthonormal gradients, 7a-2), so its
components are path components. Take a path `γ` from `q` to `q'` in it, of length `ℓ`. The
`C¹_loc` convergence of the pulled-back coordinates to `y∞` near `γ` (`Lem_conv_P_star`; the tie
pins the limit) and the implicit function theorem lift `γ` to paths `γᵢ` in the row fibers
`Σᵢ = {Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ)) = 0} = {yᵢ = (z.first, z.second)}` at time `zᵢ` from `pᵢ`, of length
`≤ ℓ + 1` for large `i`, converging to `γ`. Their endpoints `x'ᵢ` converge within `C` to
`c(q', -1/2)` and are at intrinsic fiber distance `< ℓ + 1 < Dᵢ` from `pᵢ` eventually
(`Dᵢ → ∞`, `CentredPastRows.fiber_tendsto`). The source fiber floor
`IntrinsicFiberFloorAt … (pᵢ) (Dᵢ)` (`CentredPastRows.fiber`; its point over `pᵢ` is `pᵢ`) gives
`r_Rm(x'ᵢ, zᵢ) ≥ 1/2`. Only the source form is used: lengths of curves in the regular level set
for the fiber metric `regularLevelMetric`. Size: 300–450. Next split if needed: (i) the lifted
paths and their convergence (implicit function theorem along `γ`); (ii) the length comparison
with `riemannianEDistOf gFiber`.

*Refute verdict (adversarial).* Not vacuous (flat rows; the fibers are planes with `D = ∞`
floors). Junk values: row points are read at time `zᵢ`, inside the regular window, and the
fiber floor is the row binder in its source form. Restricting to the component through `x∞`
is necessary: other components of `Σ∞` need not carry the floor. Subsequence: `κ''` comes after
`κ ∘ κ'` and is used only for this point. Quantifier order: `κ''` and `x'ᵢ` depend on `q'`. -/
def CentredLimitFiberFloorLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin 2 → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTie C (κ ∘ κ') yfun →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ q : c.Carrier,
      c.toSpaceTime (q, ⟨-1 / 2, hc⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      ∀ q' ∈ connectedComponentIn {q'' | ∀ a, yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)) = 0} q,
      ∃ κ'' : ℕ → ℕ, StrictMono κ'' ∧ ∃ xs : ∀ n, (X (φ (κ (κ' (κ'' n))))).data.M,
        (∀ n, ENNReal.ofReal (1 / 2) ≤
          curvatureRadius (X (φ (κ (κ' (κ'' n))))).data.S (xs n) (z (φ (κ (κ' (κ'' n))))).time) ∧
        CentredLimitPointsConverge C (κ ∘ κ' ∘ κ'') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))

/-- **Child 7a-5: a half curvature radius survives into the limit** (Bamler III line 7142;
Bamler II `SYNConvParabNbhd`, Theorem 9.58, Definition 9.30, Theorem 9.31(a)). Along every
`𝔽`-limit of the centred limit rows and every subsequence `σ`, every within-`C` limit `x` of row
points `xᵢ` with `r_Rm(xᵢ, zᵢ) ≥ 1/2` is `c'(q'', -1/2)` for a regular chart `c'` whose times
contain the open window `(-3/4, -1/4)` (paper `(-3/2, -1/2)`).

*Why true (route).* The radius `1/2` at `(xᵢ, zᵢ)` (two-sided, `curvatureRadius`) gives
`|Rm| ≤ 4` on `B_{zᵢ}(xᵢ, 1/2) × [zᵢ - 1/4, zᵢ + 1/4]`, inside the regular window
`[zᵢ - δᵢ⁻¹, zᵢ + 100]` and inside the row slab (shifted times `[-3/4, -1/4]`). As in
`CentredLimitCentreChartStatement` (the same argument with radius `1` at the centres),
`SYNConvParabNbhd` gives `x ∈ ℛ` and, for `A < 1/2`, survival of `B(x, A)` on closed
sub-windows of `(-3/4, -1/4)`. The chart is built in the open time restriction to
`J = Ioo (-3/4) (-1/4)` by `unscathedChartRealizationK` and lifted to `R` by
`RegularChart.liftTimeRestrictionOfLeftAccumulation`. Size: 300–450, sharing its generic
open-window step with `CentredLimitCentreChartStatement`. Next split: (i) `x ∈ ℛ` with
`B(x, A)` surviving on `(-3/4, -1/4)` (`SYNConvParabNbhd`, the row radius only); (ii) the
generic open-window chart (no rows).

*Refute verdict (adversarial).* Not vacuous: the centres themselves (`r_Rm(pᵢ, zᵢ) ≥ 1`,
`CentredPastRows.radius`) satisfy the hypothesis. The window is open at both ends: no
closed-end survival at `-3/4` or `-1/4` is asked, which the radius `1/2` would not give.
Junk values: the radius is read in the full source solution at row time `zᵢ`, regular on
`[zᵢ - δᵢ⁻¹, zᵢ + 100]`. Quantifier order: universal in `σ` and in the limit `x`; true since
the radius holds along the whole sequence. The time of `x` is `-1/2` by the convergence. -/
def CentredLimitHalfRadiusChartStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ xs : ∀ n, (X (φ (σ n))).data.M,
    (∀ n, ENNReal.ofReal (1 / 2) ≤ curvatureRadius (X (φ (σ n))).data.S (xs n) (z (φ (σ n))).time) →
    ∀ x : R.flow.SpaceTime, CentredLimitPointsConverge C σ (fun _ => -1 / 2) xs x →
    ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
      Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧ c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = x

/-! ## The assembly -/

/-- **Child 7a (`CentredLimitFiberSurvivalStatement`) over its five children.** The tie (7a-1)
gives `κ'` and `y∞`, obtained once and passed as data. The tube (7a-3) gives the chart `c`
through `x∞`; `y∞ ∘ c(·, -1/2)` is the coordinate. Its smoothness and the tie are 7a-1 at `c`,
the identities are 7a-2 at `c`. The zero at the point over `x∞` comes from the tie at the
centres `pᵢ` (the Claim's convergence along `κ ∘ κ'`), whose normalized coordinates vanish.
Survival: a fiber point lies in the component of the preconnected fiber through `x∞`, so the
fiber floor (7a-4) makes it a limit of row points of radius `≥ 1/2`, and 7a-5 gives a chart over
`(-3/4, -1/4) ⊇ uIcc t (-1/2)`. -/
theorem centredLimitFiberSurvival_of_children
    (htie : CentredLimitSplitTieStatement.{u} E)
    (hid : CentredLimitTieIdentitiesStatement.{u} E)
    (htube : CentredLimitFiberTubeStatement.{u} E)
    (hfloor : CentredLimitFiberFloorLimitStatement.{u} E)
    (hhalf : CentredLimitHalfRadiusChartStatement.{u} E) :
    CentredLimitFiberSurvivalStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  obtain ⟨κ', hκ', yfun, hT⟩ :=
    htie hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  obtain ⟨c, q, hq, hcd, hint, hx, hpre, hcpt⟩ :=
    htube hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
      κ' hκ' yfun hT
  obtain ⟨hsm, htc⟩ := hT c hq hint hcd
  have hconv' : CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
      (fun n => p (φ (κ (κ' n)))) (c.toSpaceTime (q, ⟨-1 / 2, hq⟩)) := by
    rw [hx]
    exact hconv.comp hκ'
  have hzero : ∀ a, yfun a (c.toSpaceTime (q, ⟨-1 / 2, hq⟩)) = 0 := by
    intro a
    refine tendsto_nhds_unique (htc q _ hconv' a) ?_
    simp only [Function.comp_apply, centredSplitCoord_self]
    exact tendsto_const_nhds
  refine ⟨κ', hκ', c, q, hq, fun a q' => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)), hcd, hint,
    hx, hsm, fun {_} => hid hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d
      hc₀t hconv κ' hκ' yfun hT c hq hint hcd, hzero, htc, hcpt, ?_⟩
  intro q' hq' t ht
  have hmem : q' ∈ connectedComponentIn
      {q'' | ∀ a, yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hq⟩)) = 0} q :=
    hpre.subset_connectedComponentIn hzero subset_rfl hq'
  obtain ⟨κ'', hκ'', xs, hrad, hxs⟩ :=
    hfloor hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
      κ' hκ' yfun hT c hq hint hcd q hx q' hmem
  obtain ⟨c', q'', h₁, hwin, heq⟩ :=
    hhalf hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim (κ ∘ κ' ∘ κ'')
      (hκ.comp (hκ'.comp hκ'')) xs hrad _ hxs
  have hhalfmem : (-1 / 2 : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := by norm_num
  exact ⟨c', q'', h₁, hwin ht, (ordConnected_Ioo.uIcc_subset ht hhalfmem).trans hwin, heq⟩

end RicciFlow.Bamler.Structure
