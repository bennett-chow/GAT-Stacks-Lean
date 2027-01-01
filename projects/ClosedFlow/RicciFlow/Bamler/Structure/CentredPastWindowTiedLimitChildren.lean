/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastReachProof
import RicciFlow.Bamler.Structure.LimitRowStarDim
import RicciFlow.Bamler.Structure.LimitRowChartTimesNhd
import RicciFlow.Bamler.Structure.CentredLimitCentreChartClosed
import RicciFlow.Bamler.Structure.CodimTwoConeLimitCompatibleProof
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingTime
import RicciFlow.Bamler.Structure.CentredBlowDownSubseqEntropyProof

/-! # Children of (W): the tied limit on one past window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (TeX line 5331, (i)–(iii),
`eq_y_infty_identities`) and lines 7127–7131; Bamler II, arXiv:2008.09298v2, Theorem 9.31.
The frozen (W) `CentredPastWindowTiedLimitStatement` (`CentredPastTiedLimitChildren.lean`) is
closed by `centredPastWindowTiedLimit_of_children` over four children:

* (G) `LimitRowWindowTiedCompactnessStatement E k` (**generic**, over `LimitRow` families): on a
  window `(a, b)`, `b ≤ 0`, coordinates that are eventually smooth heat solutions on the row
  window `[Tᵢ + a, Tᵢ + b]` and locally uniformly bounded near regular window points have a
  subsequence and a limit `y∞` tied along **every** further subsequence at every regular window
  point. (W) uses it at `b = -1/2`; it is meant also for (S2′)'s leaf (b1) at `b = 0`;
* (B) `CentredPastWindowCoordBoundStatement`: the local bound of (G) for the centred rows
  (`Lem_splitting_map_HE_control_beyond`);
* (L) `CentredPastWindowLocalLimitStatement`: a tied function is, near every chart point at an
  interior chart time of the window, a jointly smooth `Ψ` whose slices are coordinate limits on
  slice convergences;
* (H) `CentredPastWindowLimitHeatStatement`: such a `Ψ` solves the heat equation of the chart.

Proved here: (W)'s pointwise half from (G) and (B) (`centredPastWindowPointwise_of_children`:
the centred coordinates are smooth heat solutions on the row window, by
`poleShifted_linearAction_smooth_heat`); every chart time `< 0` of the limit is interior
(`limitRowChartTimesNhd`), which settles the chart-boundary risk carried by (W): the slice
clauses at a chart time `s ∈ (a, -1/2)` are at an interior time, or the chart is empty; such a
chart has dimension `4` (`limitRowStarDim`); Gram and Hessian come from the proved primed past
splitting (`centredLimitPastSplitting'_of_kernelFloor centredBaseKernelFloor`), `∂_σ = 0` from
(H) and `Δ = tr ∇² = 0` (`laplacian_eq_zero_of_hessTensorAt_eq_zero`), continuity from (L)
through the open embedding of the chart.

No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, a Nash transfer,
`prop161_frontier`, `cor162_canonical_frontier`, `NoncollapsedRFLimit*`, `ℛ = ℛ*`,
`Box210NullEvery`, fixed-time nullity, `hBoot`, `CentredPastRadiusFloor`, `WindowCurvatureBound`,
`Enlarged*`, `CurvatureDecay`, or `Thm1550Compactness/TimeInvariant/Product`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-! ## The generic tie -/

/-- **The generic point tie** of coordinates `y` of limit rows: at the space-time point `x` of
the limit, `v` is the limit along `κ` of `y_{φ(κ n)}` read at row time `T + s`, along every row
sequence converging within `C` to `x` at shifted time `s`. For the centred rows and the
normalized coordinates this is `CentredLimitPointTieAt` (`centredLimitPointTieAt_iff`). -/
def LimitRowPointTieAt [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) {k : ℕ} (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ) (κ : ℕ → ℕ) (s : ℝ)
    (v : Fin k → ℝ) (x : R.flow.SpaceTime) : Prop :=
  ∀ xs : ∀ n, (Z (φ (κ n))).M, CentredLimitPointsConverge C κ (fun _ => s) xs x →
    ∀ l, Tendsto (fun n => y (φ (κ n)) l ((Z (φ (κ n))).T + s) (xs n)) atTop (𝓝 (v l))

section Tie

variable [NeZero (Module.finrank ℝ E)] {A : ℝ}
  {X : ℕ → ClosedUnitRicciSource.{u} E} {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
  {h : CentredPastRows A X e y w T₀ L z p B δ D} {Y : ℝ} {hent : h.PoleEntropy Y}
  {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u}
    (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}

/-- The centred point tie is the generic tie of the normalized coordinates. -/
theorem centredLimitPointTieAt_iff {κ : ℕ → ℕ} {s : ℝ} {v : Fin 2 → ℝ}
    {x : R.flow.SpaceTime} :
    CentredLimitPointTieAt C κ s v x ↔
      LimitRowPointTieAt C (centredPoleCoords B y (fun i => (z i).time) p) κ s v x :=
  Iff.rfl

end Tie

/-! ## The children -/

variable (E) in
/-- **Child (G): tied windowed compactness, generic** (Bamler III Theorem 15.50 (i), the
`C^∞_loc` limit on `ℛ_{(a,b)}`, lines 7127–7131 "standard local derivative estimates";
Bamler II Theorem 9.31). Limit rows `Z` with tolerances `→ 0`, an `𝔽`-limit `(φ, R, C)`, a
window `a < b ≤ 0`, and coordinates `y` that are eventually smooth heat solutions on the row
window `[Tᵢ + a, Tᵢ + b]` and are locally uniformly bounded near every regular window point
(along every subsequence, on row sequences converging within `C` to points of a neighbourhood).
Then every subsequence `κ` has a further subsequence `ξ` and a limit `y∞` tied
(`LimitRowPointTieAt`) along `κ ∘ ξ ∘ θ`, for every `θ`, at every regular point with time in
`(a, b)`.

*Route.* The glued maps `Dg` of Theorem 9.31 on the window (`limitRowSpacetimeGlueAlongTendsto`),
the transferred `C⁰` bound and `limitRowHeatChartGrad` give locally uniform `C¹` bounds of the
chart reads; the row distance comparison makes the values along within-`C` sequences
converging to nearby points eventually close; a countable dense reached family (second
countability of `ℛ_{(a,b)}`) and a diagonal (`IsCompact.tendsto_subseq` on a countable product)
give `ξ`; the Cauchy argument `exists_tendsto_of_dense_equicont` extends the limit to every
regular window point, along every sequence converging within `C`, hence along every further
subsequence. As Lane A's `CentredLimitSplitPointwiseStatement` (slice `-1/2`), with the window
`(a, b)` for the slice. Size: 300–400. Next split: (dense reach and bound) / (local
equicontinuity, from the gradient bound and the row distance) / (diagonal and extension).

*Refute note.* True; not vacuous (static flat rows, `y` linear, `Dg` the identity). Without the
local bound it fails (`yᵢ = i ℓ`). Smoothness and the heat equation are asked only eventually
and only on the row window, which for (W) lies in `[zᵢ - δᵢ⁻¹, zᵢ + 1]`; for `b = 0` the window
ends at the pole time `Tᵢ`. The tie is vacuous at points that no row sequence reaches, which
the route does not need. Quantifiers: `ξ`, `y∞` after `κ`; `θ` universal. -/
def LimitRowWindowTiedCompactnessStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y)
    (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ a b : ℝ, a < b → b ≤ 0 →
    (∀ᶠ i in atTop, ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y i j)) (Icc ((Z i).T + a) ((Z i).T + b) ×ˢ univ)) →
    (∀ᶠ i in atTop, ∀ j, ∀ s ∈ Icc ((Z i).T + a) ((Z i).T + b), ∀ x,
      HasDerivWithinAt (fun s => y i j s x) (sliceLaplacian (Z i).S.base.metric s (y i j s) x)
        (Icc ((Z i).T + a) ((Z i).T + b)) s) →
    (∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo a b → ∃ U ∈ 𝓝 x, ∃ Cb : ℝ,
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x' ∈ U, ∀ xs : ∀ n, (Z (φ (κ n))).M,
        CentredLimitPointsConverge C κ (fun _ => (x'.time : ℝ)) xs x' →
        ∀ᶠ n in atTop, ∀ j, |y (φ (κ n)) j ((Z (φ (κ n))).T + x'.time) (xs n)| ≤ Cb) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∃ ξ : ℕ → ℕ, StrictMono ξ ∧
      ∃ yinf : Fin k → R.flow.SpaceTime → ℝ,
        ∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo a b →
          LimitRowPointTieAt C y (fun n => κ (ξ (θ n))) (x.time : ℝ) (fun l => yinf l x) x

variable (E) in
/-- **Child (B): the local bound of the centred coordinates** (Bamler III
`Lem_splitting_map_HE_control_beyond`, lines 6454–6488, with `Lem_conv_P_star`, line 7129:
"the maps `yᵢ` are locally uniformly bounded on `P^*`-parabolic neighborhoods"). Near every
regular point `x` at a time `< -1/2` there are a neighbourhood `U` and a bound `Cb` such that,
along every subsequence, the normalized coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))` on row sequences
converging within `C` to a point `x' ∈ U` (at its own time) are eventually `≤ Cb`.

*Route.* As Lane A's `CentredLimitSplitReachBoundStatement` (proved at the slice `-1/2` by
the kernel transfer) and `CentredChartFamilyCoordSupStatement`: the strong splitting with
`δᵢ → 0` bounds the coordinates by `C(1 + d_{P*})` from the centre `(pᵢ, zᵢ)`; the
`P*`-distance of row points converging within `C` to points of a small `P*`-ball about `x`
stays bounded; take `U` a small time-slab neighbourhood inside `ℛ_{< -1/2}`. Size: 200–350.

*Refute note.* True; `U` is chosen by the prover, so points of `U` may be taken at times in a
compact subinterval of `(-∞, -1/2)`. Not vacuous (static flat rows, linear `y`). -/
def CentredPastWindowCoordBoundStatement : Prop :=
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
    ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < -1 / 2 → ∃ U ∈ 𝓝 x, ∃ Cb : ℝ,
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x' ∈ U, ∀ xs : ∀ n, (X (φ (κ n))).data.M,
        CentredLimitPointsConverge C κ (fun _ => (x'.time : ℝ)) xs x' →
        ∀ᶠ n in atTop, ∀ j, |centredPoleCoords B y (fun i => (z i).time) p (φ (κ n)) j
          ((z (φ (κ n))).time + 1 / 2 + x'.time) (xs n)| ≤ Cb

variable (E) in
/-- **Child (L): a tied function is locally a smooth coordinate limit** (Bamler III Theorem
15.50 (i), lines 7127–7131; Bamler II Theorem 9.31). Let `y∞` be tied along `κ ∘ θ`, for every
`θ`, at every regular point of the window `(a, -1/2)`. Then at every regular chart `c` and
interior chart time `s₀ ∈ (a, -1/2)` there are `ε > 0` with `[s₀ - ε, s₀ + ε]` inside the chart
times and the window, and `Ψ`, jointly smooth on `c.Carrier × (s₀ - ε, s₀ + ε)`, equal to
`y∞ ∘ c` there, whose time slices are coordinate limits on slice convergences onto
`(c.Carrier, g'_s)` along some subsequences.

*Route.* The glued maps `Dg` on a window containing `[s₀ - ε, s₀ + ε]` give a space-time
coordinate family `F` over `c` (`SpaceTimeCoordFamily`, `F.map i (q, s) = Dg.map i (c(q, s))`,
as `centredLimitSpaceTimeChartFamily_of_jetBound` at the window `-1`), with jet bounds from (B)
and the interior estimates (`limitRowHeatChartGrad`'s proof with all jets,
`driftParabolicJetFromSup`); `spaceTimeCoordJointLimit` along `κ` gives `κ''` and `Ψ`;
`spaceTimeCoordLimit_of_joint` gives the slice coordinate limits; `Dg.point_tendsto` makes
`Dg.map (c(q, s)) → c(q, s)` within `C`, so the tie along `κ ∘ κ''` pins `y∞(c(q, s)) = Ψ(q, s)`.
Size: 300–400.

*Refute note.* True; not vacuous (static flat rows, linear `y`). The identification uses only
ties at regular points (`s` interior), and the slices are coordinate limits along some
subsequence, which is what the primed past splitting reads. -/
def CentredPastWindowLocalLimitStatement : Prop :=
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
    ∀ (a : ℝ) (κ : ℕ → ℕ), StrictMono κ → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
    (∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo a (-1 / 2) →
      CentredLimitPointTieAt C (fun n => κ (θ n)) (x.time : ℝ) (fun l => yinf l x) x) →
    ∀ (c : R.flow.RegularChart) (s₀ : ℝ), s₀ ∈ interior c.times → s₀ ∈ Ioo a (-1 / 2) →
      ∃ ε : ℝ, 0 < ε ∧ Icc (s₀ - ε) (s₀ + ε) ⊆ c.times ∧ Icc (s₀ - ε) (s₀ + ε) ⊆ Ioo a (-1 / 2) ∧
        ∃ Ψ : Fin 2 → c.Carrier → ℝ → ℝ,
          (∀ l, ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Ψ l))
            (univ ×ˢ Ioo (s₀ - ε) (s₀ + ε))) ∧
          (∀ (s : ℝ) (hs : s ∈ c.times), s ∈ Ioo (s₀ - ε) (s₀ + ε) → ∀ l q,
            yinf l (c.toSpaceTime (q, ⟨s, hs⟩)) = Ψ l q s) ∧
          ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), ∃ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s),
            ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
              Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) ψ
                (fun l q => Ψ l q s)

variable (E) in
/-- **Child (H): the limit solves the heat equation of the chart** (Bamler III Theorem 15.50
(iii), `eq_y_infty_identities`: "`∂_t y∞ = Δ y∞`"). With the tie of (L), every `Ψ` jointly
smooth on `c.Carrier × (s₀ - ε, s₀ + ε)` and equal to `y∞ ∘ c` there, with
`[s₀ - ε, s₀ + ε]` inside the chart times and the window, has
`∂_s Ψ(q, s) = Δ_{g'_s} Ψ(·, s)(q)`.

*Route.* `Ψ` is the `C^∞_loc` limit of the reads `uᵢ(Tᵢ + s, Dg.map i (c(q, s)))` (the ties pin
it, as in (L)); `∂_s` of a read is `(∂_t uᵢ)(Dg.map) + duᵢ(∂_s Dg.map)`, with `∂_t uᵢ = Δ uᵢ`
(`CentredPastRows.heat`), `Dg.map^* g → g'` in `C^∞` (`Dg.joint_metric`) and `∂_s Dg.map → ∂_t`
(`Dg.time_vector`), so the reads' time derivatives converge to `Δ_{g'_s} Ψ` while converging to
`∂_s Ψ`. As `SliceLaplacianChartConvergenceStatement` with the time vector. Size: 250–400.

*Refute note.* True. For a general space-time coordinate family it is false (a family drifting
along a translation of flat rows has `∂_s` of the read `≠ Δ`); here `Ψ` is pinned to `y∞ ∘ c`,
and `y∞` is pinned by the ties to the genuine limit along the time-vector-convergent maps. Only
times in the window are claimed. -/
def CentredPastWindowLimitHeatStatement : Prop :=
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
    ∀ (a : ℝ) (κ : ℕ → ℕ), StrictMono κ → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
    (∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo a (-1 / 2) →
      CentredLimitPointTieAt C (fun n => κ (θ n)) (x.time : ℝ) (fun l => yinf l x) x) →
    ∀ (c : R.flow.RegularChart) (s₀ ε : ℝ), 0 < ε → Icc (s₀ - ε) (s₀ + ε) ⊆ c.times →
      Icc (s₀ - ε) (s₀ + ε) ⊆ Ioo a (-1 / 2) → ∀ Ψ : Fin 2 → c.Carrier → ℝ → ℝ,
      (∀ l, ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Ψ l))
        (univ ×ˢ Ioo (s₀ - ε) (s₀ + ε))) →
      (∀ (s : ℝ) (hs : s ∈ c.times), s ∈ Ioo (s₀ - ε) (s₀ + ε) → ∀ l q,
        yinf l (c.toSpaceTime (q, ⟨s, hs⟩)) = Ψ l q s) →
      ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), ∀ l q,
        HasDerivAt (fun σ => Ψ l q σ) (sliceLaplacian c.metric s (fun q' => Ψ l q' s) q) s

/-- **(W)'s pointwise half**: the tied limit along every further subsequence, without the
identities. -/
def CentredPastWindowPointwiseStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (a : ℝ) (κ : ℕ → ℕ), StrictMono κ → ∃ ξ : ℕ → ℕ, StrictMono ξ ∧
      ∃ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
        ∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart,
          (x.time : ℝ) ∈ Ioo a (-1 / 2) →
          CentredLimitPointTieAt C (fun n => κ (ξ (θ n))) (x.time : ℝ) (fun l => yinf l x) x

/-! ## Proved pieces -/

/-- **The pointwise half from (G) and (B).** The normalized coordinates are smooth heat
solutions on `[zᵢ - δᵢ⁻¹, zᵢ + 1]` (`poleShifted_linearAction_smooth_heat`), which contains the
row window `[zᵢ + 1/2 + a, zᵢ]` once `δᵢ⁻¹ ≥ -1/2 - a`. -/
theorem centredPastWindowPointwise_of_children
    (hG : LimitRowWindowTiedCompactnessStatement.{u} E 2)
    (hB : CentredPastWindowCoordBoundStatement.{u} E) :
    CentredPastWindowPointwiseStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a κ hκ
  by_cases ha : a < -1 / 2
  swap
  · refine ⟨id, strictMono_id, fun _ _ => 0, fun θ _ x _ hx => ?_⟩
    exact absurd (hx.1.trans hx.2) ha
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hδ : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h.tendsto, Eventually.of_forall h.pos⟩
  have hev : ∀ᶠ i in atTop, Icc ((z i).time + 1 / 2 + a) ((z i).time + 1 / 2 + -1 / 2) ⊆
      Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) := by
    filter_upwards [(tendsto_inv_nhdsGT_zero.comp hδ).eventually_ge_atTop (-(1 / 2) - a)]
      with i hi
    simp only [Function.comp_apply] at hi
    refine Icc_subset_Icc ?_ (by linarith)
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hsh := fun i => poleShifted_linearAction_smooth_heat (X i).data.S.base.metric
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) (y i) (B i) (z i).time (p i)
    (h.smooth i) (fun j t ht x => h.heat i j t ht x)
  have hsm : ∀ᶠ i in atTop, ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (centredPoleCoords B y (fun i => (z i).time) p i j))
      (Icc ((h.limitRow Y hent i).T + a) ((h.limitRow Y hent i).T + -1 / 2) ×ˢ univ) := by
    filter_upwards [hev] with i hi j
    exact ((hsh i).1 j).mono (prod_mono hi subset_rfl)
  have hheat : ∀ᶠ i in atTop, ∀ j, ∀ s ∈ Icc ((h.limitRow Y hent i).T + a)
      ((h.limitRow Y hent i).T + -1 / 2), ∀ x,
      HasDerivWithinAt (fun s => centredPoleCoords B y (fun i => (z i).time) p i j s x)
        (sliceLaplacian (h.limitRow Y hent i).S.base.metric s
          (centredPoleCoords B y (fun i => (z i).time) p i j s) x)
        (Icc ((h.limitRow Y hent i).T + a) ((h.limitRow Y hent i).T + -1 / 2)) s := by
    filter_upwards [hev] with i hi j s hs x
    exact ((hsh i).2 j s (hi hs) x).mono hi
  have hbd := hB hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
  obtain ⟨ξ, hξ, yinf, ht⟩ := hG Y (h.limitRow Y hent)
    (centredPoleCoords B y (fun i => (z i).time) p) htol φ R C hlim a (-1 / 2) ha
    (by norm_num) hsm hheat (fun x hx hxw => hbd x hx hxw.2) κ hκ
  exact ⟨ξ, hξ, yinf, ht⟩

/-- **Chart times `< 0` of the limit are interior** (`limitRowChartTimesNhd`): the
chart-boundary risk of (W) is void. -/
theorem limitRow_mem_interior_times [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (c : R.flow.RegularChart) {s : ℝ}
    (hs : s ∈ c.times) (hs0 : s < 0) (hne : Nonempty c.Carrier) : s ∈ interior c.times := by
  have h1 := limitRowChartTimesNhd (E := E) Y Z htol φ R C hZ c s hs hs0 hne
  have hRn : R.times ∈ 𝓝 s := by
    rw [hZ.2.1]
    exact Iic_mem_nhds hs0
  rw [nhdsWithin_eq_nhds.2 hRn] at h1
  exact mem_interior_iff_mem_nhds.2 h1

/-- **A chart of the limit through a time `< 0` has dimension `dim E`** (`limitRowStarDim`). -/
theorem limitRow_chart_dim_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (c : R.flow.RegularChart)
    (q : c.Carrier) {s : ℝ} (hs : s ∈ c.times) (hsi : s ∈ interior c.times) (hs0 : s < 0) :
    c.dim = Module.finrank ℝ E := by
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hZ (s - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  exact limitRowStarDim (E := E) Y Z htol φ R C hZ (s - 1) N hlt hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' c (q, ⟨s, hs⟩)
    (mem_limitRowStar_of_mem_regularPart htol hZ hS hS.ordConnected_times hIn
      hS.regularPartsCompatible' (regularChart_toSpaceTime_mem_regularPart c q hsi hs)
      ⟨by simp only [RegularChart.toSpaceTime_time]; linarith,
        by simp only [RegularChart.toSpaceTime_time]; exact hs0⟩)

/-! ## The assembly -/

/-- **(W) over (G), (B), (L) and (H).** -/
theorem centredPastWindowTiedLimit_of_children
    (hG : LimitRowWindowTiedCompactnessStatement.{u} E 2)
    (hB : CentredPastWindowCoordBoundStatement.{u} E)
    (hL : CentredPastWindowLocalLimitStatement.{u} E)
    (hH : CentredPastWindowLimitHeatStatement.{u} E) :
    CentredPastWindowTiedLimitStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a κ hκ
  obtain ⟨ξ, hξ, yinf, htie⟩ := centredPastWindowPointwise_of_children hG hB hdim A X e y w T₀
    L z p B δ D h Y hent φ R C hlim a κ hκ
  have htie' : ∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart,
      (x.time : ℝ) ∈ Ioo a (-1 / 2) →
      CentredLimitPointTieAt C (fun n => (κ ∘ ξ) (θ n)) (x.time : ℝ) (fun l => yinf l x) x :=
    htie
  have hloc := hL hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a (κ ∘ ξ) (hκ.comp hξ)
    yinf htie'
  have hht := hH hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a (κ ∘ ξ) (hκ.comp hξ)
    yinf htie'
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hP := centredLimitPastSplitting'_of_kernelFloor (E := E) centredBaseKernelFloor
  -- the identities on one nonempty chart slice of the window
  have key : ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
      s ∈ Ioo a (-1 / 2) → Nonempty c.Carrier →
      ((∀ (j l : Fin 2) (q : c.Carrier), (c.metric s).inner q
        (gradientFun (c.metric s) (fun q' => yinf j (c.toSpaceTime (q', ⟨s, hs⟩))) q)
        (gradientFun (c.metric s) (fun q' => yinf l (c.toSpaceTime (q', ⟨s, hs⟩))) q) =
          if j = l then 1 else 0) ∧
        (∀ (l : Fin 2) (q : c.Carrier),
          hessTensorAt (c.metric s) (fun q' => yinf l (c.toSpaceTime (q', ⟨s, hs⟩))) q = 0) ∧
        ∀ l : Fin 2, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
          (fun q' => yinf l (c.toSpaceTime (q', ⟨s, hs⟩)))) ∧
      (∀ (q : c.Carrier) (l : Fin 2), HasDerivAt (fun σ => c.chartValue (yinf l) σ q) 0 s) := by
    intro c s hs hsw hne
    have hs0 : s < 0 := by linarith [hsw.2]
    have hsi : s ∈ interior c.times := limitRow_mem_interior_times htol hlim c hs hs0 hne
    obtain ⟨q₀⟩ := hne
    have hcd : c.dim = 4 := (limitRow_chart_dim_eq htol hlim c q₀ hs hsi hs0).trans hdim
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
      ⟨by rw [finrank_euclideanSpace_fin, hcd]; norm_num⟩
    obtain ⟨ε, hε, hsub, hsubw, Ψ, hsm, hagree, hslice⟩ := hloc c s hsi hsw
    have hsε : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
    obtain ⟨Lc, ψ, hψ, hcl⟩ := hslice s hsε
    obtain ⟨hgr, hhe⟩ := ((hP hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c s hs hsw.2
      hcd).2 Lc).2 ψ hψ _ hcl
    have hfun : ∀ l, (fun q' => yinf l (c.toSpaceTime (q', ⟨s, hs⟩))) = fun q' => Ψ l q' s :=
      fun l => funext fun q' => hagree s hs hsε l q'
    refine ⟨⟨fun j l q => ?_, fun l q => ?_, fun l => ?_⟩, fun q l => ?_⟩
    · rw [hfun j, hfun l]
      exact hgr j l q
    · rw [hfun l]
      exact hhe l q
    · rw [hfun l]
      exact hcl.1 l
    · have hd := hht c s ε hε hsub hsubw Ψ hsm hagree s hsε l q
      have hlap : sliceLaplacian c.metric s (fun q' => Ψ l q' s) q = 0 :=
        laplacian_eq_zero_of_hessTensorAt_eq_zero (c.metric s) (hcl.1 l) q (hhe l q)
      rw [hlap] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hsε.1 hsε.2] with σ hσ
      rw [c.chartValue_of_mem _ (hsub (Ioo_subset_Icc_self hσ))]
      exact hagree σ _ hσ l q
  refine ⟨ξ, hξ, yinf, htie, ⟨?_, ?_, ?_⟩, fun l => ?_⟩
  · intro c s hs hsw
    by_cases hne : Nonempty c.Carrier
    · exact ⟨(key c s hs hsw hne).1.1, (key c s hs hsw hne).1.2.1⟩
    · exact ⟨fun _ _ q => (hne ⟨q⟩).elim, fun _ q => (hne ⟨q⟩).elim⟩
  · intro c s hsi hsw q l
    exact (key c s (interior_subset hsi) hsw ⟨q⟩).2 q l
  · intro c s hs hsw l
    by_cases hne : Nonempty c.Carrier
    · exact (key c s hs hsw hne).1.2.2 l
    · exact fun q => (hne ⟨q⟩).elim
  · -- continuity through the open embedding of a chart at an interior time
    rintro x ⟨⟨c, hcn, ⟨q, σ⟩, hq⟩, hxw⟩
    have hσ : (σ : ℝ) = x.time := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hq
    have hσw : (σ : ℝ) ∈ Ioo a (-1 / 2) := hσ ▸ hxw
    have hσi : (σ : ℝ) ∈ interior c.times := by
      rw [mem_interior_iff_mem_nhds, hσ]
      have hRn : ∀ t : ℝ, t < 0 → R.times ∈ 𝓝 t := fun t ht => by
        rw [hlim.2.1]
        exact Iic_mem_nhds ht
      rw [nhdsWithin_eq_nhds.2 (hRn _ (by linarith [hxw.2]))] at hcn
      exact hcn
    obtain ⟨ε, hε, -, -, Ψ, hsm, hagree, -⟩ := hloc c σ hσi hσw
    have hσε : (σ : ℝ) ∈ Ioo ((σ : ℝ) - ε) ((σ : ℝ) + ε) := ⟨by linarith, by linarith⟩
    have hΨc : ContinuousAt (Function.uncurry (Ψ l)) (q, (σ : ℝ)) :=
      ((hsm l).contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, hσε⟩)).continuousAt
    have hpr : Continuous fun r : c.Carrier × c.times => (r.1, (r.2 : ℝ)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have h1 : ContinuousAt (Function.uncurry (Ψ l) ∘
        fun r : c.Carrier × c.times => (r.1, (r.2 : ℝ))) (q, σ) :=
      hΨc.comp_of_eq hpr.continuousAt rfl
    have h2 : ContinuousAt (yinf l ∘ c.toSpaceTime) (q, σ) := by
      refine h1.congr ?_
      have hU : {r : c.Carrier × c.times | (r.2 : ℝ) ∈ Ioo ((σ : ℝ) - ε) ((σ : ℝ) + ε)} ∈
          𝓝 (q, σ) :=
        (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds hσε
      filter_upwards [hU] with r hr
      exact (hagree r.2 r.2.2 hr l r.1).symm
    have h3 := (c.isOpenEmbedding_toSpaceTime.continuousAt_iff).1 h2
    rw [hq] at h3
    exact h3.continuousWithinAt

/-- **(S1′) over the four window children.** -/
theorem centredPastTiedLimit'_of_windowChildren
    (hG : LimitRowWindowTiedCompactnessStatement.{u} E 2)
    (hB : CentredPastWindowCoordBoundStatement.{u} E)
    (hL : CentredPastWindowLocalLimitStatement.{u} E)
    (hH : CentredPastWindowLimitHeatStatement.{u} E) :
    CentredPastTiedLimitStatement'.{u} E :=
  centredPastTiedLimit'_of_window (centredPastWindowTiedLimit_of_children hG hB hL hH)

end RicciFlow.Bamler.Structure
