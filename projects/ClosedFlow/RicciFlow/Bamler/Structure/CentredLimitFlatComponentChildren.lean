/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitAdapterChildren
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged
import RicciFlow.Bamler.Structure.Thm1560KernelIdentityTranslationRoute

/-! # Children of the flat component and of the past Ricci flatness (`Lem_improve_rrm_10`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7095–7148). Units and pointing as in `CentredPastFlatLimitAdapterChildren.lean`: the
forward rows `CentredPastRows.limitRow` are pointed at `(pᵢ, zᵢ + 1/2)` (paper time `0`), so
shifted time `σ` is paper time divided by two; the centre `(pᵢ, zᵢ)` sits at `σ = -1/2`.

Two frozen children of that file are closed here over new children:

* `CentredLimitPastRicciFlatStatement` (`Thm_limit_from_static`, line 7136), by
  `centredLimitPastRicciFlat_of_children`;
* `CentredLimitFlatComponentStatement` (lines 7137–7146), by
  `centredLimitFlatComponent_of_children`.

## `Thm_limit_from_static`: the proved producer

The proved producer is `thm1560RicciFlat_of_localCharts_closed limitRowLocalChartsAlong_glue :
Thm1560RicciFlatStatement E` (Theorem 15.60 (1), hypothesis (B)). The assembly takes
`Thm1560RicciFlatStatement E` as a binder; `centredLimitPastRicciFlat_of_children_closed`
discharges it with the producer, whose closure contains proved Nash-transfer theorems. The
Setting comes from the proved `IsLimitRowSlabLimit.exists_setting_restrict`, and (A) ⇒ (B) from
`thm1560RicciEnergyVanishes_of_static`. The producer is stated for rows *pointed at the static
point*. The forward rows are pointed half a unit later, and their staticity is only before the
centre. So, as in the paper (line 7123, `SYNChangeBaseConv`), the producer is applied to the
*base rows* `CentredPastRows.baseRow`, the same rows pointed at `(pᵢ, zᵢ)` with tolerance `δᵢ`.
The result is moved back to the forward limit by the base-change child.

* `CentredBaseEntropyStatement`: `𝒩_{pᵢ,zᵢ}(1) ≥ -A` for the regular-slab kernel.
* `CentredBaseRowStaticStatement`: the base rows are scale-normalized `(δᵢ, 1)`-static.
* `CentredLimitBaseChangeRicciStatement` (bridge): Ricci flatness of a base-row limit moves to
  the forward limit before shifted time `-1/2`.

The assembly also uses the sibling children `LimitRowSubseqSlabLimitStatement` (compactness for
the base rows) and `CentredLimitCentreClaimStatement` (the Claim, the input of
`SYNChangeBaseConv`). The scale is `r = 1` throughout. Scale-normalized staticity at `r = 1` is
turned into the literal one only through the proved `isScaleNormalizedAlmostStatic_one_iff`.

## The flat component

* `CentredLimitFiberSurvivalStatement` (7a, lines 7127–7142): the coordinate limit near `x∞`,
  tied to the rows, and the fiber floor in the limit, giving `Σ⁰∞` complete and surviving.
* `CentredLimitFlatProductComponentStatement` (7b, lines 7131 and 7143–7144): Prop 16.1 enters
  here, as the named binder `EpsRegCodimTwoDomainStatement E`. It gives the product, and the
  component through the worldline is a complete constant flat `ℝ⁴/Γ`.

No child takes `CentredPastRadiusFloorStatement`, `CentredPastWindowCurvatureBoundStatement`,
`CentredPastEnlarged*`, `CentredPastCurvatureDecayStatement` or a radius floor on the rows' past
balls as a hypothesis. No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`,
`hBoot`, a Nash transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, or an all-`φ`/all-`Δ` hypothesis either.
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

/-! ## The base rows, pointed at the static point `(pᵢ, zᵢ)` -/

/-- The normalized splitting coordinates `B (y - y(q, t))` of a row, read at time `t`. -/
def centredSplitCoord {M : Type*} (B : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ → M → ℝ)
    (t : ℝ) (q : M) (a : Fin 2) (x : M) : ℝ :=
  splittingLinearAction B (poleShiftedCoordinates y t q) a t x

namespace CentredPastRows

variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}

theorem base_lt (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) :
    splittingStart (z i).time (δ i) 1 < (z i).time := by
  linarith [h.start_add i]

theorem base_slab (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) :
    Icc (splittingStart (z i).time (δ i) 1) (z i).time ⊆ (X i).domain.regular :=
  (Icc_subset_Icc le_rfl (by linarith)).trans (h.regular i)

variable [NeZero (Module.finrank ℝ E)]

/-- The row with its genuine kernel on the regular slab `[zᵢ - δᵢ⁻¹, zᵢ]`, pole time `zᵢ`. -/
def basePole (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) :
    ClosedUnitRicciSource.{u} E :=
  (X i).atRegularPole (splittingStart (z i).time (δ i) 1) (z i).time (h.base_lt i)
    (h.base_slab i)

theorem basePole_slab (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) :
    (h.basePole i).HasRegularKernelSlab :=
  ⟨h.base_lt i, h.base_slab i⟩

/-- The entropy bound `𝒩_{pᵢ, zᵢ}(1) ≥ -Y` at the static point, for the regular-slab kernel. -/
abbrev BaseEntropy (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) : Prop :=
  ∀ i, -Y ≤ pointedNashEntropy (X i).data.S.base.metric (h.basePole i).kernel
    ((z i).time - 1) (z i).time (p i)

/-- **The base rows**, i.e. the centred rows as limit rows pointed at the static point
`(pᵢ, zᵢ)` (paper time `-1`, line 7123), on `[zᵢ - δᵢ⁻¹, zᵢ]`, with tolerance `δᵢ`. -/
@[reducible] def baseRow (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.BaseEntropy Y) (i : ℕ) : LimitRow.{u} E Y where
  M := (X i).data.M
  D := RealTimeInterval.closed (splittingStart (z i).time (δ i) 1) (z i).time
    (h.base_lt i).le
  S := (X i).data.S.timeRestrict _
  interval := ordConnected_Icc
  regular := interior_Icc.subset
  flow := (h.basePole i).isRicciFlowOn_kernelSlab (h.basePole_slab i)
  K := (h.basePole i).kernel
  kernel := (h.basePole i).isEvolvingHeatKernelOn_kernelSlab (h.basePole_slab i)
  p := p i
  T := (z i).time
  tolerance := δ i
  tolerance_mem := ⟨h.pos i, by linarith [h.le i]⟩
  window := subset_rfl
  entropy := hent i

theorem baseRow_tolerance_tendsto (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.BaseEntropy Y) :
    Tendsto (fun i => (h.baseRow Y hent i).tolerance) atTop (𝓝 0) :=
  h.tendsto

end CentredPastRows

/-! ## Children of `CentredLimitPastRicciFlatStatement` -/

/-- **Child T2a: the entropy bound at the static point.** The regular-slab kernel at
`(pᵢ, zᵢ)` has `𝒩_{pᵢ, zᵢ}(1) ≥ -A` (Bamler III line 7123 uses the base rows; Bamler I
Proposition 5.2).

*Why true (route).* The row binder gives `𝒩_{pᵢ,zᵢ}(δᵢ⁻¹) ≥ -A` (`CentredPastRows.entropy`,
since `zᵢ - (zᵢ - δᵢ⁻¹) = δᵢ⁻¹`). The pointed Nash entropy is non-increasing in the scale
`τ` (Bamler I Prop 5.2(1)), and `1 ≤ 100 ≤ δᵢ⁻¹`. The regular-slab kernel agrees with the
supplied one on `[zᵢ - δᵢ⁻¹, zᵢ]` (`ClosedUnitRicciSource.atRegularPole_conjugateKernelMeasure_eq`,
with `kernelStart ≤ zᵢ - δᵢ⁻¹`, `zᵢ ≤ time`). Size: 80–200, depending on whether
`τ`-monotonicity is already a named lemma.

*Refute verdict (adversarial).* Not vacuous (static flat rows). Junk values: every time used lies
in `[zᵢ - δᵢ⁻¹, zᵢ]`, inside the regular binder `h.regular`; the conclusion reads the genuine
regular-slab kernel. Uniformity: the constant is the row binder `A`, with no loss. Quantifiers:
pointwise in `i`, no subsequence. -/
def CentredBaseEntropyStatement (E : Type uE) [NormedAddCommGroup E]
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
    (h : CentredPastRows A X e y w T₀ L z p B δ D), h.BaseEntropy A

/-- **Child T2b: the base rows are `(δᵢ, 1)`-static**, scale-normalized at `r = 1`, for the
regular-slab kernel and the time-restricted solution (Bamler III line 7136, hypothesis (A) of
`Thm_limit_from_static` at the static point).

*Why true (route).* This is the row binder `CentredPastRows.static`, i.e.
`IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel zᵢ δᵢ 1 pᵢ`, transported field by
field. `time_domain`: `[zᵢ - δᵢ⁻¹, zᵢ]` is the slab carrier. The metric of `timeRestrict` is the
original metric. The kernel measures at pole `zᵢ` and times in `[zᵢ - δᵢ⁻¹, zᵢ)` agree
(`atRegularPole_conjugateKernelMeasure_eq`), so `ricci_energy` and `scalar_upper` agree.
`scalar_lower` is pointwise in the metric. Size: 80–150.

*Refute verdict (adversarial).* Not vacuous. Scale: `r = 1` on both sides. No literal
`IsAlmostStatic` at `r ≠ 1` is used. Junk values: the band `[zᵢ - δᵢ⁻¹, zᵢ - δᵢ]` lies inside the
slab, so the transported kernel is genuine there. The pole value at `t = zᵢ` is never
integrated. Quantifiers: pointwise in `i`. `Y`, `hent` do not enter the data read. -/
def CentredBaseRowStaticStatement (E : Type uE) [NormedAddCommGroup E]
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
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.BaseEntropy Y) (i : ℕ),
    IsScaleNormalizedAlmostStatic (h.baseRow Y hent i).S (h.baseRow Y hent i).K
      (h.baseRow Y hent i).T (h.baseRow Y hent i).tolerance 1 (h.baseRow Y hent i).p

/-- **Child T2c (bridge): base change of Ricci flatness** (Bamler III lines 7123–7124 and 7136,
`SYNChangeBaseConv`; Bamler II Theorem 9.31). Take an `𝔽`-limit `(φ, R, C)` of the forward rows,
the Claim's convergence `(pᵢ, zᵢ) → c₀(q₀, -1/2)` along `κ`, and an `𝔽`-limit
`((φ ∘ κ) ∘ κ', R', C')` of the base rows. If every regular-part chart point of `R'` at negative
time is Ricci flat, then every chart slice of `R` before shifted time `-1/2` is Ricci flat.

*Why true (route).* By `SYNChangeBaseConv` with `(pᵢ, zᵢ) → x∞ = c₀(q₀, -1/2) ∈ ℛ`, the forward
rows pointed at `(pᵢ, zᵢ)` converge within `C` to `(𝒳_{< -1/2}, ν_{x∞})`. By uniqueness of
`𝔽`-limits (Bamler II), `R'` is isometric, with time shift `-1/2`, to that
restriction, and the isometry is defined on the full-support flows. The regular part is
intrinsic (Theorem 9.31), so the isometry carries regular charts to regular charts, with metrics
pulled back. A chart point of `R` at an open chart time `s < -1/2` goes to a regular point of
`R'` at time `s + 1/2 < 0`, where `Ric = 0`. At a closed end of `c.times` below `-1/2`, Ricci
flatness follows by continuity of the chart's smooth flow. Size: beyond 400. There is no
base-change (`SYNChangeBaseConv`) infrastructure in the repository (grep `ChangeBase`: only
docstrings). Next split, at the same binders: (i) the base-change isometry `R' ≅ R_{< -1/2}` on
regular parts; (ii) Ricci transport through it, plus the closed-end continuity.

*Refute verdict (adversarial).* Not vacuous: on static flat rows, every limit is flat. Junk
values: the hypothesis on `R'` is only read at regular-part chart points at negative times
(where Theorem 15.60 applies), not at closed chart ends. Subsequence: `R'` is a limit along a
further subsequence `(φ ∘ κ) ∘ κ'` of the Claim's subsequence, as base change requires. The
conclusion concerns `R` only, so it is independent of the choice. Quantifier order: for every
chart and slice of `R`; `R'` and `κ'` are given before. -/
def CentredLimitBaseChangeRicciStatement (E : Type uE) [NormedAddCommGroup E]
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
    (Y' : ℝ) (hent' : h.BaseEntropy Y')
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (R' : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C' : MetricFlow.Correspondence.{u, u}
        (fun o => (limitRowFamily (h.baseRow Y' hent') ((φ ∘ κ) ∘ κ') R' o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.baseRow Y' hent') ((φ ∘ κ) ∘ κ') R' C' →
    (∀ (c' : R'.flow.RegularChart) (s' : ℝ) (hs' : s' ∈ c'.times) (q' : c'.Carrier), s' < 0 →
      c'.toSpaceTime (q', ⟨s', hs'⟩) ∈ R'.flow.regularPart →
      metricRicciAt (c'.metric s') q' = 0) →
    ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 →
      ∀ q, metricRicciAt (c.metric s) q = 0

/-! ## Children of `CentredLimitFlatComponentStatement` -/

/-- **Child 7a: `Σ⁰∞` complete and surviving, with the coordinate limit** (Bamler III lines
7127–7142). Take an `𝔽`-limit of the forward rows and the Claim's data. Along a further
subsequence `κ ∘ κ'` there are the following:

* a regular chart `c` of dimension `4` with `-1/2` an interior chart time, through
  `x∞ = c₀(q₀, -1/2)`;
* two smooth functions `y∞` on `c` with orthonormal gradients and vanishing Hessians at the
  slice `-1/2`, and `y∞(x∞) = 0`;
* a tie: `y∞` is the pointwise limit at row time `zᵢ` of the normalized splitting coordinates
  `Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))`, along every row sequence converging to a slice point;
* completeness of the fiber: the level set `{y∞ = 0}` meets every closed slice ball about `q` in
  a compact set;
* survival: the worldline of every fiber point reaches every shifted time in `(-3/4, -1/4)`
  (paper `(-3/2, -1/2)`) inside one regular chart.

*Why true (route).* `Lem_splitting_map_HE_control_beyond` and `Lem_conv_P_star` (lines
7127–7129) give `C^∞_loc` convergence `yᵢ → y∞` on `ℛ`, and so the tie. By
`Thm_limit_from_strong_splitting` the identities hold. `Σ∞ = y∞⁻¹(0) ∩ ℛ_{-1/2}` contains `x∞`
and is totally geodesic (line 7140). By the implicit function theorem its points are limits of
points of the fibers `Σᵢ` (line 7141). The fiber floor `IntrinsicFiberFloorAt … Dᵢ`, `Dᵢ → ∞`,
passes to the limit, so `r̃ ≥ 1/2` on `Σ⁰∞`, which is complete and survives
(`SYNChangeBaseConv`, line 7142). The uniform floor gives a product tube `Σ⁰∞ × B²_ρ` over a
short time interval around `-1/2`, realized as a regular chart (`UnscathedChartRealizationK`).
In it `{y∞ = 0} = Σ⁰∞`. The fiber floor is used only in its source form (a regular value of the
pair `(y⃗, t)`). The over-strong `firstRegular` clause (`source-corrections/
the project notes`) is a row binder and is not needed. Size: beyond
400. Next split: (i) the coordinate chart with the tie near `x∞` (`Lem_conv_P_star`, ≤ 400);
(ii) the fiber floor in the limit and the tube chart (lines 7140–7142).

*Refute verdict (adversarial).* Not vacuous: on flat `ℝ⁴` rows with `y` linear, `Σ⁰∞ = ℝ²`.
Junk values: the tie reads the row coordinates only at row time `zᵢ`, inside the regular
splitting window, at row points converging to genuine regular chart points (`-1/2` interior).
Completeness is stated inside the chart. The chart is chosen by the producer, so a thin tube
around `Σ⁰∞` (whose level set is exactly `Σ⁰∞`) witnesses it, and no other component of `Σ∞` is
claimed complete. Subsequence: `κ'` comes after the Claim's `κ`, and every later use is along
`κ ∘ κ'`. Survival is pointwise along `Σ⁰∞` (open window, closed sub-intervals `uIcc t (-1/2)`
inside one chart each). No uniform tube over the whole window is claimed. Prop 16.1 is not
used. -/
def CentredLimitFiberSurvivalStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin 2 → c.Carrier → ℝ),
      c.dim = 4 ∧ (-1 / 2 : ℝ) ∈ interior c.times ∧
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) ∧
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) ∧
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) ∧
      (∀ a, yinf a q = 0) ∧
      (∀ (q' : c.Carrier) (xs : ∀ n, (X (φ (κ (κ' n)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun n => centredSplitCoord (B (φ (κ (κ' n)))) (y (φ (κ (κ' n))))
          (z (φ (κ (κ' n)))).time (p (φ (κ (κ' n)))) a (xs n)) atTop (𝓝 (yinf a q'))) ∧
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) ∧
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩))

/-- **Child 7b: the product and the complete flat component** (Bamler III line 7131 and lines
7143–7144). Prop 16.1 enters here, as the named binder `EpsRegCodimTwoDomainStatement E`. The
input is child 7a's data: the coordinate chart `c` with the tie to the rows, the complete
fiber `{y∞ = 0}` and its survival. Together with flatness of every dimension-`4` chart slice
before `-1/2`, it gives a regular chart of dimension `4` over `(-3/4, -1/2)` with a constant
metric whose slice balls are relatively compact, containing the worldline point `c₀(q₀, -5/8)`.
This is the conclusion of `CentredLimitFlatComponentStatement`.

*Why true (route).* `Thm_limit_from_strong_splitting` and Prop 16.1 give
`ℛ_{(-∞,-1/2)} ≅ ℛ' × ℝ²`, with `y∞` (identified with the tied chart coordinates by the tie) the
projection (line 7131). The flow-out of `Σ⁰∞` corresponds to `ℛ'⁰_t × {0}`, `ℛ'⁰` a component
of `ℛ'_{(-3/4,-1/2)}`. Since `Rm ≡ 0` (the flatness binder), `∂_t g = -2 Ric = 0`, so `ℛ'⁰` is a
constant flow on a complete flat surface, complete by 7a (lines 7143–7144). The component
through the worldline of `x∞` is the constant flow on the complete flat `(Σ⁰∞ × ℝ²) = ℝ⁴/Γ`.
It is a regular chart whose slice balls are relatively compact. The worldline point
`c₀(q₀, -5/8)` lies in it, since `x∞` survives on `(-3/4, -1/4)` (7a) and `-5/8` lies there.
Size: beyond 400. Next split: (i) completeness of the `∇y∞`-translations in `ℛ_{(-∞,-1/2)}`
(Prop 16.1 with `Thm_limit_from_strong_splitting`, line 7131); (ii) the component assembly
(complete flat fiber × ℝ², constant metric, lines 7143–7144).

*Refute verdict (adversarial).* Not vacuous (flat `ℝ⁴` rows). Every binder of the frozen target
is kept, so the child is true whenever the target is. The added hypotheses are 7a's output,
which this route consumes. The tie makes the chart coordinates the limit of the rows' splitting
maps; without it, a chart pair spanning the wrong plane would not feed Prop 16.1. Junk values:
only chart data at shifted times in `(-3/4, -1/2)` and the slice `-1/2` are read. The flatness
binder covers only slices `< -1/2`; the slice `-1/2` enters only through 7a's identities. No
future-side flatness is claimed. Quantifier order: the chart in the conclusion depends on the
limit and on 7a's data, not on `i`. -/
def CentredLimitFlatProductComponentStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = 4 →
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
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin 2 → c.Carrier → ℝ),
      c.dim = 4 → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ n, (X (φ (κ (κ' n)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun n => centredSplitCoord (B (φ (κ (κ' n)))) (y (φ (κ (κ' n))))
          (z (φ (κ (κ' n)))).time (p (φ (κ (κ' n)))) a (xs n)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∃ (c : R.flow.RegularChart) (q : c.Carrier) (hq : (-5 / 8 : ℝ) ∈ c.times)
      (hq' : (-5 / 8 : ℝ) ∈ c₀.times), c.dim = 4 ∧ Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c.times ∧
      (∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ s' ∈ Ioo (-3 / 4 : ℝ) (-1 / 2),
        c.metric s = c.metric s') ∧
      (∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ (q' : c.Carrier) (r : ℝ),
        IsCompact (closure (riemannianBallOf (c.metric s) q' r))) ∧
      c.toSpaceTime (q, ⟨-5 / 8, hq⟩) = c₀.toSpaceTime (q₀, ⟨-5 / 8, hq'⟩)

/-! ## The assemblies -/

/-- **`CentredLimitPastRicciFlatStatement` over the children and Theorem 15.60 (1).**
The Claim gives `κ₁` and `x∞`. Compactness gives a limit `R'` of the base rows along
`(φ ∘ κ₁) ∘ κ₂`. The base rows are static (T2b, scale-normalized at `r = 1`, converted by
`isScaleNormalizedAlmostStatic_one_iff`), so their Ricci energy vanishes. Theorem 15.60 (1)
(`hRic`), with the proved Setting `IsLimitRowSlabLimit.exists_setting_restrict`, makes `R'`
Ricci flat at regular chart points of negative time. The bridge T2c moves this to `R`. The
working assumption binder is not needed. `hRic` is a binder here so that the closure of this
assembly stays free of the producer's dependencies; `centredLimitPastRicciFlat_of_children_closed`
discharges it with the proved producer. -/
theorem centredLimitPastRicciFlat_of_children
    (hRic : Thm1560RicciFlatStatement.{u} E)
    (hcpt : LimitRowSubseqSlabLimitStatement.{u} E)
    (hclaim : CentredLimitCentreClaimStatement.{u} E)
    (hbent : CentredBaseEntropyStatement.{u} E)
    (hbstat : CentredBaseRowStaticStatement.{u} E)
    (hbase : CentredLimitBaseChangeRicciStatement.{u} E) :
    CentredLimitPastRicciFlatStatement.{u} E := by
  intro _ hdim _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim c s hs hs'
  obtain ⟨κ₁, hκ₁, c₀, q₀, hq₀, -, -, hconv⟩ :=
    hclaim hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
  have hent' : h.BaseEntropy A := hbent hdim A X e y w T₀ L z p B δ D h
  have htol' := h.baseRow_tolerance_tendsto A hent'
  obtain ⟨κ₂, hκ₂, R', C', hlim'⟩ :=
    hcpt A (h.baseRow A hent') htol' (φ ∘ κ₁) (hlim.1.comp hκ₁)
  have hB : Thm1560RicciEnergyVanishes (h.baseRow A hent') :=
    thm1560RicciEnergyVanishes_of_static htol' fun i =>
      (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).1
        (hbstat hdim A X e y w T₀ L z p B δ D h A hent' i)
  refine hbase hdim A X e y w T₀ L z p B δ D h Y hent A hent' φ R C hlim κ₁ hκ₁ c₀ q₀ hq₀
    hconv κ₂ hκ₂ R' C' hlim' ?_ c s hs hs'
  intro c' s' hs'' q' hneg hreg
  obtain ⟨N, hN⟩ := hlim'.exists_setting_restrict htol' (s' - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  exact hRic A (h.baseRow A hent') htol' hB ((φ ∘ κ₁) ∘ κ₂) R' C' hlim' (s' - 1) N hlt hS
    c' s' hs'' q' ⟨hreg, (show s' - 1 < s' by linarith), (show s' < 0 from hneg)⟩

/-- **`CentredLimitPastRicciFlatStatement` over the children, with Theorem 15.60 (1)
discharged** by the proved producer
`thm1560RicciFlat_of_localCharts_closed limitRowLocalChartsAlong_glue`. That producer's
transitive closure contains proved Nash-transfer results
(`limitRowWindowNashTransferAt_of_smallScale`) and private helpers of `NoncollapsedRFLimitTdrrm*`
files, as theorems, not binders. -/
theorem centredLimitPastRicciFlat_of_children_closed
    (hcpt : LimitRowSubseqSlabLimitStatement.{u} E)
    (hclaim : CentredLimitCentreClaimStatement.{u} E)
    (hbent : CentredBaseEntropyStatement.{u} E)
    (hbstat : CentredBaseRowStaticStatement.{u} E)
    (hbase : CentredLimitBaseChangeRicciStatement.{u} E) :
    CentredLimitPastRicciFlatStatement.{u} E :=
  centredLimitPastRicciFlat_of_children
    (thm1560RicciFlat_of_localCharts_closed limitRowLocalChartsAlong_glue) hcpt hclaim hbent
    hbstat hbase

/-- **`CentredLimitFlatComponentStatement` over children 7a and 7b.** Child 7a's data are
obtained once and passed to child 7b. Prop 16.1 enters only through the target's binder,
passed to 7b. -/
theorem centredLimitFlatComponent_of_children
    (hfib : CentredLimitFiberSurvivalStatement.{u} E)
    (hprod : CentredLimitFlatProductComponentStatement.{u} E) :
    CentredLimitFlatComponentStatement.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv
  obtain ⟨κ', hκ', c, q, hq, yinf, hcd, hint, hx, hsm, hid, hzero, htie, hcpl, hsurv⟩ :=
    hfib hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  exact hprod hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d
    hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hcpl hsurv

end RicciFlow.Bamler.Structure
