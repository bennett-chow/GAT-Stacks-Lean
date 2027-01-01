/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialBandTransportProof

/-! # b1-i′: the row floor of the slab radius along approximants of regular band points

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the Claim `eq_tdrrm_q_bound`
(l.5803–5838, the floor at row approximants of `x'∞ ∈ ℛ`, l.5806–5835),
`Prop_extending_splitting_maps_almost_radial` (l.4198) and `Aspt_working_ass` (l.4581) at
`Δ = 2`. Source note: the project notes
`the project notes`, §2a, step 1. Route: the local
pattern of `CodimTwoTdrrmQBoundLocal.lean` (`codimTwoTdrrmRowRadiusLocal_of_splitSmall`).

**Why a primed node.** The frozen b1-i (`WeakBckwdsDevRowRadialRadiusFloorStatement`) asks for
the floor at *every* row point of the radial band, eventually uniformly in the row. The source
Claim speaks only of row approximants of regular limit points. b1-i′
(`WeakBckwdsDevRowRadialRadiusFloorStatement'`, frozen here, add-only) asks exactly that: one
constant `c(q₀, G, t₂) > 0` such that along every family of row points converging within `C`
to a regular `z` with `t(z) ∈ (-3, t₂]`, and lying in the band `(q₀, G)` eventually, the slab
radii are eventually `≥ c`. The constant is uniform; only the index from which the bound holds
depends on the family. This is the quantifier order `∃ c₀, ∀ z, ∀ᶠ i` of
`CodimTwoTdrrmRowRadiusLocalStatementGen`.

**Proved here.**

* `weakBckwdsDevRowRadialRadiusFloor'_of_unprimed`: b1-i implies b1-i′ (so b1-i′ is weaker).
* `weakBckwdsDevSliceRadiusFloorPosQ_of_children'`: b1
  (`WeakBckwdsDevSliceRadiusFloorPosQStatement`) over b1-i′ and the unchanged family transfer
  b1-ii (`Thm1560SlabRadiusFamilyFloorStatement`). b1 reads its row child only along the band
  family of each `z`, with a constant independent of `z`, which b1-i′ supplies.
* `weakBckwdsDevRowRadialRadiusFloor'_of_children`: b1-i′ over two children at the
  approximants, `WeakBckwdsDevRowRadialStaticStatement'` and
  `WeakBckwdsDevRowRadialSplitSmallStatement'`. The entropy floor is the proved
  `weakBckwdsDevRowRadialEntropyFloor`. The floor comes from `workingAssumptionTwo`,
  alternative (ii), at the re-pointed source.
* Each child is implied by its all-band-point sibling (`..._of_unprimed`).

A per-compact-set form with a constant depending on the compact set would *not* give b1. b1
asks for one `ρ` on the whole band of `ℛ` at times `(-3, t₂]`, and that set is not known to be
relatively compact in `ℛ`. No finite subcover is used: every compact-set form follows from
b1-i′, because the constant is uniform.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, `SurvivalFloorExit*`, `CodimTwoWorldlineEndpointRadiusFloor*`, the
static-limit times clause nor a radial mass statement is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The band along a family -/

/-- **A family in the radial band `(q₀, G)`**: eventually the row radial value at `(p m, s m)`
is `≥ q₀` and the row kernel potential is `≤ G`. This is the last clause of
`WeakBckwdsDevRadialBand`. -/
def LimitRowBandAlong [NeZero (Module.finrank ℝ E)] {Y : ℝ} {k : ℕ}
    (Z : ℕ → LimitRow.{u} E Y) (φ κ : ℕ → ℕ) (yr : ∀ j, Fin k → ℝ → (Z j).M → ℝ)
    (s : ℕ → ℝ) (p : ∀ m, (Z (φ (κ m))).M) (q₀ G : ℝ) : Prop :=
  ∀ᶠ m in atTop,
    q₀ ≤ (Z (φ (κ m))).radial (yr (φ (κ m))) ((Z (φ (κ m))).T + s m) (p m) ∧
    kernelPotential (Z (φ (κ m))).S.base.metric (Z (φ (κ m))).K ((Z (φ (κ m))).T + s m)
      (Z (φ (κ m))).T (Z (φ (κ m))).p (p m) ≤ G

/-- **A band family of a point at time `≤ t₂` is eventually in the row band at `t₂/2`.** -/
theorem eventually_weakBckwdsDevRowBand_of_family [NeZero (Module.finrank ℝ E)] {n : ℕ}
    {Y : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))}
    {q₀ G t₂ : ℝ} (hq₀ : 0 < q₀) (ht₂ : t₂ < 0) {z : R.flow.SpaceTime}
    (hzt : (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂) {κ : ℕ → ℕ} {s : ℕ → ℝ}
    {p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M}
    (hconv : LimitRowPointsConvergeWithin C κ s p z)
    (hband : LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) φ κ
      (fun j => y (L.subsequence (ξ j))) s p q₀ G) :
    ∀ᶠ m in atTop, WeakBckwdsDevRowBand h L hξ hD q₀ G (t₂ / 2) (φ (κ m)) (p m) (s m) := by
  have hs : Tendsto s atTop (𝓝 (z.time : ℝ)) := hconv.tendsto_time
  have hlo : ∀ᶠ m in atTop, -4 < s m := hs.eventually (lt_mem_nhds (by linarith [hzt.1]))
  have hhi : ∀ᶠ m in atTop, s m < t₂ / 2 := hs.eventually (gt_mem_nhds (by linarith [hzt.2]))
  filter_upwards [hband, hlo, hhi] with m h1 h2 h3
  exact ⟨⟨h2.le, h3.le⟩, by linarith [h1.1], by linarith [h1.2]⟩

/-! ## The frozen node -/

variable (E) in
/-- **b1-i′: the row floor of the slab radius along approximants of regular band points**
(Bamler III, Claim `eq_tdrrm_q_bound`, l.5803–5838: the curvature floor at row approximants of
`x'∞ ∈ ℛ`, l.5806–5835; `Prop_extending_splitting_maps_almost_radial`; `Aspt_working_ass` at
`Δ = 2`). For rows satisfying (i)–(v), an `𝔽`-limit of the slab rows with its window `Setting`,
and every `q₀ > 0`, `G` and `t₂ < 0`, there is `c > 0` such that: for every regular `z` with
`t(z) ∈ (-3, t₂]` and every family of row points `(p m, s m)` converging within `C` to `z`
that lies in the radial band `(q₀, G)` eventually, the slab radii are eventually `≥ c`.

*Why true (route).* The QBoundLocal pattern (`codimTwoTdrrmRowRadiusLocal_of_splitSmall`)
at `Δ = 2`. Eventually the family points are row band points at slab times in `[-4, t₂/2]`.
There `Prop_extending` at the pole `(pⱼ, Tⱼ)` at pole scale `1`, tolerance
`η' = min(η, -t₂/4)`, makes them strongly `(n - 1, η, r)`-split with `r` from `(q₀, G, t₂, Y)`.
The time cap `Tⱼ + s ≤ Tⱼ - η'` holds since `s ≤ t₂/2`. They are `(η, r)`-static, with entropy
`≥ -Y'`. Then `workingAssumptionTwo`, alternative (ii), at the re-pointed source gives
`r_Rm ≥ η r`. The slab radius dominates `r_Rm`. The family may use the regularity of the
limit near `z` (Bamler II Theorem 9.31). That regularity enters only the index from which
the bound holds, not `c`.

*Refute verdict.* Survives. It is not vacuous: on static flat rows `ℝⁿ` (flat tori of growing
size, `y` the first `n - 2` coordinates), every regular `z` off the axis has band families,
and the slab radius is `∞`. On static flat cone rows of angle `< 2π` it is `≈ √q ≥ √q₀`.
`q₀ > 0` is needed (the axis), the bound `G` is needed (points far from the pole), and
`t₂ < 0` is needed (the time cap of `Prop_extending` at pole scale `1` degenerates as
`t₂ → 0`). It is implied by b1-i (`weakBckwdsDevRowRadialRadiusFloor'_of_unprimed`). -/
def WeakBckwdsDevRowRadialRadiusFloorStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∃ c : ℝ, 0 < c ∧ ∀ z : R.flow.SpaceTime, z ∈ R.flow.regularPart →
    (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂ →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin C κ s p z →
      LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) φ κ
        (fun j => y (L.subsequence (ξ j))) s p q₀ G →
      ∀ᶠ m in atTop, ENNReal.ofReal c ≤
        selbrSlabRadius (weakBckwdsDevSlabRows h L hξ hD) R (φ (κ m)) (p m) (s m)

/-- **b1-i implies b1-i′.** Apply b1-i at `(q₀, G, t₂/2)`; a band family of `z` is eventually
in the row band at `t₂/2`. -/
theorem weakBckwdsDevRowRadialRadiusFloor'_of_unprimed
    (hrow : WeakBckwdsDevRowRadialRadiusFloorStatement.{u} E) :
    WeakBckwdsDevRowRadialRadiusFloorStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS q₀ G t₂ hq₀ ht₂
  obtain ⟨c, hc, hev⟩ :=
    hrow n hn hn2 Y X D ε y U ψ h t L ξ hξ hD R q₀ G (t₂ / 2) hq₀ (by linarith)
  refine ⟨c, hc, fun z _ hzt κ s p hκ hconv hband => ?_⟩
  filter_upwards [(hlim.1.comp hκ).tendsto_atTop.eventually hev,
    eventually_weakBckwdsDevRowBand_of_family h L hξ hD hq₀ ht₂ hzt hconv hband] with m h1 h2
  exact h1 (p m) (s m) h2.1 h2.2.1 h2.2.2

/-! ## b1 over b1-i′ and b1-ii -/

/-- **b1 over b1-i′ and the family transfer b1-ii.** The band family of `z` gives slab radii
`≥ c` by b1-i′, and the family transfer on the window `(-3, 0)` gives `r̃(z) ≥ c/2`. The
constant `c` of b1-i′ does not depend on `z`, which is what b1 asks. -/
theorem weakBckwdsDevSliceRadiusFloorPosQ_of_children'
    (hrow : WeakBckwdsDevRowRadialRadiusFloorStatement'.{u} E)
    (htr : Thm1560SlabRadiusFamilyFloorStatement.{u} E) :
    WeakBckwdsDevSliceRadiusFloorPosQStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hZ M hshift hS κ Rad hRad q₀ G t₂ hq₀ ht₂
  obtain ⟨c, hc, hev⟩ :=
    hrow n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hZ M hshift hS q₀ G t₂ hq₀ ht₂
  refine ⟨c / 2, half_pos hc, ?_⟩
  intro z hz hzt hband
  obtain ⟨κb, s, p, hκb, hconv, hbev⟩ := hband
  exact htr Y _ ((h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD)
    φ R C hZ κ Rad hRad (-3) M hshift hS κb hκb s p z hz ⟨hzt.1, by linarith [hzt.2]⟩ hconv c hc
    (hev z hz hzt κb s p hκb hconv hbev)

/-! ## The split of b1-i′ along the local pattern -/

variable (E) in
/-- **Child (St′): staticity along approximants of regular band points** (Bamler III, the
staticity input of the Claim `eq_tdrrm_q_bound`, l.5812, and `Cl_eps_static`, l.5900). In the
situation of b1-i′, for every `η ∈ (0, 1)` and `r ∈ (0, 1]`, along every band family of a
regular `z` with `t(z) ∈ (-3, t₂]`, the family points are eventually scale-normalized
`(η, r)`-static.

*Why true (route).* The rows are `εⱼ`-static at the pole at scale `1`. Their windows
`[Tⱼ - εⱼ⁻¹, Tⱼ - εⱼ]` eventually contain `[Tⱼ + s - η⁻¹r², Tⱼ + s - ηr²]`, since
`s ≤ t₂/2 < 0` eventually. The pointwise bound `R ≥ -εⱼ` gives `R ≥ -ηr⁻²`. The weighted
integrals at `(p m, Tⱼ + s m)` are compared with those at the pole through the transport ball
`P*(pⱼ, Tⱼ; A)` (proved, `weakBckwdsDevRowRadialTransportBall`). Near `z` the limit is regular
(Bamler II Theorem 9.31), and `ℛ` is Ricci flat, so the part of `ν_{p m}` near its base point
has vanishing `|Ric|²` cost. It is implied by the all-band-point child
`WeakBckwdsDevRowRadialStaticStatement` (`weakBckwdsDevRowRadialStatic'_of_unprimed`).

*Refute verdict.* Survives. Static flat rows are static everywhere. The scale is capped at
`1`, the scale of the pole data, and `η` is fixed before the family index tends to `∞`. -/
def WeakBckwdsDevRowRadialStaticStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∀ η ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1,
  ∀ z : R.flow.SpaceTime, z ∈ R.flow.regularPart → (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂ →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin C κ s p z →
      LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) φ κ
        (fun j => y (L.subsequence (ξ j))) s p q₀ G →
      ∀ᶠ m in atTop,
        IsScaleNormalizedAlmostStatic (X (L.subsequence (ξ (φ (κ m))))).data.S
          (X (L.subsequence (ξ (φ (κ m))))).kernel
          ((X (L.subsequence (ξ (φ (κ m))))).time + s m) η r (p m)

variable (E) in
/-- **Child (Sp′): the local splitting at pole scale `1` along approximants**
(`Prop_extending_splitting_maps_almost_radial`, l.4198, as used in the Claim, l.5812–5826; the
pattern of `CodimTwoTdrrmRowSplitSmallStatementGen`). In the situation of b1-i′, for every
`η ∈ (0, 1)` there is `r ∈ (0, 1]` such that along every band family of a regular `z` with
`t(z) ∈ (-3, t₂]`, the family points are eventually strongly `(n - 1, η, r)`-split.

*Why true (route).* Apply the proved row proposition
`IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial` at the pole `(pⱼ, Tⱼ)`
at pole scale `1`, with tolerance `η' = min(η, -t₂/4)`, so that the time cap
`Tⱼ + s ≤ Tⱼ - η'` holds for `s ≤ t₂/2`. Its inputs are the strong `(n - 2)`-splitting map
`yⱼ`, selfsimilarity, staticity, entropy `≥ -Y`, and the transport ball `P*(pⱼ, Tⱼ; A)`
(proved). The remaining input is the radial lower bound at `(p m, Tⱼ + s m)`, with
`λ = min(√q₀/4, 1/2)` and `τ* = ζλ²`. Along a family converging to a *regular* `z`, it is
local. On a neighbourhood of `z` the rows converge smoothly (Bamler II Theorem 9.31), so they
have bounded geometry at a scale `r_z` and the time-`τ*` drift of `qⱼ` along `ν_{p m}` is
controlled near the base point. Only the index from which the bound holds depends on `r_z`.
The output scale is `r = βλ`, `β = β̄(Y, A, η')`, uniform in `z`. It is implied by the
all-band-point child `WeakBckwdsDevRowRadialSplitStatement`
(`weakBckwdsDevRowRadialSplitSmall'_of_unprimed`).

*Refute verdict.* Survives. Static flat cone rows `C(N) × ℝ^{n-2}`: at distance
`≥ √q₀/2` from the axis the row is flat on a ball of radius `≈ √q₀`, hence `(n - 1)`-split at
scales `≲ √q₀`. `q₀ > 0` is needed (the axis), and so are `G` (the transport ball) and
`t₂ < 0` (the time cap). -/
def WeakBckwdsDevRowRadialSplitSmallStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∀ η ∈ Ioo (0 : ℝ) 1, ∃ r ∈ Ioc (0 : ℝ) 1,
  ∀ z : R.flow.SpaceTime, z ∈ R.flow.regularPart → (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂ →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin C κ s p z →
      LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) φ κ
        (fun j => y (L.subsequence (ξ j))) s p q₀ G →
      ∀ᶠ m in atTop,
        IsStronglySplit (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
          (X (L.subsequence (ξ (φ (κ m))))).kernel
          ((X (L.subsequence (ξ (φ (κ m))))).time + s m) η r (p m) ((n : ℤ) - 1)

/-- **Child (St′) is implied by the all-band-point staticity.** -/
theorem weakBckwdsDevRowRadialStatic'_of_unprimed
    (hst : WeakBckwdsDevRowRadialStaticStatement.{u} E) :
    WeakBckwdsDevRowRadialStaticStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS q₀ G t₂ hq₀ ht₂ η hη r hr
    z _ hzt κ s p hκ hconv hband
  filter_upwards [(hlim.1.comp hκ).tendsto_atTop.eventually
      (hst n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G (t₂ / 2) hq₀ (by linarith) η hη r hr),
    eventually_weakBckwdsDevRowBand_of_family h L hξ hD hq₀ ht₂ hzt hconv hband] with m h1 h2
  exact h1 (p m) (s m) h2

/-- **Child (Sp′) is implied by the all-band-point splitting.** -/
theorem weakBckwdsDevRowRadialSplitSmall'_of_unprimed
    (hsp : WeakBckwdsDevRowRadialSplitStatement.{u} E) :
    WeakBckwdsDevRowRadialSplitSmallStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS q₀ G t₂ hq₀ ht₂ η hη
  obtain ⟨r, hr, hev⟩ :=
    hsp n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G (t₂ / 2) hq₀ (by linarith) η hη
  refine ⟨r, hr, fun z _ hzt κ s p hκ hconv hband => ?_⟩
  filter_upwards [(hlim.1.comp hκ).tendsto_atTop.eventually hev,
    eventually_weakBckwdsDevRowBand_of_family h L hξ hD hq₀ ht₂ hzt hconv hband] with m h1 h2
  exact h1 (p m) (s m) h2

/-- **b1-i′ over (St′) and (Sp′).** With the proved entropy floor
(`weakBckwdsDevRowRadialEntropyFloor` at `(q₀, G, t₂/2)`), `η = min(ε₀(Y'), 1/2)`
(`workingAssumptionTwo`) and the scale `r` of (Sp′) at `η`: along the family, eventually the
point is a row band point at `t₂/2` on a late row with `Dⱼ ≥ 4 + η⁻¹`. The source re-pointed
there satisfies alternative (ii) of the working assumption at `Δ = 2`, so its radius is
`≥ η r`, and the slab radius dominates it. The floor `c = η r` does not depend on `z`. -/
theorem weakBckwdsDevRowRadialRadiusFloor'_of_children
    (hst : WeakBckwdsDevRowRadialStaticStatement'.{u} E)
    (hsp : WeakBckwdsDevRowRadialSplitSmallStatement'.{u} E) :
    WeakBckwdsDevRowRadialRadiusFloorStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS q₀ G t₂ hq₀ ht₂
  obtain ⟨Y', hY'⟩ := weakBckwdsDevRowRadialEntropyFloor.{u} E n hn hn2 Y X D ε y U ψ h t L
    ξ hξ hD q₀ G (t₂ / 2) hq₀ (by linarith)
  obtain ⟨ε₀, hε₀, hWA⟩ := workingAssumptionTwo.{u} (E := E) Y'
  obtain ⟨η, hη, hηε₀, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε₀ ∧ η < 1 :=
    ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  obtain ⟨r, hr, hsplit⟩ := hsp n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
    q₀ G t₂ hq₀ ht₂ η ⟨hη, hη1⟩
  refine ⟨η * r, mul_pos hη hr.1, fun z hz hzt κ s p hκ hconv hband => ?_⟩
  have hφκ : Tendsto (fun m => φ (κ m)) atTop atTop := (hlim.1.comp hκ).tendsto_atTop
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have hk : ((Module.finrank ℝ E : ℤ) + 1 - ((2 : ℕ) : ℤ)) = (n : ℤ) - 1 := by
    rw [hn]
    push_cast
    ring
  filter_upwards [hφκ.eventually (hY' r hr),
    hst n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS q₀ G t₂ hq₀ ht₂ η
      ⟨hη, hη1⟩ r hr z hz hzt κ s p hκ hconv hband,
    hsplit z hz hzt κ s p hκ hconv hband,
    hφκ.eventually ((h.window_tendsto.comp hσ).eventually_ge_atTop (4 + η⁻¹)),
    eventually_weakBckwdsDevRowBand_of_family h L hξ hD hq₀ ht₂ hzt hconv hband]
    with m hEm hSm hPm hDm hb
  have hDj' : 4 + η⁻¹ ≤ D (L.subsequence (ξ (φ (κ m)))) := hDm
  have hηinv : 0 < η⁻¹ := inv_pos.2 hη
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  have hηr : η⁻¹ * r ^ 2 ≤ η⁻¹ := by nlinarith
  have hs := hb.1
  have hks := h.kernel_start (L.subsequence (ξ (φ (κ m))))
  have hs1 : (X (L.subsequence (ξ (φ (κ m))))).kernelStart <
      (X (L.subsequence (ξ (φ (κ m))))).time + s m := by
    linarith [hs.1]
  have hs2 : (X (L.subsequence (ξ (φ (κ m))))).time + s m ≤
      (X (L.subsequence (ξ (φ (κ m))))).time := by
    linarith [hs.2]
  have hks' : (X (L.subsequence (ξ (φ (κ m))))).kernelStart ≤
      splittingStart ((X (L.subsequence (ξ (φ (κ m))))).time + s m) η r := by
    simp only [splittingStart]
    linarith [hs.1]
  have hdom : Icc (splittingStart ((X (L.subsequence (ξ (φ (κ m))))).time + s m) η r)
      ((X (L.subsequence (ξ (φ (κ m))))).time + s m) ⊆
        (X (L.subsequence (ξ (φ (κ m))))).domain.carrier := by
    intro u hu
    simp only [splittingStart] at hu
    exact (X (L.subsequence (ξ (φ (κ m))))).domain.regular_subset
      (h.regular (L.subsequence (ξ (φ (κ m)))) ⟨by linarith [hu.1, hs.1], by linarith [hu.2]⟩)
  have hSp := hPm
  rw [← hk] at hSp
  exact (curvatureRadius_ge_of_workingAssumptionTwo_repoint hWA
    (X (L.subsequence (ξ (φ (κ m))))) (p m) ((X (L.subsequence (ξ (φ (κ m))))).time + s m)
    hs1 hs2 (h.regular (L.subsequence (ξ (φ (κ m))))) ⟨hη, hηε₀⟩ hr.1 hks' hdom
    (hEm (p m) (s m) hb) hSm hSp).trans
    (weakBckwdsDevSlabRows_curvatureRadius_le h L hξ hD R (φ (κ m)) (p m) (s m))

end RicciFlow.Bamler.Structure
