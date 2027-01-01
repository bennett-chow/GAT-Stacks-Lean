/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabCapturePrime
import RicciFlow.Bamler.Structure.WeakBckwdsDevCaptureTubeChildren

/-! # The capture (3b′) through the static limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7196–7199 (the splitting `ℛ = (M'∞ × ℝ^{n-2}) × ℝ₋`) and 7292–7295 ("the flow of the time-vector
field `∂_𝔱` on `ℛ` is a Riemannian isometry"); Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`,
Definition 9.11 and `Thm_smooth_convergence` (Theorem 9.31 (a)–(c)).

`weakBckwdsDevForwardSlabCapture'_of_static` proves the frozen
`WeakBckwdsDevForwardSlabCaptureStatement'` (3b′, `WeakBckwdsDevForwardSlabCapturePrime.lean`)
over two open children:

* **static** `WeakBckwdsDevCaptureStaticLimitStatement`: the limit is static on `ℛ` over the
  window, in chart form. Every regular point at a time in `(-3, 0)` lies on a regular chart whose
  times contain `(-3, 0)` and whose metric is constant on `(-3, 0)`; this is the product
  `ℛ ∩ {-3 < t < 0} = ℛ_{-1} × (-3, 0)` of line 7199, read locally;
* **3b-1′** `WeakBckwdsDevCaptureSliceAnchorStatement`: the slice identification 3b-1 with the
  slice anchor of (AP2) in place of the off-route anchor at a time in `(-1, 0)`.

The rest is proved:

* **3b′-S** `WeakBckwdsDevCaptureStaticPersistenceStatement` (forward persistence in `ℛ*`) from
  the static child: `weakBckwdsDevCaptureStaticPersistence_of_staticLimit`, with `ℛ* ⊆ ℛ`
  (`limitRowStar_subset_regularPart`) and `ℛ ⊆ ℛ*` at window times (`limitRowRegularStar`);
* the forward tube 3b-2 `WeakBckwdsDevCaptureTubeStatement` from 3b′-S:
  `weakBckwdsDevCaptureTube_of_staticPersistence`, the compactness argument of
  `weakBckwdsDevCaptureTube_of_forwardChart` with Lane C's uniform 9a-1b
  (`limitRowWorldlineChartCaptureUniform`). The survival-floor reduction of 3b-2
  (`WeakBckwdsDevCaptureTubeForwardChartSurvival*`, `WeakBckwdsDevSurvivalFloorExitStatement`) is
  not used;
* the assembly of 3b-1′ and 3b-2, as in `weakBckwdsDevForwardSlabCapture_of_children`.

**Why the static premise is a child.** The repository's static notions do not reach this
generality: `CentredSplitStaticLimit` is a spatial four-dimensional limit at the centre times,
`SplitStaticRows` concerns the rows, `CodimTwoRegularChartStaticExtendStatementGen` is stated for
`CodimTwoBadRowGen` rows, and `Bamler.MetricFlow.IsStatic` (journal Definition 3.40) is a
metric-measure notion whose slice isometries carry no continuity in time, so it does not say that
`∂_𝔱`-worldlines of `ℛ` stay in `ℛ`.

No `Thm214Nash`, `hBoot`, `Box210`, `NoncollapsedRFLimit*` consumer of `hBoot`, all-`φ` or
all-`Δ` hypothesis is a binder of any statement here; neither `ℛ = ℛ*` nor `ℛ* ⊆ ℛ` is assumed.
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
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (static): the limit is static on `ℛ` over the window** (Bamler III, lines 7196–7199
and 7292–7293; Bamler II Definition 9.11). For rows satisfying (i)–(v), windows `D > 1` along
`L.subsequence ∘ ξ`, an `𝔽`-limit `(φ, R, C)` of the limit rows and the window `(-3, 0)` with its
`Setting`: every regular point `y₀` of `R` at a time in `(-3, 0)` is `c(q, t(y₀))` for a regular
chart `c` whose times contain `(-3, 0)` and whose metric is constant on `(-3, 0)`.

*Why true (route).* The rows are `εᵢ`-static at scale `1` on slabs of length `Dᵢ → ∞`, so the
limit is Ricci flat on `ℛ` (`thm1560RicciFlat_of_localCharts_closed` with
`limitRowLocalChartsAlong_glue`, as in child 2) and, by `Thm_limit_from_almost_cone`,
`ℛ = (M'∞ × ℝ^{n-2}) × ℝ₋` (line 7199): `∂_𝔱` is a Killing field whose flow on `ℛ` exists for all
negative times. A small ball `B` of `ℛ_{t(y₀)}` about `y₀` flows to `B × (-3, 0) ⊆ ℛ`, and the
flow map is a regular chart (Definition 9.11 (2)–(5) hold on open subsets of `ℛ`, Theorem 9.12)
with the time-independent metric of `B`.

*Refute verdict.* Not vacuous: static flat rows (flat tori of growing size), `R` the static flat
limit, `c = ℝⁿ × (-∞, 0)` with the flat metric. No trivial witness: `c` must pass through `y₀`
at its own time. Time edges: `c.times ⊆ R.times = Iic 0`, and `(-3, 0)` omits the slice at `0`
(a point in the limit). A static product has the time-independent singular set
`𝒮 = 𝒮_{-1} × ℝ₋`, so no regular worldline meets a later singular point; without the static rows
the claim fails (a regular worldline can die forwards, Bamler II, example after Theorem 9.58).
The metric clause is the staticity itself; the closures below read only the times. -/
def WeakBckwdsDevCaptureStaticLimitStatement : Prop :=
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
    ∀ y₀ : R.flow.SpaceTime, y₀ ∈ R.flow.regularPart → (y₀.time : ℝ) ∈ Ioo (-3 : ℝ) 0 →
    ∃ (c : R.flow.RegularChart) (q : c.Carrier) (hy : (y₀.time : ℝ) ∈ c.times),
      Ioo (-3 : ℝ) 0 ⊆ c.times ∧ (∀ s ∈ Ioo (-3 : ℝ) 0, c.metric s = c.metric y₀.time) ∧
      y₀ = c.toSpaceTime (q, ⟨y₀.time, hy⟩)

variable (E) in
/-- **3b′-S: forward persistence in `ℛ*`** (Bamler III, lines 7292–7293; Bamler II Theorem
9.31(a)). In the situation of the static child, with the window proofs `hI`, `hIn`, `hcompat`:
every point `y₀ ∈ ℛ*` at a time in `[-2, -1]` and every `t₂ ∈ (-1, 0)` admit a regular chart
`c`, `q ∈ c.Carrier` and `t₁ < t(y₀)` with `[t₁, t₂] ⊆ interior c.times`, `y₀ = c(q, t(y₀))`, and
every chart point `c(q', s)`, `s ∈ [t₁, t₂]`, in `ℛ*`. This is exactly what the forward tube
3b-2 reads about each point of its compact `Q ⊆ ℛ*`.

*Refute verdict.* Not vacuous (static flat rows, `c = ℝⁿ × (-∞, 0)`, `t₁ = t(y₀) - 1/2`). No
trivial witness: `t₂ > -1 ≥ t(y₀)`, so the chart must reach forward past `t(y₀)`. Time edges:
`t₂ < 0` and `t₁ > -3`, so all chart points read are at window times and never at the slice `0`.
Proved from the static child below. -/
def WeakBckwdsDevCaptureStaticPersistenceStatement : Prop :=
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
    ∀ (hI : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible
        (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))),
    ∀ y₀ ∈ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat,
      (y₀.time : ℝ) ∈ Icc (-2 : ℝ) (-1) → ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 →
    ∃ (c : R.flow.RegularChart) (q : c.Carrier) (t₁ : ℝ) (hy : (y₀.time : ℝ) ∈ c.times),
      t₁ < y₀.time ∧ Icc t₁ t₂ ⊆ interior c.times ∧ y₀ = c.toSpaceTime (q, ⟨y₀.time, hy⟩) ∧
      ∀ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t₁ t₂ →
        c.toSpaceTime (q', ⟨s, hs⟩) ∈
          limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat

variable (E) in
/-- **Child 3b-1′: the chart images of `closure V` at the slices are images of one compact set
of `ℛ*`, from the slice anchor** (Bamler III, lines 7240–7242 and 7292–7294; Bamler II Theorem
9.31(a),(c)). The binders are those of (3b′) up to the slice anchor of (AP2) along `κ`; the
conclusion is that of 3b-1 (`WeakBckwdsDevCaptureSliceStatement`) verbatim: a compact
`Q ⊆ ℛ*` of points at times in `[-2, -1]` such that eventually in `k` every `chart w`,
`w ∈ closure V`, is `Dg.map (κ k) y` for some `y ∈ Q` with `t(y) = tᵢ - Tᵢ`
(`i = L.subsequence (ξ (φ (κ k)))`).

*Why true (route).* As for 3b-1, steps (i)–(iii), with the anchor read at the slice itself:
the slice anchor `x'ᵢ → c₀(q₀, -L.age)` replaces the transport of an anchor at a time in
`(-1, 0)` back to the slices, which is the step (AP3) that 3b-1 needs and the paper never takes.
`closure V` is compact in the open sector, the chart identity at `zⱼ → x₀` and
`metric_converges` near the slices give a uniform time-`tᵢ` distance and radius floor, and the
regular limits of `(chart wᵢ, tᵢ)` at times `t* ∈ [-2, -1]` lie in `ℛ*` (`limitRowRegularStar`).

*Refute verdict.* Not vacuous: static flat rows, `x'ᵢ` the basepoints, `L` the flat slice limit,
`R` the static flat limit, `Q` a compact slab of the flat chart over `closure V` and the times
`[-2, -1]`. No trivial witness: `closure V ∋ x₀`, so `Q = ∅` fails. Times: `tᵢ - Tᵢ ∈ [-2, -1]`
by `(X i).time - t i ∈ [1, 2]`. No forward persistence is asked: only the slice times are read. -/
def WeakBckwdsDevCaptureSliceAnchorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (Rd : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ Rd) →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
  x₀ ∈ L.sector θ₀ → Tendsto z atTop (𝓝 x₀) →
  (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧ L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
  (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η) →
  ∀ V : Set L.Limit, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
    closure V ⊆ L.sector θ₀ →
  ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible
        (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3)))
      (Dg : LimitRowSpacetimeMapsAlong' (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn
        hcompat id),
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hs₀ : -L.age ∈ c₀.times),
    CentredLimitPointsConverge C κ
      (fun k => t (L.subsequence (ξ (φ (κ k)))) - (X (L.subsequence (ξ (φ (κ k))))).time)
      (fun k => x' (L.subsequence (ξ (φ (κ k))))) (c₀.toSpaceTime (q₀, ⟨-L.age, hs₀⟩)) →
    ∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧
      Q ⊆ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat ∧
      (∀ y' ∈ Q, (y'.time : ℝ) ∈ Icc (-2 : ℝ) (-1)) ∧
      ∀ᶠ k in atTop, ∀ w ∈ closure V, ∃ y' ∈ Q,
        (y'.time : ℝ) = t (L.subsequence (ξ (φ (κ k)))) -
          (X (L.subsequence (ξ (φ (κ k))))).time ∧
        Dg.map (κ k) y' = L.chart (ξ (φ (κ k))) w

/-! ## Forward persistence from the static limit -/

/-- **3b′-S from the static child.** A point of `ℛ*` is regular (`ℛ* ⊆ ℛ`); its static chart has
times containing `(-3, 0)`, hence interior times containing `[t(y₀) - 1/2, t₂] ⊆ [-5/2, t₂]`;
every chart point there is regular at a window time, hence in `ℛ*` (`limitRowRegularStar`). -/
theorem weakBckwdsDevCaptureStaticPersistence_of_staticLimit
    (hst : WeakBckwdsDevCaptureStaticLimitStatement.{u} E) :
    WeakBckwdsDevCaptureStaticPersistenceStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat y₀ hy₀
    hy₀t t₂ ht₂
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hreg : y₀ ∈ R.flow.regularPart :=
    limitRowStar_subset_regularPart hlim.2.1 hS hI hIn hcompat hy₀
  obtain ⟨c, q, hy, hwin, -, hyeq⟩ := hst n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M
    hlt hS y₀ hreg ⟨by linarith [hy₀t.1], by linarith [hy₀t.2]⟩
  have hint : Ioo (-3 : ℝ) 0 ⊆ interior c.times := isOpen_Ioo.subset_interior_iff.2 hwin
  have hsub : Icc ((y₀.time : ℝ) - 1 / 2) t₂ ⊆ Ioo (-3 : ℝ) 0 := fun s hs =>
    ⟨by linarith [hs.1, hy₀t.1], by linarith [hs.2, ht₂.2]⟩
  refine ⟨c, q, (y₀.time : ℝ) - 1 / 2, hy, by linarith, hsub.trans hint, hyeq,
    fun q' s hs hsI => ?_⟩
  exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
    (c.isRegularPoint (q', ⟨s, hs⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint (hsub hsI)))))
    (hsub hsI)

/-! ## The forward tube from forward persistence -/

/-- **3b-2 over 3b′-S.** About each `y ∈ Q`, the persistence chart over `[a, t₂]`,
`a = max t₁ (-5/2)`, has all its chart points in `ℛ*`; with a compact neighbourhood `K₀` of `q`,
the uniform 9a-1b gives one compact `L` capturing `ψ_k c(q', τ)` at every `σ ∈ [τ, t₂]` for
`q' ∈ int K₀`, `τ ∈ (a, t₂)`, an open neighbourhood of `y`. Finitely many such neighbourhoods
cover `Q`. The argument of `weakBckwdsDevCaptureTube_of_forwardChart`. -/
theorem weakBckwdsDevCaptureTube_of_staticPersistence
    (hp : WeakBckwdsDevCaptureStaticPersistenceStatement.{u} E) :
    WeakBckwdsDevCaptureTubeStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat Dg Q hQc
    hQs hQt t₂ ht₂
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  refine exists_fin_of_weakBckwdsDevTubeCovers (weakBckwdsDevTubeCovers_of_isCompact hQc ?_)
  intro y₀ hy₀
  obtain ⟨c, q, t₁, hy, ht₁, hint, hyeq, hstar⟩ := hp n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ
    R C hlim M hlt hS hI hIn hcompat y₀ (hQs hy₀) (hQt y₀ hy₀) t₂ ht₂
  set a : ℝ := max t₁ (-5 / 2) with ha
  have hya : a < y₀.time := max_lt ht₁ (by linarith [(hQt y₀ hy₀).1])
  have hyt₂ : (y₀.time : ℝ) < t₂ := by linarith [(hQt y₀ hy₀).2, ht₂.1]
  have hat₂ : a ≤ t₂ := by linarith
  have hint' : Icc a t₂ ⊆ interior c.times :=
    (Icc_subset_Icc (le_max_left _ _) le_rfl).trans hint
  have hstar' : ∀ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc a t₂ →
      c.toSpaceTime (q', ⟨s, hs⟩) ∈
        limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat :=
    fun q' s hs hsI => hstar q' s hs ⟨(le_max_left _ _).trans hsI.1, hsI.2⟩
  have : LocallyCompactSpace c.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  obtain ⟨K₀, hK₀c, hK₀n⟩ := exists_compact_mem_nhds q
  obtain ⟨Lc, hLc, hLchart, hev⟩ := limitRowWorldlineChartCaptureUniform htol hlim hlt hS Dg c
    hat₂ hint' hstar' K₀ hK₀c
  set W : Set R.flow.SpaceTime :=
    c.toSpaceTime '' (interior K₀ ×ˢ {τ : c.times | (τ : ℝ) ∈ Ioo a t₂}) with hW
  have hWo : IsOpen W := c.isOpenEmbedding_toSpaceTime.isOpenMap _
    (isOpen_interior.prod (isOpen_Ioo.preimage continuous_subtype_val))
  have hyW : y₀ ∈ W :=
    ⟨(q, ⟨y₀.time, hy⟩), ⟨mem_interior_iff_mem_nhds.2 hK₀n, hya, hyt₂⟩, hyeq.symm⟩
  refine ⟨W, mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds hyW), [⟨c, a, t₂, Lc⟩], ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    refine ⟨hint', ht₂.2, hLc, ?_, hLchart⟩
    intro y' hy'
    obtain ⟨q', s, hs, hsI, rfl⟩ := hLchart y' hy'
    exact hstar' q' s hs hsI
  · filter_upwards [hev] with k hk
    rintro _ ⟨⟨q', τ⟩, ⟨hq', hτ⟩, rfl⟩ σ hσ
    have hτσ : (τ : ℝ) ≤ σ := hσ.1
    obtain ⟨y', hy', hy't, hy'm⟩ := hk q' (interior_subset hq') τ τ.2 ⟨hτ.1.le, hτ.2.le⟩ σ
      ⟨by linarith [hτ.1], hσ.2⟩
    exact ⟨_, List.mem_singleton_self _, y', hy', hy't, hy'm⟩

/-! ## The closure of (3b′) -/

/-- **(3b′) over 3b-1′ and 3b′-S.** The compact `Q` of 3b-1′ feeds the forward tube 3b-2
(`weakBckwdsDevCaptureTube_of_staticPersistence`); at the index `κ k`, a row point `chart w` at
the row time `s ∈ [tᵢ, Tᵢ + t₂]` is `Dg.map (κ k) y` with `t(y) = tᵢ - Tᵢ ≤ s - Tᵢ ≤ t₂`, hence
`Dg.map (κ k) y'` with `y' ∈ Kₘ`, `t(y') = s - Tᵢ`. Conditional on both. -/
theorem weakBckwdsDevForwardSlabCapture'_of_staticPersistence
    (hsl : WeakBckwdsDevCaptureSliceAnchorStatement.{u} E)
    (hp : WeakBckwdsDevCaptureStaticPersistenceStatement.{u} E) :
    WeakBckwdsDevForwardSlabCaptureStatement'.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub hD φ R C hlim M hlt hS hI hIn hcompat Dg κ hκ c₀ q₀ hs₀ hconv t₂ ht₂
  obtain ⟨Q, hQc, hQs, hQt, hQev⟩ := hsl n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ
    θ₀ x₀ z hsec hz hch hcurv V hVo hVc hx₀ hcl hsub hD φ R C hlim M hlt hS hI hIn hcompat Dg
    κ hκ c₀ q₀ hs₀ hconv
  obtain ⟨N, c, a, b, K, hint, hb0, hK, hKstar, hKchart, hev⟩ :=
    weakBckwdsDevCaptureTube_of_staticPersistence hp n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R
      C hlim M hlt hS hI hIn hcompat Dg Q hQc hQs hQt t₂ ht₂
  refine ⟨N, c, a, b, K, hint, hb0, hK, hKstar, hKchart, ?_⟩
  filter_upwards [hQev, hκ.tendsto_atTop.eventually hev] with k hk1 hk2 w hw s hs
  obtain ⟨y₁, hy₁Q, hy₁t, hy₁m⟩ := hk1 w hw
  obtain ⟨m, y', hy'K, hy't, hy'm⟩ := hk2 y₁ hy₁Q (s - (X (L.subsequence (ξ (φ (κ k))))).time)
    ⟨by rw [hy₁t]; linarith [hs.1], by linarith [hs.2]⟩
  exact ⟨m, y', hy'K, hy't, hy'm.trans hy₁m⟩

/-- **(3b′) over the static child and 3b-1′.** `WeakBckwdsDevForwardSlabCaptureStatement'` from
the static limit (`WeakBckwdsDevCaptureStaticLimitStatement`) through the proved forward
persistence 3b′-S, and the slice-anchored identification 3b-1′. Conditional on both. -/
theorem weakBckwdsDevForwardSlabCapture'_of_static
    (hsl : WeakBckwdsDevCaptureSliceAnchorStatement.{u} E)
    (hst : WeakBckwdsDevCaptureStaticLimitStatement.{u} E) :
    WeakBckwdsDevForwardSlabCaptureStatement'.{u} E :=
  weakBckwdsDevForwardSlabCapture'_of_staticPersistence hsl
    (weakBckwdsDevCaptureStaticPersistence_of_staticLimit hst)

end RicciFlow.Bamler.Structure
