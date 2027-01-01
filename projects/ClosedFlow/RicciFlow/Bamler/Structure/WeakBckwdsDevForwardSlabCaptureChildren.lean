/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabChildren

/-! # Child (3b) of the forward slab, the capture, split at the initial slices

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7293–7295; Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem
9.31 (a)–(c)).

`weakBckwdsDevForwardSlabCapture_of_children` proves the frozen
`WeakBckwdsDevForwardSlabCaptureStatement` (`WeakBckwdsDevForwardSlabChildren.lean`) over two
children, split at the initial slices `tᵢ` (relative time `tᵢ - Tᵢ ∈ [-2, -1]`):

* **3b-1** `WeakBckwdsDevCaptureSliceStatement` (**identification at the slices**): one compact
  set `Q ⊆ ℛ*` of points at times in `[-2, -1]` such that eventually every chart image
  `chart w`, `w ∈ closure V`, is `Dg.map (κ k) y` for some `y ∈ Q` with `t(y) = tᵢ - Tᵢ`;
* **3b-2** `WeakBckwdsDevCaptureTubeStatement` (**the forward worldline tube**): for every such
  compact `Q ⊆ ℛ*` and `t₂ ∈ (-1, 0)`, finitely many chart pieces `Kₘ ⊆ ℛ*` over closed
  intervals interior to the chart times, below `0`, such that eventually the row point
  `Dg.map k y`, `y ∈ Q`, is `Dg.map k y'` for some `y' ∈ Kₘ` at every time `σ ∈ [t(y), t₂]`.

The assembly is direct: a row point `chart w` at the row time `s ∈ [tᵢ, Tᵢ + t₂]` is
`Dg.map (κ k) y` with `t(y) = tᵢ - Tᵢ` (3b-1), and `σ = s - Tᵢ ∈ [t(y), t₂]`, so 3b-2 at the
index `κ k` gives `y' ∈ Kₘ` with `t(y') = s - Tᵢ` and `Dg.map (κ k) y' = chart w`.

**Completeness.** Neither child asks for compact chart balls of arbitrary radius: `Q` and the
`Kₘ` are compact subsets of `ℛ*` from the outset, so Lane C's 9a-1
(`LimitRowCylinderImageCaptureStatement`, whose binder asks every closed chart ball to be
compact) is not bound. The regular part here is the cone sector off the axis, which is
incomplete, and `V` may come within distance `≈ 1` of the axis; compactness of `closure V`
inside the open sector is what keeps `Q` at a positive distance from the axis.

No `Thm214Nash`, `hBoot`, `Box210`, `NoncollapsedRFLimit*` consumer of `hBoot`, all-`φ` or
all-`Δ` hypothesis is a binder of any statement here.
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
/-- **Child 3b-1: the chart images of `closure V` at the slices are images of one compact set of
`ℛ*`** (Bamler III, lines 7293–7294; Bamler II Theorem 9.31(a),(c)). In the context of (3b)
(windows `D > 1`, an `𝔽`-limit `(φ, R, C)` of the limit rows, the window `(-3, 0)` with its
`Setting`, glued maps `Dg` along the whole sequence, and the anchor of child 3a along `κ`): there
is a compact `Q ⊆ ℛ*` of points at times in `[-2, -1]` such that eventually in `k` every
`chart w`, `w ∈ closure V`, is `Dg.map (κ k) y` for some `y ∈ Q` with `t(y) = tᵢ - Tᵢ`
(`i = L.subsequence (ξ (φ (κ k)))`).

*Why true (route).* (i) `closure V` is compact in the open sector, so it has distance `≥ 2r > 0`
from the axis, and eventually `closure V ⊆ L.domain` (`exhausts`). By `metric_converges` the
pulled-back time-`tᵢ` metrics converge smoothly on a compact neighbourhood of `closure V` to the
flat cone metric, so (`V` preconnected, `x₀ ∈ V`, `zⱼ → x₀`, `chart zⱼ = x'ᵢ`) every `chart w` is
within a fixed time-`tᵢ` distance `A` of `x'ᵢ`, and the curvature radius at `(chart w, tᵢ)` is
`≥ r` eventually: the convergence is on a time neighbourhood of the slices, as `SplitConeLimitGen`
provides it. (ii) The anchor and the radius floor near `x'ᵢ` give `d_{W₁}` bounds
`≤ A + O(1)` between the kernels based at `(chart w, tᵢ)` and the pole kernel; with the radius
floor, every sequence `(chart wᵢ, tᵢ)` subconverges within `C` to a regular point at a time
`t* ∈ [-2, -1]` (as in `limitRowAlongCaptureSubconverge` and `limitRowAlongCaptureScalar`), which
lies in `ℛ*` (`limitRowRegularStar`). (iii) Uniformly: the set `Q₀` of all such limits is
precompact in `ℛ*` (Lane C's `limitRowRegularScaleLimitCompact'` pattern), so take `Q` a compact
neighbourhood of `Q₀` inside `ℛ*`. Eventual capture with *exact* preimages is 9a-1a
(`limitRowChartBallCapture`, proved) applied to finitely many small compact chart balls covering
`Q` — small balls are compact without completeness — plus a contradiction argument along
subsequences for the uniformity in `w`. Size: 300–450 lines; it may split at (ii)/(iii).

*Refute verdict.* Not vacuous: flat rows (the static flat torus rows, `L` the flat limit,
`R` the static flat limit), `Q` a compact time-slab of the flat chart over `closure V`.
No trivial witness: `closure V ∋ x₀` is nonempty, so `Q = ∅` fails. The time condition
`t(y) = tᵢ - Tᵢ ∈ [-2, -1]` matches `(X i).time - t i ∈ [1, 2]`. Junk values: `Dg.map` is total,
but `y ∈ Q ⊆ ℛ*` and `w ∈ closure V ⊆ L.domain` eventually, so both sides are genuine row points.
The axis: `Q` is compact in `ℛ*`, no completeness of a chart is claimed. -/
def WeakBckwdsDevCaptureSliceStatement : Prop :=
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
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (s₀ : ℝ)
      (hs₀ : s₀ ∈ c₀.times), s₀ ∈ Ioo (-1 : ℝ) 0 →
    CentredLimitPointsConverge C κ (fun _ => s₀) (fun k => x' (L.subsequence (ξ (φ (κ k)))))
      (c₀.toSpaceTime (q₀, ⟨s₀, hs₀⟩)) →
    ∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧
      Q ⊆ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat ∧
      (∀ y' ∈ Q, (y'.time : ℝ) ∈ Icc (-2 : ℝ) (-1)) ∧
      ∀ᶠ k in atTop, ∀ w ∈ closure V, ∃ y' ∈ Q,
        (y'.time : ℝ) = t (L.subsequence (ξ (φ (κ k)))) -
          (X (L.subsequence (ξ (φ (κ k))))).time ∧
        Dg.map (κ k) y' = L.chart (ξ (φ (κ k))) w

variable (E) in
/-- **Child 3b-2: the forward worldline tube of a compact subset of `ℛ*`** (Bamler II Theorem
9.31(a),(b); Bamler III, line 7293: the limit is static on `ℛ`). For rows satisfying (i)–(v),
windows `D > 1` along `L.subsequence ∘ ξ`, an `𝔽`-limit `(φ, R, C)` of the limit rows, the window
`(-3, 0)` with its `Setting` and glued maps `Dg` along the whole sequence: for every compact
`Q ⊆ ℛ*` of points at times in `[-2, -1]` and every `t₂ ∈ (-1, 0)` there are finitely many
regular charts `cₘ`, closed intervals `[aₘ, bₘ]` interior to their times with `bₘ < 0`, and
compact sets `Kₘ ⊆ ℛ*` of chart points of `cₘ` at times in `[aₘ, bₘ]`, such that eventually in
`k`, for every `y ∈ Q` and `σ ∈ [t(y), t₂]`, `Dg.map k y = Dg.map k y'` for some `y' ∈ Kₘ` with
`t(y') = σ`.

*Why true (route).* (i) The limit is static on `ℛ`: the rows are `εᵢ`-static at scale `1` on
slabs of length `Dᵢ → ∞`, so `Ric = 0` on `ℛ` (`thm1560RicciFlat_of_localCharts_closed` with
`limitRowLocalChartsAlong_glue`, as in child 2), and `∂_t g = 0` there. (ii) For a static limit
the `∂_t`-worldline of a point of `ℛ` stays in `ℛ` forward up to `0⁻` (Bamler II Theorem 9.31 with
the static structure `X_{<0} ≅ X_{-1} × (-∞, 0)` on the regular part; the singular set is a union
of worldlines), and `ℛ ⊆ ℛ*` on the window (`limitRowRegularStar`, proved). So the forward tube
`{y(σ) : y ∈ Q, σ ∈ [t(y), t₂]}` is a compact subset of `ℛ* ∩ {t ≤ t₂}`; cover it by finitely many
chart pieces `cₘ(Bₘ × [aₘ, bₘ])` with compact coordinate balls `Bₘ`, `bₘ < 0`; a compact
neighbourhood `Kₘ` of each piece is still in `ℛ*`. (iii) Exact preimages: as in Lane C's 9a-1b
(`LimitRowWorldlineChartCaptureStatement`, proved), with `t₀` replaced by `t(y)` uniformly over
the compact `Q`: `time_vector` makes `Dg.map k` along a worldline nearly static, and a fixed-radius
ball about `Dg.map k (y(σ))` at time `σ` is captured by `Dg.map k` of `Kₘ` (`slice_metric` at
order `0`). Size: 300–450 lines; it may split at (ii)/(iii).

*Refute verdict.* Not vacuous (static flat rows, `Q` a compact slab of the flat chart,
`Kₘ` its forward tube). No trivial witness for nonempty `Q` (`σ = t(y)` must be hit). Junk values:
`Dg.map` is total, but `Q, Kₘ ⊆ ℛ*` are window points, so both sides are genuine row points.
Quantifiers: the pieces depend on `Q` and `t₂` only, before `k`. The interval `[t(y), t₂]` is
forward only and ends at `t₂ < 0`, so the singleton slice at `0` is never reached. The axis: `Q`
is compact in `ℛ*`, so its tube stays a positive distance from the singular set; no completeness
of a chart is claimed. Without staticity of the limit the claim can fail (a regular point whose
forward worldline runs into a singularity), which is why the row hypotheses are binders. -/
def WeakBckwdsDevCaptureTubeStatement : Prop :=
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
        (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3)))
      (Dg : LimitRowSpacetimeMapsAlong' (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn
        hcompat id),
    ∀ Q : Set R.flow.SpaceTime, IsCompact Q →
      Q ⊆ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat →
      (∀ y' ∈ Q, (y'.time : ℝ) ∈ Icc (-2 : ℝ) (-1)) →
    ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 →
    ∃ (N : ℕ) (c : Fin N → R.flow.RegularChart) (a b : Fin N → ℝ)
      (K : Fin N → Set R.flow.SpaceTime),
      (∀ m, Icc (a m) (b m) ⊆ interior (c m).times) ∧ (∀ m, b m < 0) ∧
      (∀ m, IsCompact (K m)) ∧
      (∀ m, K m ⊆ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat) ∧
      (∀ m, ∀ y' ∈ K m, ∃ (q' : (c m).Carrier) (s : ℝ) (hs : s ∈ (c m).times),
        s ∈ Icc (a m) (b m) ∧ y' = (c m).toSpaceTime (q', ⟨s, hs⟩)) ∧
      ∀ᶠ k in atTop, ∀ y₁ ∈ Q, ∀ σ ∈ Icc (y₁.time : ℝ) t₂,
        ∃ m, ∃ y' ∈ K m, (y'.time : ℝ) = σ ∧ Dg.map k y' = Dg.map k y₁

/-! ## The closure -/

/-- **`WeakBckwdsDevForwardSlabCaptureStatement` (3b) over children 3b-1 and 3b-2.** The compact
`Q` of 3b-1 feeds 3b-2; at the index `κ k`, a row point `chart w` at the row time
`s ∈ [tᵢ, Tᵢ + t₂]` is `Dg.map (κ k) y` with `t(y) = tᵢ - Tᵢ ≤ s - Tᵢ ≤ t₂`, hence
`Dg.map (κ k) y'` with `y' ∈ Kₘ`, `t(y') = s - Tᵢ`. -/
theorem weakBckwdsDevForwardSlabCapture_of_children
    (hsl : WeakBckwdsDevCaptureSliceStatement.{u} E)
    (htu : WeakBckwdsDevCaptureTubeStatement.{u} E) :
    WeakBckwdsDevForwardSlabCaptureStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub hD φ R C hlim M hlt hS hI hIn hcompat Dg κ hκ c₀ q₀ s₀ hs₀ hs₀m
    hconv t₂ ht₂
  obtain ⟨Q, hQc, hQs, hQt, hQev⟩ := hsl n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ
    θ₀ x₀ z hsec hz hch hcurv V hVo hVc hx₀ hcl hsub hD φ R C hlim M hlt hS hI hIn hcompat Dg
    κ hκ c₀ q₀ s₀ hs₀ hs₀m hconv
  obtain ⟨N, c, a, b, K, hint, hb0, hK, hKstar, hKchart, hev⟩ := htu n hdim h2n Y X D ε y U ψ
    h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat Dg Q hQc hQs hQt t₂ ht₂
  refine ⟨N, c, a, b, K, hint, hb0, hK, hKstar, hKchart, ?_⟩
  filter_upwards [hQev, hκ.tendsto_atTop.eventually hev] with k hk1 hk2 w hw s hs
  obtain ⟨y₁, hy₁Q, hy₁t, hy₁m⟩ := hk1 w hw
  obtain ⟨m, y', hy'K, hy't, hy'm⟩ := hk2 y₁ hy₁Q (s - (X (L.subsequence (ξ (φ (κ k))))).time)
    ⟨by rw [hy₁t]; linarith [hs.1], by linarith [hs.2]⟩
  exact ⟨m, y', hy'K, hy't, hy'm.trans hy₁m⟩

end RicciFlow.Bamler.Structure
