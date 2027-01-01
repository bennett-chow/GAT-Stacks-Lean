/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartsDevelopChildren
import RicciFlow.Bamler.Structure.LimitRowFlatImageCurvatureSmallProof
import RicciFlow.Bamler.Structure.LimitRowSpacetimeWholeSequencePrimeProved
import RicciFlow.Bamler.Structure.RowSliceGenGlueAlongTendstoStar
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsClosed
import RicciFlow.Bamler.Structure.LimitRowSubseqSlabLimitProof

/-! # Child (3A) of the flat development, split through the `𝔽`-limit of the rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7293–7296; Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31).

The frozen target is `WeakBckwdsDevForwardSlabStatement` (child (3A),
`WeakBckwdsDevChartsDevelopChildren.lean`): `|Rm| → 0` on the forward slab
`{(chartⱼ w, s) : w ∈ closure V, s ∈ [tᵢ, Tᵢ]}`. Its `L` is an arbitrary `SplitConeLimitGen`,
whose metric convergence holds only near the slices, so the route goes through the `𝔽`-limit
of the rows (Paper II, Theorem 9.31), on which the forward control is read.

* **Child 1 (proved here).** `WeakBckwdsRowHyps.limitRow`: a row as a `LimitRow` on its kernel
  slab, pole `(basepoint, time)`, tolerance `(time - kernelStart)⁻¹`;
  `WeakBckwdsRowHyps.limitRow_tolerance_tendsto`: the tolerances tend to `0`.
* **Child 2.** `WeakBckwdsDevFlatLimitChartsStatement`: every regular chart of an `𝔽`-limit of
  the rows is flat at its interior negative times.
* **Child 3a.** `WeakBckwdsDevForwardSlabAnchorStatement`: along a further subsequence the
  points `x'ᵢ` converge within `C` to a regular point at a time `s₀ ∈ (-1, 0)`.
* **Child 3b.** `WeakBckwdsDevForwardSlabCaptureStatement`: given that anchor, the chart images
  of `closure V` over `[tᵢ, Tᵢ + t₂]` (`t₂ ∈ (-1, 0)`) are eventually images under the glued
  maps of finitely many compact sets of chart points of `ℛ*`.
* **Child 4.** `WeakBckwdsDevForwardSlabFinalWindowStatement`: smallness on the final window
  `[Tᵢ - τ, Tᵢ]`, given smallness on every past slab `[tᵢ, Tᵢ + t₂]` over every admissible `V'`.

`weakBckwdsDevForwardSlab_of_children` closes (3A) over children 2, 3a, 3b and 4, with Lane C's
proved `limitRowFlatImageCurvatureSmall` (9a-2) and the proved glued maps
(`limitRowSpacetimeWholeSequence'`). The past slab is handled by the sub-subsequence principle
`eventually_of_forall_strictMono_subseq`.

**Why Lane C's 9a-1 (`LimitRowCylinderImageCaptureStatement`) is not bound.** Its binder
`∀ q' r, IsCompact (closure (riemannianBallOf (c.metric t₀) q' r))` asks the chart to be complete.
Here the regular part of the limit is the flat cone sector off the axis, which is incomplete when
the link is not a circle of length `2π`, and `V` may come within distance `≈ 1` of the axis; so
that binder cannot be discharged. Child 3b replaces it by a capture of the chart images of
`closure V` themselves, which stay a fixed positive distance away from the axis.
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

/-! ## Child 1: the rows as limit rows -/

namespace WeakBckwdsRowHyps

variable {n : ℕ} {Y : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
  {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
  {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}

/-- Once the windows exceed `1`, the kernel slab has length greater than `1`. -/
theorem one_lt_slab (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i) (i : ℕ) :
    1 < (X i).time - (X i).kernelStart := by
  linarith [h.kernel_start i, hD i]

/-- Once the windows exceed `1`, the kernel slab is nondegenerate and regular. -/
theorem hasRegularKernelSlab (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i)
    (i : ℕ) : (X i).HasRegularKernelSlab :=
  ⟨by linarith [h.one_lt_slab hD i], h.regular i⟩

/-- **Child 1. A row as a limit row**, on the closed kernel slab `[kernelStart, time]`, with
pole `(basepoint, time)` and tolerance `(time - kernelStart)⁻¹`, so that its translated slab
starts at `kernelStart - time ≤ -D i`. Reducible, so that the row manifold and its instances are
reducibly those of the source. -/
@[reducible] def limitRow (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i)
    (i : ℕ) : LimitRow.{u} E Y where
  M := (X i).data.M
  D := RealTimeInterval.closed (X i).kernelStart (X i).time
    (h.hasRegularKernelSlab hD i).1.le
  S := (X i).data.S.timeRestrict _
  interval := ordConnected_Icc
  regular := interior_Icc.subset
  flow := (X i).isRicciFlowOn_kernelSlab (h.hasRegularKernelSlab hD i)
  K := (X i).kernel
  kernel := (X i).isEvolvingHeatKernelOn_kernelSlab (h.hasRegularKernelSlab hD i)
  p := (X i).data.basepoint
  T := (X i).time
  tolerance := ((X i).time - (X i).kernelStart)⁻¹
  tolerance_mem :=
    ⟨inv_pos.2 (by linarith [h.one_lt_slab hD i]), inv_lt_one_of_one_lt₀ (h.one_lt_slab hD i)⟩
  window := by
    have e : splittingStart (X i).time ((X i).time - (X i).kernelStart)⁻¹ 1 =
        (X i).kernelStart := by
      simp only [splittingStart, inv_inv, one_pow, mul_one]
      ring
    rw [e]
    exact subset_rfl
  entropy := h.entropy i

/-- **Child 1. The tolerances of the limit rows tend to `0`**: `(time - kernelStart)⁻¹ ≤ (D i)⁻¹`
and `D → ∞`. -/
theorem limitRow_tolerance_tendsto (h : WeakBckwdsRowHyps n Y X D ε y U ψ)
    (hD : ∀ i, 1 < D i) : Tendsto (fun i => (h.limitRow hD i).tolerance) atTop (𝓝 0) := by
  have hinv : Tendsto (fun i => (D i)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h.window_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun i => ?_)
    (fun i => ?_)
  · exact (inv_pos.2 (by linarith [h.one_lt_slab hD i])).le
  · change ((X i).time - (X i).kernelStart)⁻¹ ≤ (D i)⁻¹
    exact inv_anti₀ (by linarith [hD i]) (by linarith [h.kernel_start i])

end WeakBckwdsRowHyps

/-! ## Vocabulary -/

/-- `|Rm|` of a row at a point and a time. -/
def weakBckwdsDevRmNorm (X : ClosedUnitRicciSource.{u} E) (s : ℝ) (q : X.data.M) : ℝ :=
  Real.sqrt (normSq0S (X.data.S.base.metric s) q 4 (X.data.S.base.rm04 s q))

/-- The limit rows along `L.subsequence ∘ ξ`. -/
abbrev weakBckwdsDevSlabRows {n : ℕ} {Y : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {D ε : ℕ → ℝ} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) : ℕ → LimitRow.{u} E Y :=
  (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow hD

/-- **The sub-subsequence principle for eventual statements.** If along a further subsequence
of every subsequence `P` holds eventually, then `P` holds eventually. -/
theorem eventually_of_forall_strictMono_subseq {P : ℕ → Prop}
    (h : ∀ κ : ℕ → ℕ, StrictMono κ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ k in atTop, P (κ (φ k))) :
    ∀ᶠ j in atTop, P j := by
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨κ, hκ, hP⟩ := Filter.extraction_of_frequently_atTop hne
  obtain ⟨φ, -, hev⟩ := h κ hκ
  obtain ⟨k, hk⟩ := hev.exists
  exact hP (φ k) hk

/-! ## The children -/

variable (E) in
/-- **Child 2: the regular part of an `𝔽`-limit of the rows is flat** (Bamler III, lines
7186–7199 and 7293; Bamler II Theorem 9.31). For rows satisfying (i)–(v), windows `D > 1` and
every `𝔽`-limit `(φ, R, C)` of their limit rows, every regular chart of `R` is flat at every
interior chart time `s < 0`.

*Why true (route).* The rows are `εᵢ`-static and `εᵢ`-selfsimilar at scale `1` with an
`εᵢ`-strong `(n-2)`-splitting map, `εᵢ → 0`, on slabs of length `Dᵢ → ∞`. On `ℛ` the limit is
static, hence Ricci flat (`thm1560RicciFlat_of_localCharts_closed` with
`limitRowLocalChartsAlong_glue`), and the splitting maps converge on `ℛ` to `n - 2` functions with
parallel orthonormal gradients: the weighted `L²` bounds pass to the limit where the limit
conjugate kernel `v^∞` is positive, which holds on all of `ℛ` (the kernel floor
`density_lower` of the glued maps, the analogue of Lane A's `CentredBaseKernelFloorStatement`;
Lane A's statement is specific to `CentredPastRows` in dimension `4` and cannot be bound here).
Ricci flat with `n - 2` parallel orthonormal fields is flat (`twoSplitRicciFlatFlatness`): the
complementary `2`-plane field is parallel and its sectional curvature is a Ricci component.

*Refute verdict.* Not vacuous (flat tori of growing size are rows; their limit is `ℝⁿ`). The
conclusion is about every chart of `R`, not only near the sector: the limit is a static
`(n-2)`-split cone, whose regular part is flat everywhere. Junk values: only `c.metric s` at
interior chart times is read; `s < 0` avoids the singleton slice at `0`. -/
def WeakBckwdsDevFlatLimitChartsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily (h.limitRow hD) φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow hD) φ R C →
    ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ interior c.times → s < 0 →
      ∀ q' : c.Carrier, metricRm04At (c.metric s) q' = 0

variable (E) in
/-- **Child 3a: the anchor** (Bamler II, Section 6 compactness of bounded points; Theorem 9.31(c)).
For rows satisfying (i)–(v), windows `D > 1`, points `x'ᵢ` within a bounded time-`Tᵢ` distance of
the basepoints with `|Rm| → 0` on `P(x'ᵢ, Tᵢ; 10) ∩ {s ≥ Tᵢ - 100}`, and every `𝔽`-limit
`(φ, R, C)` of the limit rows: along a further subsequence `κ`, the points `x'` at the shifted
time `s₀` converge within `C` to `c(q, s₀)` for a regular chart `c` and some `s₀ ∈ (-1, 0)`.

*Why true (route).* By monotonicity of `d_{W₁}` under the conjugate heat flow,
`d_{W₁}(ν_{x'ᵢ,Tᵢ; Tᵢ+s₀}, ν_{pᵢ,Tᵢ; Tᵢ+s₀}) ≤ d_{Tᵢ}(x'ᵢ, pᵢ) ≤ R`; small curvature on
`P(x'ᵢ, Tᵢ; 10)` keeps `ν_{x'ᵢ,Tᵢ; Tᵢ+s₀}` within distance `O(1)` of `x'ᵢ` for `|s₀| ≤ 1`, so
`(x'ᵢ, Tᵢ + s₀)` stays a bounded distance from the `H_n`-centres of the pole kernel and converges
within `C` along a subsequence (Bamler II, Section 6). The curvature scale at these points is
bounded below on a two-sided parabolic neighbourhood (`s₀ > -1`, the bound holds up to `Tᵢ`), so
the limit point is regular (Theorem 9.31), and a regular chart through it exists. About 150 lines
over the compactness and regularity producers.

*Refute verdict.* Not vacuous (flat rows, `x'ᵢ` the basepoints). The time `s₀` lies inside every
translated slab (`shiftStart ≤ -D < -1`), so the witnesses `xs` of `CentredLimitPointsConverge`
exist. `s₀ > -1`, not `s₀ ≥ -1`: the curvature bound is two-sided only at interior times. -/
def WeakBckwdsDevForwardSlabAnchorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i)
    (Rd : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ Rd) →
    (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, WeakBckwdsDevCurvSmall (X i) (x' i) η) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (limitRowFamily (h.limitRow hD) φ R o).flow) (Iic (0 : ℝ))),
      IsLimitRowSlabLimit (h.limitRow hD) φ R C →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ (c : R.flow.RegularChart) (q : c.Carrier) (s₀ : ℝ)
        (hs₀ : s₀ ∈ c.times), s₀ ∈ Ioo (-1 : ℝ) 0 ∧
        CentredLimitPointsConverge C κ (fun _ => s₀) (fun k => x' (φ (κ k)))
          (c.toSpaceTime (q, ⟨s₀, hs₀⟩))

variable (E) in
/-- **Child 3b: the forward chart images are captured by the glued maps** (Bamler III, lines
7293–7295; Bamler II Theorem 9.31 (a)–(c)). In the context of (3A), with windows `D > 1` along
`L.subsequence ∘ ξ`, an `𝔽`-limit `(φ, R, C)` of the limit rows along `L.subsequence ∘ ξ`, the
window `(-3, 0)` with its `Setting`, glued maps `Dg` along the whole sequence, and the anchor of
child 3a along `κ`: for every `t₂ ∈ (-1, 0)` there are finitely many regular charts `cₘ`, closed
intervals `[aₘ, bₘ]` interior to their times with `bₘ < 0`, and compact sets `Kₘ ⊆ ℛ*` of chart
points of `cₘ` at times in `[aₘ, bₘ]`, such that eventually in `k` every row point `chart w`,
`w ∈ closure V`, at every row time `s ∈ [tᵢ, Tᵢ + t₂]` is `Dg.map (κ k) y'` for some `y' ∈ Kₘ`
at the shifted time `s - Tᵢ` (`i = L.subsequence (ξ (φ (κ k)))`).

*Why true (route).* The chart identity at `zⱼ → x₀` and the anchor tie `L` to `R`: since `V` is
preconnected and the pulled back metrics converge near the slices (`metric_converges`), the
chart images of `closure V` at time `tᵢ` lie in a fixed time-`tᵢ` ball about `x'ᵢ`, and,
comparing the two smooth limits of the same rows near the anchor, `closure V` embeds
isometrically into the regular slice `ℛ_{s₀}` as a compact set `Q` at positive distance from the
singular set (the axis). Its `∂_t`-worldlines over `[-2, t₂]` form a compact set in `ℛ*`
(static limit; window `(-3, 0)`), covered by finitely many chart pieces; a closed neighbourhood
of it is still compact in `ℛ*`. By `time_vector` and `slice_metric`, `Dg.map` along a worldline
is nearly the static row point, and `Dg.map` is a near-isometry on that neighbourhood, so the row
point `chart w` at time `s` has an exact preimage in it for large `k`. More than 400 lines; split
(identification of `closure V` in `ℛ_{s₀}`; worldline tube; exact preimages) before proving.

*Refute verdict.* Not vacuous (flat tori). No trivial witness: `closure V ∋ x₀` and the time
interval are nonempty, so `N = 0` fails. Junk values: `Dg.map` is total, but the conclusion only
uses the equation `Dg.map (κ k) y' = chart w` at genuine row points and times, and `Kₘ ⊆ ℛ*`
lies in the window, so 9a-2 reads the genuine row curvature there. The axis: `Kₘ` is compact in
`ℛ*`, so no completeness of a chart is claimed, unlike Lane C's 9a-1. -/
def WeakBckwdsDevForwardSlabCaptureStatement : Prop :=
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
    ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 →
    ∃ (N : ℕ) (c : Fin N → R.flow.RegularChart) (a b : Fin N → ℝ)
      (K : Fin N → Set R.flow.SpaceTime),
      (∀ m, Icc (a m) (b m) ⊆ interior (c m).times) ∧ (∀ m, b m < 0) ∧
      (∀ m, IsCompact (K m)) ∧
      (∀ m, K m ⊆ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat) ∧
      (∀ m, ∀ y' ∈ K m, ∃ (q' : (c m).Carrier) (s : ℝ) (hs : s ∈ (c m).times),
        s ∈ Icc (a m) (b m) ∧ y' = (c m).toSpaceTime (q', ⟨s, hs⟩)) ∧
      ∀ᶠ k in atTop, ∀ w ∈ closure V,
        ∀ s ∈ Icc (t (L.subsequence (ξ (φ (κ k)))))
          ((X (L.subsequence (ξ (φ (κ k))))).time + t₂),
        ∃ m, ∃ y' ∈ K m, (y'.time : ℝ) = s - (X (L.subsequence (ξ (φ (κ k))))).time ∧
          Dg.map (κ k) y' = L.chart (ξ (φ (κ k))) w

variable (E) in
/-- **Child 4: the final window** (Bamler III, line 7294: pseudolocality near the final time).
In the context of (3A), if for every admissible `V'` and every `t₂ ∈ (-1, 0)` the curvature
tends to `0` on the past slab `[tᵢ, Tᵢ + t₂]` over the chart images of `closure V'`, then for
every `η > 0` there is `τ ∈ (0, 1)` with `|Rm| ≤ η` eventually on the final window
`[Tᵢ - τ, Tᵢ]` over the chart images of `closure V`.

*Why true (route).* Choose an admissible `V' ⊇ closure V` (a connected neighbourhood of the
connected compact `closure V` with compact closure in the open sector); its points keep a
distance `≥ 2r > 0` from the axis. The cone `L` has a one-dimensional link, so its metric is
flat, and `B(w, r)` is Euclidean for `w ∈ closure V`. By `metric_converges` near `tᵢ` and the
past smallness on `closure V'` (`|∂ₛ g| ≤ 2(n-1)η'`), the row balls about `chart w` at the slice
`Tᵢ - 2τ` are almost Euclidean with small curvature (`chartsInitialGeometryGen n`). Pseudolocality
(`centre_curvature_le_of_initialGeometry_gen`) bounds `|Rm|` on `[Tᵢ - 2τ, Tᵢ]` near `chart w`;
with Shi's local estimates, the flows there subconverge smoothly up to the final time, and the
limit is flat at the times `[-2τ, -τ']` for every `τ' > 0` (past smallness), hence at `0` by
continuity. 150–250 lines over the pseudolocality and compactness producers.

*Refute verdict.* Not vacuous, and not trivial: the binder is a consequence of the context
(the closure proves it), so the content is the final-window smallness. `τ` is chosen after `V`
and `η`, before `j`. The axis: `V` may come within distance `≈ 1` of the axis, so the
pseudolocality scale `r` depends on `V`; pseudolocality from `tᵢ` alone does not reach `Tᵢ`. -/
def WeakBckwdsDevForwardSlabFinalWindowStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R) →
  ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
  x₀ ∈ L.sector θ₀ → Tendsto z atTop (𝓝 x₀) →
  (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧ L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
  (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η) →
  ∀ V : Set L.Limit, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
    closure V ⊆ L.sector θ₀ →
  (∀ V' : Set L.Limit, IsOpen V' → IsPreconnected V' → x₀ ∈ V' → IsCompact (closure V') →
    closure V' ⊆ L.sector θ₀ → ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 → ∀ η : ℝ, 0 < η →
    ∀ᶠ j in atTop, ∀ w ∈ closure V', w ∈ L.domain (ξ j) ∧
      ∀ s ∈ Icc (t (L.subsequence (ξ j))) ((X (L.subsequence (ξ j))).time + t₂),
        weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ η) →
  ∀ η : ℝ, 0 < η → ∃ τ ∈ Ioo (0 : ℝ) 1, ∀ᶠ j in atTop, ∀ w ∈ closure V,
    ∀ s ∈ Icc ((X (L.subsequence (ξ j))).time - τ) (X (L.subsequence (ξ j))).time,
      weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ η

/-! ## The past slab -/

/-- **The past slab along a further subsequence**, over children 2, 3a, 3b and Lane C's proved
9a-2. For windows `D > 1` along `L.subsequence ∘ ξ` and `t₂ ∈ (-1, 0)`, along a further
subsequence the curvature is eventually `≤ η` on `[tᵢ, Tᵢ + t₂]` over the chart images of
`closure V`. -/
theorem weakBckwdsDevForwardSlab_pastCore
    (h2 : WeakBckwdsDevFlatLimitChartsStatement.{u} E)
    (h3a : WeakBckwdsDevForwardSlabAnchorStatement.{u} E)
    (h3b : WeakBckwdsDevForwardSlabCaptureStatement.{u} E)
    {n : ℕ} (hdim : Module.finrank ℝ E = n) (h2n : 2 ≤ n) {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (ht : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (L : SplitConeLimitGen n (n - 2) 1 X y t)
    {Rd : ℝ} {x' : ∀ i, (X i).data.M}
    (hdist : ∀ᶠ i in atTop,
      weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ Rd)
    {ξ : ℕ → ℕ} (hξ : StrictMono ξ) {θ₀ : L.Link} {x₀ : L.Limit} {z : ℕ → L.Limit}
    (hsec : x₀ ∈ L.sector θ₀) (hz : Tendsto z atTop (𝓝 x₀))
    (hch : ∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧
      L.chart (ξ j) (z j) = x' (L.subsequence (ξ j)))
    (hcurv : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
      WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η)
    {V : Set L.Limit} (hVo : IsOpen V) (hVc : IsPreconnected V) (hx₀ : x₀ ∈ V)
    (hcl : IsCompact (closure V)) (hsub : closure V ⊆ L.sector θ₀)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) {t₂ : ℝ} (ht₂ : t₂ ∈ Ioo (-1 : ℝ) 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ k in atTop, ∀ w ∈ closure V,
      ∀ s ∈ Icc (t (L.subsequence (ξ (φ k)))) ((X (L.subsequence (ξ (φ k)))).time + t₂),
        weakBckwdsDevRmNorm (X (L.subsequence (ξ (φ k)))) s (L.chart (ξ (φ k)) w) ≤ η := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have htol := (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨φ, hφ, Rf, C, hlim⟩ :=
    limitRowSubseqSlabLimit Y (weakBckwdsDevSlabRows h L hξ hD) htol id strictMono_id
  obtain ⟨M, hM⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-3)
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := LimitRowSpacetimeMapsAlong''.nonempty_toPrime
    (limitRowSpacetimeWholeSequence' (E := E) Y (weakBckwdsDevSlabRows h L hξ hD) htol
      (id ∘ φ) Rf C hlim (-3) M hlt hS hI hIn hcompat fun σ hσ' => by
        obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (weakBckwdsDevSlabRows h L hξ hD) htol
          (id ∘ φ) Rf C hlim (-3) M hlt hS hI hIn hcompat σ hσ'
        exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
          hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩)
  -- the anchor (child 3a)
  obtain ⟨κ, hκ, c₀, q₀, s₀, hs₀, hs₀m, hconv⟩ := h3a n hdim h2n Y _ _ _ _ _ _
    (h.comp (L.strictMono.comp hξ).tendsto_atTop) hD Rd (fun j => x' (L.subsequence (ξ j)))
    (hσ.eventually hdist) hcurv (id ∘ φ) Rf C hlim
  -- the capture (child 3b)
  obtain ⟨N, c, a, b, K, hint, hb0, hK, hKstar, hKchart, hcov⟩ :=
    h3b n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv V hVo hVc
      hx₀ hcl hsub hD (id ∘ φ) Rf C hlim M hlt hS hI hIn hcompat Dg κ hκ c₀ q₀ s₀ hs₀ hs₀m
      hconv t₂ ht₂
  -- flatness (child 2) and Lane C's 9a-2 on each piece
  have hsm : ∀ m, ∀ᶠ k in atTop, ∀ y' ∈ K m,
      Real.sqrt (normSq0S ((weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) k)).S.base.metric
          ((weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) k)).T + (y'.time : ℝ)))
        (Dg.map k y') 4
        ((weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) k)).S.base.rm04
          ((weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) k)).T + (y'.time : ℝ)) (Dg.map k y')))
        ≤ η := fun m =>
    limitRowFlatImageCurvatureSmall Y (weakBckwdsDevSlabRows h L hξ hD) htol (id ∘ φ) Rf C hlim
      (-3) M hlt hS hI hIn hcompat Dg (c m) (a m) (b m) (hint m)
      (fun s hs q' => h2 n hdim h2n Y _ _ _ _ _ _ (h.comp (L.strictMono.comp hξ).tendsto_atTop)
        hD (id ∘ φ) Rf C hlim (c m) s (hint m hs) (by linarith [hs.2, hb0 m]) q')
      (K m) (hK m) (hKstar m) (hKchart m) η hη
  have hall := Filter.eventually_all.2 hsm
  refine ⟨fun k => (id ∘ φ) (κ k), (strictMono_id.comp hφ).comp hκ, ?_⟩
  filter_upwards [hcov, hκ.tendsto_atTop.eventually hall] with k hk hk2 w hw s hs'
  obtain ⟨m, y', hy'K, hy't, hy'map⟩ := hk w hw s hs'
  have hb := hk2 m y' hy'K
  have e : (weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) (κ k))).T + (y'.time : ℝ) = s := by
    rw [hy't]
    change (X (L.subsequence (ξ ((id ∘ φ) (κ k))))).time + _ = _
    ring
  rw [e] at hb
  change Real.sqrt (normSq0S ((X (L.subsequence (ξ ((id ∘ φ) (κ k))))).data.S.base.metric s)
    (Dg.map (κ k) y') 4
    ((X (L.subsequence (ξ ((id ∘ φ) (κ k))))).data.S.base.rm04 s (Dg.map (κ k) y'))) ≤ η at hb
  rw [hy'map] at hb
  exact hb

/-! ## The closure -/

/-- **`WeakBckwdsDevForwardSlabStatement` (3A) over children 2, 3a, 3b and 4.** The past slab
`[tᵢ, Tᵢ + t₂]` for every admissible `V'` by the sub-subsequence principle over
`weakBckwdsDevForwardSlab_pastCore` (the chart domains by `exhausts`); the final window
`[Tᵢ - τ, Tᵢ]` by child 4; `tᵢ ≤ Tᵢ - 1 < Tᵢ - τ` joins them. -/
theorem weakBckwdsDevForwardSlab_of_children
    (h2 : WeakBckwdsDevFlatLimitChartsStatement.{u} E)
    (h3a : WeakBckwdsDevForwardSlabAnchorStatement.{u} E)
    (h3b : WeakBckwdsDevForwardSlabCaptureStatement.{u} E)
    (h4 : WeakBckwdsDevForwardSlabFinalWindowStatement.{u} E) :
    WeakBckwdsDevForwardSlabStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub
  have hpast : ∀ V' : Set L.Limit, IsOpen V' → IsPreconnected V' → x₀ ∈ V' →
      IsCompact (closure V') → closure V' ⊆ L.sector θ₀ → ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 →
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ w ∈ closure V', w ∈ L.domain (ξ j) ∧
        ∀ s ∈ Icc (t (L.subsequence (ξ j))) ((X (L.subsequence (ξ j))).time + t₂),
          weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ η := by
    intro V' hV'o hV'c hx₀' hcl' hsub' t₂ ht₂ η hη
    have hdom : ∀ᶠ j in atTop, closure V' ⊆ L.domain (ξ j) :=
      hξ.tendsto_atTop.eventually (L.exhausts _ hcl')
    have hrm : ∀ᶠ j in atTop, ∀ w ∈ closure V',
        ∀ s ∈ Icc (t (L.subsequence (ξ j))) ((X (L.subsequence (ξ j))).time + t₂),
          weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ η := by
      refine eventually_of_forall_strictMono_subseq fun κ₀ hκ₀ => ?_
      have hσ0 : Tendsto (fun k => L.subsequence (ξ (κ₀ k))) atTop atTop :=
        (L.strictMono.comp (hξ.comp hκ₀)).tendsto_atTop
      obtain ⟨N₀, hN₀⟩ :=
        eventually_atTop.mp (hσ0.eventually (h.window_tendsto.eventually_gt_atTop 1))
      have hshift : StrictMono fun k => κ₀ (k + N₀) := fun a b hab => hκ₀ (by omega)
      have hshiftT : Tendsto (fun k => κ₀ (k + N₀)) atTop atTop := hshift.tendsto_atTop
      obtain ⟨φ, hφ, hev⟩ := weakBckwdsDevForwardSlab_pastCore h2 h3a h3b hdim h2n h ht L
        hdist (hξ.comp hshift) hsec (hz.comp hshiftT) (hshiftT.eventually hch)
        (fun η hη => hshiftT.eventually (hcurv η hη)) hV'o hV'c hx₀' hcl' hsub'
        (fun k => hN₀ (k + N₀) (by omega)) ht₂ hη
      exact ⟨fun k => φ k + N₀, fun a b hab => Nat.add_lt_add_right (hφ hab) N₀, hev⟩
    filter_upwards [hdom, hrm] with j hj1 hj2 w hw
    exact ⟨hj1 hw, hj2 w hw⟩
  intro η hη
  obtain ⟨τ, hτ, hfin⟩ := h4 n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec
    hz hch hcurv V hVo hVc hx₀ hcl hsub hpast η hη
  have hp := hpast V hVo hVc hx₀ hcl hsub (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ η hη
  filter_upwards [hp, hfin] with j hj1 hj2 w hw
  refine ⟨(hj1 w hw).1, fun s hs => ?_⟩
  by_cases hsτ : s ≤ (X (L.subsequence (ξ j))).time + -τ
  · exact (hj1 w hw).2 s ⟨hs.1, hsτ⟩
  · exact hj2 w hw s ⟨by linarith [not_le.mp hsτ], hs.2⟩

end RicciFlow.Bamler.Structure
