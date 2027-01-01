/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabCaptureStatic
import RicciFlow.Bamler.Structure.LimitRowRegularScaleStatements

/-! # Child 3b-1′ of the capture, the slice identification, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7240–7242 and 7292–7294; Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 9.30 and
`Thm_smooth_convergence` (Theorem 9.31 (a), (c)).

`weakBckwdsDevCaptureSliceAnchor_of_children` proves the frozen
`WeakBckwdsDevCaptureSliceAnchorStatement` (3b-1′, `WeakBckwdsDevForwardSlabCaptureStatic.lean`)
over two open children:

* **floor** `WeakBckwdsDevSliceChartFloorStatement` (row side, no limit flow): the chart images
  `chart w`, `w ∈ closure V`, carry uniform floors `r_Rm ≥ ρ`, `f ≤ ρ⁻¹` at the slice time
  `tᵢ`. This is step (i) of 3b-1, read from `SplitConeLimitGen` (`metric_converges`,
  `potential_converges`, `cone_potential`) on a compact neighbourhood of `closure V` in the open
  sector;
* **capture** `LimitRowFloorSliceCaptureStatement` (limit side): for glued maps along the whole
  sequence, row points with the floors `ρ` at ages `sₖ ∈ [1, 2]`, `sₖ → a`, are eventually
  `Dg.map k` of points of one compact `Q ⊆ ℛ*` at the relative times `-sₖ`. This is the
  varying-age, uniform form of `LimitRowWindowFloorCaptureStatement'`
  (`CodimTwoWindowCaptureClean.lean`): Lane C's subconvergence and compact capture
  (`limitRowRegularScaleSubconverge'`, `LimitRowRegularScaleLimitCompactStatement'`), the window
  inclusion `ℛ ⊆ ℛ*` (`limitRowRegularStar`), and Theorem 9.31(c) for the maps `Dg`.

The anchor (`hconv`) is not read: the floors at `chart w` come from the cone convergence of
`L` at the slices, not from the anchor, and the capture child carries the limit side.

**Where the difficulty sits.** `Dg : LimitRowSpacetimeMapsAlong'` has no clause tying `Dg.map`
to the correspondence `C` (that clause is `point_tendsto` of `LimitRowSpacetimeMapsAlong''`,
which the consumer `weakBckwdsDevForwardSlab_of_sliceChildren` holds and forgets through
`nonempty_toPrime`). Any capture of row points by `Dg.map` therefore passes through Theorem
9.31(c) for arbitrary glued maps, which is the capture child.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis is a binder of any statement
here; neither `ℛ = ℛ*` nor `ℛ* ⊆ ℛ` is assumed.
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
/-- **Child (floor): uniform regular-scale floors at the chart images of `closure V`** (Bamler
III, lines 7240–7242; step (i) of 3b-1). For rows satisfying (i)–(v), slices `tᵢ` with
`Tᵢ - tᵢ ∈ [1, 2]`, the cone limit `L`, a set `V` with compact closure in the open sector over
`θ₀` and windows `D > 1` along `L.subsequence ∘ ξ`: there is `ρ > 0` such that eventually in `j`
every `chart w`, `w ∈ closure V`, has `r_Rm ≥ ρ` and pole-kernel potential `f ≤ ρ⁻¹` at the slice
time `tᵢ = Tᵢ - (Tᵢ - tᵢ)` (`i = L.subsequence (ξ j)`).

*Why true (route).* `closure V` is compact in the open sector, so a compact neighbourhood `K` of
it in the sector exists; eventually `K ⊆ L.domain` (`exhausts`). `potential_converges` and
`cone_potential` bound `f` at `chart w` by `W∞ + max_K (r² + |y|²)/(4 age) + 1`.
`metric_converges` on `[tᵢ - η, tᵢ + η] × K` gives `|Rm| ≤ 1` there for large `i` (the cone
metric is flat off the vertex), and the chart is a near-isometric open embedding on `K`, so a row
ball of a fixed radius about `chart w` stays in `chart K`; hence `r_Rm ≥ ρ` with
`ρ ≤ min(√η, dist(closure V, ∂K)/2, 1)`. The kernel slab starts at `Tᵢ - D(i) → -∞`.

*Refute verdict.* Not vacuous: static flat rows, `L` the flat limit, `r_Rm = ∞`, `f` the
Gaussian potential, bounded on compacta. Near the axis: `closure V` is compact inside the
sector, which excludes the vertex, so the floors do not degenerate. Time edges: the ages are in
`[1, 2]` and the slab reaches below `tᵢ - 1` eventually (`D → ∞`), so the parabolic window of
`r_Rm` at `tᵢ` lies in the slab. Not trivial: `closure V ∋ x₀` when `V` is nonempty. -/
def WeakBckwdsDevSliceChartFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ,
  ∀ (θ₀ : L.Link) (V : Set L.Limit), IsCompact (closure V) → closure V ⊆ L.sector θ₀ →
  ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ w ∈ closure V,
      (weakBckwdsDevSlabRows h L hξ hD j).RegularScaleFloor'
        ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j))) ρ (L.chart (ξ j) w)

variable (E) in
/-- **Child (capture): floor row points at the slices are glued images of one compact subset of
`ℛ*`** (Bamler II Definition 9.30 and Theorem 9.31(a), (c)). Along an `𝔽`-limit `(φ, R, C)` of
limit rows with tolerances tending to `0`, the window `(-3, 0)` with its `Setting`, glued maps
`Dg` along the whole sequence, `ρ > 0` and ages `sₖ ∈ [1, 2]` with `sₖ → a`: there is a compact
`Q ⊆ ℛ*` of points at times in `[-2, -1]` such that eventually in `k` every row point `x` of
`Z (φ k)` with `r_Rm ≥ ρ`, `f ≤ ρ⁻¹` at `Tₖ - sₖ` is `Dg.map k y` for some `y ∈ Q` with
`t(y) = -sₖ`.

*Why true (route).* Within-`C` limits of such floor sequences lie in one compact `K` of the slice
manifold at `-a` (Lane C's `LimitRowRegularScaleLimitCompactStatement'`), at a window time, so
in `ℛ*` (`limitRowRegularStar`). Take `Q` the chart slab of a compact neighbourhood of `K` over
the times `[-2, -1] ∩ [-a - η, -a + η]`. If the claim failed along a subsequence, the escaping
floor points would subconverge within `C` (`limitRowRegularScaleSubconverge'`) to a point of
`K`, and Theorem 9.31(c) for the glued maps (preimages of points converging within `C` to a
point of `ℛ*` converge to it) would put them eventually in `Dg.map k (Q)`. This is
`LimitRowWindowFloorCaptureStatement'` uniformly in the sequence and with varying ages. The last
step is the substantial one: `Dg` carries no `point_tendsto` clause, so 9.31(c) must be read off
the fields of `Dg` (metrics, time vector, pole density, two-point kernel) for arbitrary glued
maps, as the docstring of `LimitRowWindowFloorCaptureStatement'` describes.

*Refute verdict.* Not vacuous: static flat rows with `Dg` the identity coordinates; the floor
`f ≤ ρ⁻¹` bounds the distance to the pole, so `Q` a closed ball times `[-2, -1]` works. Twisting
`Dg.map k` by flow isometries of the rows fixing the pole keeps every field and the floors, so a
fixed `Q` must cover isometry orbits; it does, the orbits of a compact floor region being
compact. Near the axis: `r_Rm ≥ ρ` keeps floor points, and their limits, a definite distance from
the singular set. Time edges: `-sₖ ∈ [-2, -1] ⊆ (-3, 0)`, a window time, never the slice `0`.
Not equivalent to forward persistence or to an endpoint radius floor: only the slice times
`-sₖ` are read. -/
def LimitRowFloorSliceCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ M : ℕ, (∀ k, (Z (φ (k + M))).shiftStart < -3) →
      Setting (limitRowWindow Z φ R M (-3)) (limitRowWindowCorrespondence Z φ R C M (-3))
        (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M (-3) o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M (-3) o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M (-3)))
        (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M (-3) hI hIn hcompat id),
      ∀ (a ρ : ℝ), 0 < ρ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
        (∀ k, s k ∈ Icc (1 : ℝ) 2) →
        ∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧
          Q ⊆ limitRowStar Z φ R C M (-3) hI hIn hcompat ∧
          (∀ y' ∈ Q, (y'.time : ℝ) ∈ Icc (-2 : ℝ) (-1)) ∧
          ∀ᶠ k in atTop, ∀ x : (Z (φ k)).M, (Z (φ k)).RegularScaleFloor' (s k) ρ x →
            ∃ y' ∈ Q, (y'.time : ℝ) = -s k ∧ Dg.map k y' = x

/-! ## The closure -/

/-- **3b-1′ over the floor and capture children.** The floor child gives `ρ` and, eventually
in `j`, the floors at every `chart w`, `w ∈ closure V`, at the age `Tᵢ - tᵢ`; the capture child
along the ages `Tᵢ - tᵢ → L.age` (indices `i = L.subsequence (ξ (φ k))`) gives one compact
`Q ⊆ ℛ*` and, eventually in `k`, preimages at the time `-(Tᵢ - tᵢ) = tᵢ - Tᵢ`. Both eventual
statements are read at the index `κ k`. Conditional on both children. -/
theorem weakBckwdsDevCaptureSliceAnchor_of_children
    (hfl : WeakBckwdsDevSliceChartFloorStatement.{u} E)
    (hcap : LimitRowFloorSliceCaptureStatement.{u} E) :
    WeakBckwdsDevCaptureSliceAnchorStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L _ _ _ ξ hξ θ₀ _ _ _ _ _ _ V _ _ _ hcl hsub hD φ R
    C hlim M hlt hS hI hIn hcompat Dg κ hκ _ _ _ _
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨ρ, hρ, hev⟩ := hfl n hdim h2n Y X D ε y U ψ h t ht L ξ hξ θ₀ V hcl hsub hD
  have hφ : StrictMono φ := hlim.1
  have hage : Tendsto (fun k => (X (L.subsequence (ξ (φ k)))).time -
      t (L.subsequence (ξ (φ k)))) atTop (𝓝 L.age) :=
    L.age_converges.comp (hξ.comp hφ).tendsto_atTop
  obtain ⟨Q, hQc, hQs, hQt, hQev⟩ := hcap Y (weakBckwdsDevSlabRows h L hξ hD) htol φ R C hlim
    M hlt hS hI hIn hcompat Dg L.age ρ hρ _ hage (fun k => ht _)
  refine ⟨Q, hQc, hQs, hQt, ?_⟩
  filter_upwards [hκ.tendsto_atTop.eventually (hφ.tendsto_atTop.eventually hev),
    hκ.tendsto_atTop.eventually hQev] with k h1 h2 w hw
  obtain ⟨y', hy'Q, hy't, hy'm⟩ := h2 _ (h1 w hw)
  exact ⟨y', hy'Q, by rw [hy't]; ring, hy'm⟩

end RicciFlow.Bamler.Structure
