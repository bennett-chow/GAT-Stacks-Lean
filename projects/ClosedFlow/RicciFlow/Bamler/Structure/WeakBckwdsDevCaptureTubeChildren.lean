/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabCaptureChildren
import RicciFlow.Bamler.Structure.WeakBckwdsDevCaptureTubeUniform
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.CodimTwoWindowCapturePrime
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlueProof

/-! # Child 3b-2 (the forward worldline tube) over the forward chart child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, line
7293 (the limit is static on `ℛ`); Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`,
`Thm_smooth_convergence` (Theorem 9.31 (a),(b)) and Definition 9.11.

`weakBckwdsDevCaptureTube_of_forwardChart` proves the frozen `WeakBckwdsDevCaptureTubeStatement`
(3b-2, `WeakBckwdsDevForwardSlabCaptureChildren.lean`) over one open child:

* **3b-2a** `WeakBckwdsDevCaptureTubeForwardChartStatement` (**forward survival in a chart**):
  every regular point `y` of the limit at a time in `[-2, -1]` is `c(q, t(y))` for a regular
  chart `c` whose interior times contain `[t₁, t₂]` for some `t₁ < t(y)`, for any given
  `t₂ ∈ (-1, 0)`.

The rest is proved:

* `limitRowWorldlineChartCaptureUniform` (`WeakBckwdsDevCaptureTubeUniform.lean`): Lane C's
  proved 9a-1b with the base time quantified after the index;
* `ℛ* ⊆ ℛ` at window times is the proved `limitRowStar_subset_regularPart`, and `ℛ ⊆ ℛ*` at
  window times the proved `limitRowRegularStar`;
* a compactness argument over `Q` (`weakBckwdsDevTubeCovers_of_isCompact`): about each `y ∈ Q`
  the open set `c(int K₀ × (a, t₂))`, `K₀` a small compact neighbourhood of `q` in the chart
  carrier and `a = max t₁ (-5/2)`, is captured by the uniform 9a-1b.

**Completeness.** Only compact neighbourhoods of single carrier points are used (manifolds are
locally compact); no chart ball of arbitrary radius is asked to be compact, so Lane C's 9a-1
(`LimitRowCylinderImageCaptureStatement`) is not bound.

No `Thm214Nash`, `hBoot`, `Box210`, `NoncollapsedRFLimit*` consumer of `hBoot`, all-`φ` or
all-`Δ` hypothesis, and no `ℛ = ℛ*` or `ℛ* ⊆ ℛ` hypothesis, is a binder of any statement here.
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

/-! ## Finite covers of a forward tube by chart pieces -/

section Cover

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A chart piece: a regular chart `c`, a time interval `[a, b]` and a set `K` of space-time
points. -/
structure WeakBckwdsDevTubePiece (F : MetricFlow.{u} I) where
  /-- The regular chart. -/
  c : F.RegularChart
  /-- The lower time. -/
  a : ℝ
  /-- The upper time. -/
  b : ℝ
  /-- The set of space-time points. -/
  K : Set F.SpaceTime

/-- The requirements on one chart piece in the conclusion of 3b-2. -/
def WeakBckwdsDevTubePiece.Good (Star : Set F.SpaceTime) (p : WeakBckwdsDevTubePiece F) :
    Prop :=
  Icc p.a p.b ⊆ interior p.c.times ∧ p.b < 0 ∧ IsCompact p.K ∧ p.K ⊆ Star ∧
    ∀ y' ∈ p.K, ∃ (q' : p.c.Carrier) (s : ℝ) (hs : s ∈ p.c.times), s ∈ Icc p.a p.b ∧
      y' = p.c.toSpaceTime (q', ⟨s, hs⟩)

/-- `S` has its forward tube up to `t₂` captured by finitely many good pieces, eventually in
`k`, through the maps `map k`. -/
def WeakBckwdsDevTubeCovers {β : ℕ → Type*} (map : ∀ k, F.SpaceTime → β k)
    (Star : Set F.SpaceTime) (t₂ : ℝ) (S : Set F.SpaceTime) : Prop :=
  ∃ l : List (WeakBckwdsDevTubePiece F), (∀ p ∈ l, p.Good Star) ∧
    ∀ᶠ k in atTop, ∀ y₁ ∈ S, ∀ σ ∈ Icc (y₁.time : ℝ) t₂,
      ∃ p ∈ l, ∃ y' ∈ p.K, (y'.time : ℝ) = σ ∧ map k y' = map k y₁

/-- **Local covers glue over a compact set.** -/
theorem weakBckwdsDevTubeCovers_of_isCompact {β : ℕ → Type*} {map : ∀ k, F.SpaceTime → β k}
    {Star : Set F.SpaceTime} {t₂ : ℝ} {S : Set F.SpaceTime} (hS : IsCompact S)
    (hloc : ∀ y ∈ S, ∃ W ∈ 𝓝[S] y, WeakBckwdsDevTubeCovers map Star t₂ W) :
    WeakBckwdsDevTubeCovers map Star t₂ S := by
  refine hS.induction_on (p := WeakBckwdsDevTubeCovers map Star t₂)
    ⟨[], fun _ h => by simp at h, Eventually.of_forall fun _ _ h => h.elim⟩
    (fun s t hst ⟨l, hl, hev⟩ => ⟨l, hl, hev.mono fun _ h y hy => h y (hst hy)⟩)
    (fun s t ⟨l, hl, hev⟩ ⟨l', hl', hev'⟩ => ⟨l ++ l', ?_, ?_⟩) hloc
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hl p hp
    · exact hl' p hp
  · filter_upwards [hev, hev'] with k h1 h2
    rintro y (hy | hy) σ hσ
    · obtain ⟨p, hp, y', hy', hy't, hy'm⟩ := h1 y hy σ hσ
      exact ⟨p, List.mem_append_left _ hp, y', hy', hy't, hy'm⟩
    · obtain ⟨p, hp, y', hy', hy't, hy'm⟩ := h2 y hy σ hσ
      exact ⟨p, List.mem_append_right _ hp, y', hy', hy't, hy'm⟩

/-- **A cover by a list of pieces, indexed by `Fin N`**, in the shape of the conclusion of
3b-2. -/
theorem exists_fin_of_weakBckwdsDevTubeCovers {β : ℕ → Type*} {map : ∀ k, F.SpaceTime → β k}
    {Star : Set F.SpaceTime} {t₂ : ℝ} {S : Set F.SpaceTime}
    (h : WeakBckwdsDevTubeCovers map Star t₂ S) :
    ∃ (N : ℕ) (c : Fin N → F.RegularChart) (a b : Fin N → ℝ) (K : Fin N → Set F.SpaceTime),
      (∀ m, Icc (a m) (b m) ⊆ interior (c m).times) ∧ (∀ m, b m < 0) ∧
      (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ Star) ∧
      (∀ m, ∀ y' ∈ K m, ∃ (q' : (c m).Carrier) (s : ℝ) (hs : s ∈ (c m).times),
        s ∈ Icc (a m) (b m) ∧ y' = (c m).toSpaceTime (q', ⟨s, hs⟩)) ∧
      ∀ᶠ k in atTop, ∀ y₁ ∈ S, ∀ σ ∈ Icc (y₁.time : ℝ) t₂,
        ∃ m, ∃ y' ∈ K m, (y'.time : ℝ) = σ ∧ map k y' = map k y₁ := by
  obtain ⟨l, hl, hev⟩ := h
  have hget : ∀ m : Fin l.length, (l.get m).Good Star :=
    fun m => hl _ (List.mem_iff_get.2 ⟨m, rfl⟩)
  refine ⟨l.length, fun m => (l.get m).c, fun m => (l.get m).a, fun m => (l.get m).b,
    fun m => (l.get m).K, fun m => (hget m).1, fun m => (hget m).2.1, fun m => (hget m).2.2.1,
    fun m => (hget m).2.2.2.1, fun m => (hget m).2.2.2.2, ?_⟩
  filter_upwards [hev] with k hk y₁ hy₁ σ hσ
  obtain ⟨p, hp, y', hy', hy't, hy'm⟩ := hk y₁ hy₁ σ hσ
  obtain ⟨m, rfl⟩ := List.mem_iff_get.1 hp
  exact ⟨m, y', hy', hy't, hy'm⟩

end Cover

/-! ## The child -/

variable (E) in
/-- **Child 3b-2a: forward survival of regular points in one chart** (Bamler III, line 7293:
the limit is static on `ℛ`; Bamler II Definition 9.11 and Theorem 9.31(a),(b)). For rows
satisfying (i)–(v), windows `D > 1` along `L.subsequence ∘ ξ`, an `𝔽`-limit `(φ, R, C)` of the
limit rows and the window `(-3, 0)` with its `Setting`: every regular point `y` of `R` at a time
in `[-2, -1]` and every `t₂ ∈ (-1, 0)` admit a regular chart `c`, `q ∈ c.Carrier` and
`t₁ < t(y)` with `[t₁, t₂] ⊆ interior c.times` and `y = c(q, t(y))`.

*Why true (route).* (i) The limit is static on `ℛ`: the rows are `εᵢ`-static at scale `1` on
slabs of length `Dᵢ → ∞`, so the limit is Ricci flat with `∂_t g = 0` on `ℛ`
(`thm1560RicciFlat_of_localCharts_closed` with `limitRowLocalChartsAlong_glue`, as in child 2).
(ii) With Bamler III's static structure (`Thm_limit_from_almost_cone`), `ℛ` is invariant under
`∂_t` up to `0⁻`: `ℛ_{<0} = ℛ_{-1} × (-∞, 0)` with time-independent metric. A small ball `B` of
`ℛ_{t(y)}` about `y` flows along `∂_t` to `B × (t(y) - δ, 0) ⊆ ℛ`, and this flow map is a
regular chart (Definition 9.11, conditions (2)–(5) hold on open subsets of `ℛ` by Theorem 9.12).
The same shape is the open `CodimTwoRegularChartStaticExtendStatementGen` of the codimension-two
programme. Size: beyond 400 lines; it is the forward-survival content of the static limit.

*Refute verdict.* Not vacuous: static flat rows (flat tori), `R` the static flat limit,
`c = ℝⁿ × (-∞, 0)`. No trivial witness: the chart must contain `y` at its own time and its
interior times must reach `t₂`. Junk values: `c.times ⊆ R.times = Iic 0` and `t₂ < 0`, so the
singleton slice at `0` is never in the interior asked. The binders are those of the frozen 3b-2;
without the static rows the claim fails (a regular point whose forward worldline runs into a
singularity before `t₂`). No completeness of any chart is claimed. -/
def WeakBckwdsDevCaptureTubeForwardChartStatement : Prop :=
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
    ∀ y₀ : R.flow.SpaceTime, y₀ ∈ R.flow.regularPart →
      (y₀.time : ℝ) ∈ Icc (-2 : ℝ) (-1) → ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 →
    ∃ (c : R.flow.RegularChart) (q : c.Carrier) (t₁ : ℝ) (hy : (y₀.time : ℝ) ∈ c.times),
      t₁ < y₀.time ∧ Icc t₁ t₂ ⊆ interior c.times ∧ y₀ = c.toSpaceTime (q, ⟨y₀.time, hy⟩)

/-! ## The closure -/

/-- **3b-2 over the forward chart child 3b-2a.** About each `y ∈ Q` (regular, as `ℛ* ⊆ ℛ`), the
chart of 3b-2a over `[a, t₂]`, `a = max t₁ (-5/2) > -3`, has all its chart points in `ℛ*`
(`ℛ ⊆ ℛ*` at window times); with a compact neighbourhood `K₀` of `q`, the uniform 9a-1b gives one
compact `L` capturing `ψ_k c(q', τ)` at every `σ ∈ [τ, t₂]` for `q' ∈ int K₀`, `τ ∈ (a, t₂)`, an
open neighbourhood of `y`. Finitely many such neighbourhoods cover `Q`. Conditional on 3b-2a. -/
theorem weakBckwdsDevCaptureTube_of_forwardChart
    (hfc : WeakBckwdsDevCaptureTubeForwardChartStatement.{u} E) :
    WeakBckwdsDevCaptureTubeStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat Dg Q hQc
    hQs hQt t₂ ht₂
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  refine exists_fin_of_weakBckwdsDevTubeCovers (weakBckwdsDevTubeCovers_of_isCompact hQc ?_)
  intro y₀ hy₀
  have hreg : y₀ ∈ R.flow.regularPart :=
    limitRowStar_subset_regularPart hlim.2.1 hS hI hIn hcompat (hQs hy₀)
  obtain ⟨c, q, t₁, hy, ht₁, hint, hyeq⟩ := hfc n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C
    hlim M hlt hS y₀ hreg (hQt y₀ hy₀) t₂ ht₂
  set a : ℝ := max t₁ (-5 / 2) with ha
  have hya : a < y₀.time := max_lt ht₁ (by linarith [(hQt y₀ hy₀).1])
  have hyt₂ : (y₀.time : ℝ) < t₂ := by linarith [(hQt y₀ hy₀).2, ht₂.1]
  have hat₂ : a ≤ t₂ := by linarith
  have hint' : Icc a t₂ ⊆ interior c.times :=
    (Icc_subset_Icc (le_max_left _ _) le_rfl).trans hint
  have hstar' : ∀ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc a t₂ →
      c.toSpaceTime (q', ⟨s, hs⟩) ∈
        limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat :=
    fun q' s hs hsI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c.isRegularPoint (q', ⟨s, hs⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint' hsI))))
        (show s ∈ Ioo (-3 : ℝ) 0 from
          ⟨by linarith [hsI.1, le_max_right t₁ (-5 / 2 : ℝ)], by linarith [hsI.2, ht₂.2]⟩)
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

/-- **3b over children 3b-1 and 3b-2a.** `WeakBckwdsDevForwardSlabCaptureStatement` from the
slice child 3b-1 and the forward chart child 3b-2a. Conditional on both. -/
theorem weakBckwdsDevForwardSlabCapture_of_slice_forwardChart
    (hsl : WeakBckwdsDevCaptureSliceStatement.{u} E)
    (hfc : WeakBckwdsDevCaptureTubeForwardChartStatement.{u} E) :
    WeakBckwdsDevForwardSlabCaptureStatement.{u} E :=
  weakBckwdsDevForwardSlabCapture_of_children hsl (weakBckwdsDevCaptureTube_of_forwardChart hfc)

end RicciFlow.Bamler.Structure
