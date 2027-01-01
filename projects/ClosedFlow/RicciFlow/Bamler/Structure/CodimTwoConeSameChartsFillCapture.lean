/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsTransferCapture
import RicciFlow.Bamler.Structure.RowSliceGenGlueAlongTendstoProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # The capture child over an at-age capture and a uniform static extension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935, the static cone region at line 5917); Bamler II, Theorems 9.31 and 9.58.

`codimTwoConeSameChartsPatchCapture_of_children` proves the capture child
`CodimTwoConeSameChartsPatchCaptureStatementGen E n` over two named children:

* `CodimTwoConeSameChartsAgeCaptureStatementGen E n` (**capture at age `a₀`**, analytic): the
  capture with a regular chart `c` that only has `-a₀` interior to its times, no `ℛ*` clause,
  and with `θ_k(U) ⊆ V` eventually.
* `CodimTwoRegularChartStaticExtendUniformStatementGen E n` (**the static cone region**,
  line 5917): the uniform form of the existing open child
  `CodimTwoRegularChartStaticExtendStatementGen` (one chart `c₂` over `[-2, -1]` for a whole open
  set `V₀` of chart coordinates instead of a neighbourhood of one point).

The `∂_t`-orbit clause of the capture is **proved**: points of a regular chart at times interior
to its times are regular points, and regular points at window times lie in `ℛ*` by the proved
`limitRowRegularStar` (through `regularPart_subset_limitRowStar_of_regularStar`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Fixed

variable {V W P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Post-composition with a fixed smooth map.** If `θ_k → θ` in `C^∞` on compacta of an open
`U`, the `θ_k` are eventually smooth on `U` and eventually map `U` into an open `O`, `θ` is
smooth on `U` with `θ(U) ⊆ O`, and `τ` is smooth on `O`, then `τ ∘ θ_k → τ ∘ θ`. -/
theorem mapCInfConvergenceOnCompacts_postcomp_fixed {U : Set V} {O : Set W} (hU : IsOpen U)
    (hO : IsOpen O) {θ : ℕ → V → W} {θi : V → W} {τ : W → P}
    (hθ : MapCInfConvergenceOnCompacts U θ θi) (hθk : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (θ k) U)
    (hθm : ∀ᶠ k in atTop, MapsTo (θ k) U O) (hθi : ContDiffOn ℝ ∞ θi U)
    (hmap : MapsTo θi U O) (hτ : ContDiffOn ℝ ∞ τ O) :
    MapCInfConvergenceOnCompacts U (fun k x => τ (θ k x)) (fun x => τ (θi x)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hθk.and hθm)
  have hθ₁ : MapCInfConvergenceOnCompacts U (fun k => θ (k + N₀)) θi :=
    (mapCInfConvergenceOnCompacts_shift_iff U θ θi N₀).mpr hθ
  have hcomp : MapCInfConvergenceOnCompacts U (fun k x => τ (θ (k + N₀) x))
      (fun x => τ (θi x)) :=
    hθ₁.comp_of_finiteDimensional hU hO (mapCInfConvergence_const τ)
      (fun k => (hN₀ (k + N₀) (by omega)).1) hθi (fun _ => hτ) hτ hmap
      (fun k => (hN₀ (k + N₀) (by omega)).2)
  exact (mapCInfConvergenceOnCompacts_shift_iff U (fun k x => τ (θ k x))
    (fun x => τ (θi x)) N₀).mp hcomp

end Fixed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The two children -/

variable (E) in
/-- **Child (capture at age `a₀`; lines 5915–5935, Paper II Theorems 9.31 and 9.58).** The
capture of `CodimTwoConeSameChartsPatchCaptureStatementGen` with a regular chart `c` that has
`-a₀` interior to its times (no condition on `[-2, -1]` and no `ℛ*` clause), and with the patch
maps eventually mapping `U` into `V`.

Why true: as in the docstring of `CodimTwoConeSameChartsPatchCaptureStatementGen`, without the
static region. The chart points over a compact neighbourhood of `z₀` subconverge to points of
`ℛ_{-a₀}` (cone part, `q∞ = s² > 0`); finitely many regular charts with `-a₀` interior to their
times cover this compact family and a Lebesgue number gives one `U` for every subsequence. On a
chart region `Ψ_k(-a₀, ·)` is eventually a diffeomorphism onto an open set containing the chart
points over `U`, so `θ_k = Ψ_k(-a₀, ·)⁻¹ ∘ G₀.chart k b` maps `U` into `V`; both maps are
almost isometries, so the `θ_k` subconverge in `C^∞` (Arzelà–Ascoli) to an isometric
immersion `θ` with `θ(U) ⊆ V`. -/
def CodimTwoConeSameChartsAgeCaptureStatementGen (n : ℕ) : Prop :=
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
          ∀ D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
            (s ∘ ν),
          ∀ z₀ : ConeHalfModel (codimTwoSplitDim n), 0 < z₀.1 →
          ∃ U : Set (ConeHalfModel (codimTwoSplitDim n)),
            IsOpen U ∧ z₀ ∈ U ∧ U ⊆ {z | 0 < z.1} ∧
          ∀ σ : ℕ → ℕ, StrictMono σ → ∃ μ : ℕ → ℕ, StrictMono μ ∧
          ∃ (c : R.flow.RegularChart)
            (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
            c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier ∧ -a₀ ∈ interior c.times ∧
          ∃ V : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen V ∧ V ⊆ c'.target ∧
          ∃ (θ : ℕ → ConeHalfModel (codimTwoSplitDim n) → EuclideanSpace ℝ (Fin c.dim))
            (θi : ConeHalfModel (codimTwoSplitDim n) → EuclideanSpace ℝ (Fin c.dim)),
            ContDiffOn ℝ ∞ θi U ∧ MapsTo θi U V ∧ MapCInfConvergenceOnCompacts U θ θi ∧
            (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (θ k) U) ∧ (∀ᶠ k in atTop, MapsTo (θ k) U V) ∧
            ∀ᶠ k in atTop, ∀ z ∈ U, ∃ h : -a₀ ∈ c.times,
              G₀.chart (ν (σ (μ k))) b z = lrstSliceRead (D.map (σ (μ k))) c c' (-a₀) h (θ k z)

variable (E) in
/-- **Child (the static cone region, uniformly; Bamler III line 5917 and the Claim of line
5926 with `Thm_limit_from_almost_cone`, lines 5742–5776; Paper II, Definition 9.11 and Theorem
9.12(a)).** The uniform form of `CodimTwoRegularChartStaticExtendStatementGen`: for `a ∈ (1, 2)`,
a regular chart `c` of the limit with `-a` interior to its times, an atlas chart `c'` of `c` and
an **open set** `V₀ ⊆ c'.target`, there are one regular chart `c₂` whose times contain
`[-2, -1]` in their interior, an atlas chart `c₂'` of `c₂` and a smooth `τ : V₀ → V₂ ⊆ c₂'.target`
with `c(c'⁻¹ v, -a) = c₂(c₂'⁻¹ (τ v), -a)` on `V₀`. (Taking `V₀` a small neighbourhood of a point
gives the pointwise child.)

Why true. The limit is static (`ℛ = (M'∞ × ℝ^{n-1}) × ℝ₋` with time-independent Ricci-flat
metric, line 5917). So `B = c(c'⁻¹ V₀, -a)`, open in `ℛ_{-a}`, flows along `∂_t` to
`B × (-3, 0) ⊆ ℛ`; with the carrier `V₀` (an open subset of `ℝ^{c.dim}`, its inclusion an atlas
chart), the static metric `(c'⁻¹)^* g'_{-a}` and the flow map, this is a regular chart `c₂` with
times `(-3, 0) ⊇ [-2, -1]`, and `τ` is the inclusion. -/
def CodimTwoRegularChartStaticExtendUniformStatementGen (n : ℕ) : Prop :=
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
      ∀ a ∈ Ioo (1 : ℝ) 2, ∀ (c : R.flow.RegularChart)
        (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
        c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
        ∀ h : -a ∈ c.times, -a ∈ interior c.times →
        ∀ V₀ : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen V₀ → V₀ ⊆ c'.target →
        ∃ (c₂ : R.flow.RegularChart)
          (c₂' : OpenPartialHomeomorph c₂.Carrier (EuclideanSpace ℝ (Fin c₂.dim))),
          c₂' ∈ atlas (EuclideanSpace ℝ (Fin c₂.dim)) c₂.Carrier ∧
          Icc (-2 : ℝ) (-1) ⊆ interior c₂.times ∧
          ∃ (V₂ : Set (EuclideanSpace ℝ (Fin c₂.dim)))
            (τ : EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c₂.dim)),
            IsOpen V₂ ∧ V₂ ⊆ c₂'.target ∧ ContDiffOn ℝ ∞ τ V₀ ∧ MapsTo τ V₀ V₂ ∧
            ∀ v' ∈ V₀, ∃ h₂ : -a ∈ c₂.times,
              c.toSpaceTime (c'.symm v', ⟨-a, h⟩) = c₂.toSpaceTime (c₂'.symm (τ v'), ⟨-a, h₂⟩)

/-! ## The orbit clause -/

/-- **Regular-chart points at interior chart times in the window lie in `ℛ*`**, by the proved
`limitRowRegularStar`. -/
theorem regularChart_mem_limitRowStar [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))}
    (hRC : IsBadRowSlabLimit X φ R C) {w : ℝ} {M : ℕ}
    (hS : Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
      (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w))
    (c : R.flow.RegularChart) (y : c.Carrier) {t : ℝ} (h : t ∈ c.times)
    (hint : t ∈ interior c.times) (hwt : t ∈ Ioo w 0) :
    c.toSpaceTime (y, ⟨t, h⟩) ∈
      limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat := by
  have hreg : c.toSpaceTime (y, ⟨t, h⟩) ∈ R.flow.regularPart :=
    ⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hint), ⟨(y, ⟨t, h⟩), rfl⟩⟩
  exact regularPart_subset_limitRowStar_of_regularStar (limitRowRegularStar E) htol
    (isLimitRowSlabLimit_of_isBadRowSlabLimit hRC) hS hI hIn hcompat hreg hwt

/-! ## The assembly -/

/-- **The capture child over the at-age capture and the uniform static extension.** -/
theorem codimTwoConeSameChartsPatchCapture_of_children {n : ℕ}
    (hage : CodimTwoConeSameChartsAgeCaptureStatementGen.{u} E n)
    (hext : CodimTwoRegularChartStaticExtendUniformStatementGen.{u} E n) :
    CodimTwoConeSameChartsPatchCaptureStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ b w hw M hlt hS
    hI hIn hcompat ν hν D z₀ hz₀
  obtain ⟨U, hUo, hzU, hUs, hcap⟩ := hage hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs
    Link a₀ ha₀ G₀ b w hw M hlt hS hI hIn hcompat ν hν D z₀ hz₀
  refine ⟨U, hUo, hzU, hUs, fun σ hσ => ?_⟩
  obtain ⟨μ, hμ, c, c', hc', hint, V, hV, hVt, θ, θi, hθi, hθV, hθ, hθk, hθm, hchart⟩ :=
    hcap σ hσ
  have h0 : -a₀ ∈ c.times := interior_subset hint
  obtain ⟨c₂, c₂', hc₂', hI2, V₂, τ, hV₂, hV₂t, hτ, hτV, hτe⟩ :=
    hext hE Y X y δ htol hδ hsplit hst hss φ R C hRC a₀ ha₀ c c' hc' h0 hint V hV hVt
  refine ⟨μ, hμ, c₂, c₂', hc₂', hI2, V₂, hV₂, hV₂t, fun v _ t ht h => ?_,
    fun k z => τ (θ k z), fun z => τ (θi z), hτ.comp hθi hθV, hτV.comp hθV,
    mapCInfConvergenceOnCompacts_postcomp_fixed hUo hV hθ hθk hθm hθi hθV hτ,
    (hθk.and hθm).mono fun k hk => hτ.comp hk.1 hk.2, ?_⟩
  · exact regularChart_mem_limitRowStar htol hRC hS hI hIn hcompat c₂ _ h (hI2 ht)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · filter_upwards [hchart, hθm] with k hk hm z hz
    obtain ⟨_, he⟩ := hk z hz
    obtain ⟨h₂, he₂⟩ := hτe (θ k z) (hm hz)
    exact ⟨h₂, he.trans (congrArg (D.map (σ (μ k))) he₂)⟩

end RicciFlow.Bamler.Structure
