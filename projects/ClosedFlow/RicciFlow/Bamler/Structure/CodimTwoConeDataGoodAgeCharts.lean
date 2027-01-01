/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeDataGoodAge
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitFourProof
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsClosed
import RicciFlow.Bamler.Structure.ChartBlowupRescaledEquationAssembly
import RicciFlow.Bamler.Structure.SplitRadialConeStructure
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceAlongProved

/-! # The radial cone charts and `hConeLimG` over the cone data at one good age

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5776), `k = n - 1`, `Δ = 1`, in the proof of `Prop_eps_reg_codim_2`
(lines 5915–5935).

Add-only siblings of `codimTwoConeRadialChartsAtAgeGen_of_children`,
`codimTwoConeRadialChartsGen_of_children` (which uses the age `3/2`) and
`codimTwoConeSliceLimitGen_of_sliceAlongForwardReach`, over
`CodimTwoRegularSliceConeDataGoodAgeStatementGen` in place of the frozen every-age cone data:

* `codimTwoConeRadialChartsGoodAgeGen_of_children`: radial cone charts at the good age `a₀`
  (the proof of `codimTwoSliceConeLimitAtAgeGen_of_children` and `toAgeCharts` at `a₀`);
* `codimTwoConeRadialChartsGen_of_goodAge`: the frozen `CodimTwoConeRadialChartsStatementGen`,
  with the age propagation started at `a₀` instead of `3/2`. The propagation statement
  `CodimTwoConeRadialAgePropagationStatementGen` takes an arbitrary `a₀ ∈ (1, 2)` and charts at
  `a₀` only; it never asks for cone data at another age;
* `codimTwoConeSliceLimitGen_of_goodAge`, `codimTwoConeSliceLimitGen_of_sliceAlongGoodAge`:
  `hConeLimG` without the forward reach and the weak left identity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Radial cone charts at one good age** (sibling of
`CodimTwoConeRadialChartsAtAgeStatementGen`): the same binders up to `IsBadRowSlabLimit`, then
one age `a₀ ∈ (1, 2)` (depending on `R`, not on `s`) at which, along any subsequence `s`,
after a further subsequence, there are radial cone charts of a finite nonempty link.

Why true: the frozen every-age statement's argument at the good age of
`CodimTwoRegularSliceConeDataGoodAgeStatementGen` (where `ℛ_{-a₀} ≠ ∅`). -/
def CodimTwoConeRadialChartsGoodAgeStatementGen (n : ℕ) : Prop :=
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
      ∃ a ∈ Ioo (1 : ℝ) 2, ∀ s : ℕ → ℕ, StrictMono s →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Link : Type) (_ : Fintype Link), Nonempty Link ∧
          Nonempty (CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s (ψ i))) Link a)

/-- **Radial cone charts at the good age over the good-age cone data and the cone theorem**
(the proofs of `codimTwoSliceConeLimitAtAgeGen_of_children` and
`codimTwoConeRadialChartsAtAgeGen_of_sliceConeLimit` at `a₀`). -/
theorem codimTwoConeRadialChartsGoodAgeGen_of_children {n : ℕ}
    (hA : CodimTwoRegularSliceConeDataGoodAgeStatementGen.{u} E n)
    (hB : SplitRadialConeStructureStatement.{u} n) :
    CodimTwoConeRadialChartsGoodAgeStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC
  obtain ⟨a, ha, hA'⟩ := hA hE Y X y δ htol hδ hsplit hst hss φ R C hRC
  refine ⟨a, ha, fun s hs => ?_⟩
  by_cases hn : n ≤ 1
  · exact ((X 0).not_finrank_le_one hE hn).elim
  have h2 : 2 ≤ n := by omega
  obtain ⟨ψ₁, hψ₁, N, _, _, _, _, _, g, L, hNe, hcap, hdata⟩ := hA' s hs
  have hφ' : StrictMono fun i => φ (s (ψ₁ i)) := (hRC.1.comp hs).comp hψ₁
  have ht : -a < 0 := by linarith [ha.1]
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨ψ₂, hψ₂, yinf, hyinf, hgram, hhess, -⟩ :=
    limitFromStrongSplitting (k := codimTwoSplitDim n) (by rw [hE]; exact h2) Y
      (fun i => (X i).toLimitRow) y htol hsplit _ hφ' (-a) ht n N g hE.symm L
  obtain ⟨ψ₃, hψ₃, q, hq, henergy, hqhess⟩ :=
    codimTwoAlmostConeSliceAlong hE htol hδ hsplit hst hss hφ' ha L hψ₂ hyinf
  have hχ : StrictMono (ψ₂ ∘ ψ₃) := hψ₂.comp hψ₃
  have hyχ := hyinf.comp hψ₃
  obtain ⟨hcomplete, hvol⟩ := hdata (ψ₂ ∘ ψ₃) hχ yinf q hyχ hq
  have hc : 0 < (4 * a)⁻¹ := by have := ha.1; positivity
  obtain ⟨Link, hfin, hne, Θ, hΘs, hΘi, hΘg, hΘq, hΘy, hΘsurj⟩ :=
    hB h2 N g yinf q hyinf.1 hq.1 hgram hhess henergy hqhess hcomplete _ hc hvol hNe
  let _ : Fintype Link := Fintype.ofFinite Link
  let G : CodimTwoSliceConeLimitGen X y (fun i => φ (s (ψ₁ (ψ₂ (ψ₃ i))))) Link a := {
    Carrier := N
    metric := g
    conv := L.subseq hχ
    coord := yinf
    coord_smooth := hyinf.1
    coord_converges := fun j c hc => by
      simp only [sub_eq_add_neg]
      exact hyχ.2 j c hc
    radialLimit := q
    radialLimit_smooth := hq.1
    radial_converges := fun c hc => by
      simp only [sub_eq_add_neg]
      exact hq.2 c hc
    cone := Θ
    cone_smooth := hΘs
    cone_injOn := hΘi
    cone_isometry := hΘg
    cone_radial := hΘq
    cone_coord := hΘy
    capture := fun ρ hρ => sliceConeCapture L hχ (fun j => (hyinf.1 j).continuous) hq hcap
      hΘq hΘy hΘsurj ρ hρ }
  have hψ : StrictMono fun i => ψ₁ (ψ₂ (ψ₃ i)) := hψ₁.comp hχ
  exact ⟨fun i => ψ₁ (ψ₂ (ψ₃ i)), hψ, Link, inferInstance, hne,
    ⟨G.toAgeCharts ((hRC.1.comp hs).comp hψ) htol hsplit ha⟩⟩

/-- **The radial cone charts over the charts at one good age and age propagation**
(`codimTwoConeRadialChartsGen_of_children` with the age `a₀` of the good-age child in place of
`3/2`). -/
theorem codimTwoConeRadialChartsGen_of_goodAge {n : ℕ}
    (hAge : CodimTwoConeRadialChartsGoodAgeStatementGen.{u} E n)
    (hProp : CodimTwoConeRadialAgePropagationStatementGen.{u} E n) :
    CodimTwoConeRadialChartsStatementGen.{u} E n := by
  classical
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs
  obtain ⟨a₀, ha₀, hA'⟩ := hAge hE Y X y δ htol hδ hsplit hst hss φ R C hRC
  obtain ⟨ψ, hψ, Link, hfin, hne, ⟨G₀⟩⟩ := hA' s hs
  have hG : ∀ a ∈ Ioo (1 : ℝ) 2,
      Nonempty (CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s (ψ i))) Link a) :=
    hProp hE Y X y δ htol hδ hsplit hst hss φ R C hRC (s ∘ ψ) (hs.comp hψ) Link a₀ ha₀ G₀
  let F : ∀ i, ℝ → Link → ConeHalfModel (codimTwoSplitDim n) → (X (φ (s (ψ i)))).M :=
    fun i a b => if h : a ∈ Ioo (1 : ℝ) 2 then (hG a h).some.chart i b
      else fun _ => (X (φ (s (ψ i)))).p
  have hF : ∀ a (h : a ∈ Ioo (1 : ℝ) 2), (fun i b => F i a b) = (hG a h).some.chart := by
    intro a h
    funext i b
    simp only [F, h, ↓reduceDIte]
  refine ⟨{
    subseq := ψ
    strictMono := hψ
    Link := Link
    fintype := hfin
    link_nonempty := hne
    chart := F
    chart_local := fun a ha => ?_
    coordinate_converges := fun a ha => ?_
    radial_converges := fun a ha => ?_
    metric_converges := fun a ha => ?_
    exhausts := fun a ha => ?_ }⟩
  · have h := (hG a ha).some.chart_local
    rw [← hF a ha] at h
    exact h
  · have h := (hG a ha).some.coordinate_converges
    rw [← hF a ha] at h
    exact h
  · have h := (hG a ha).some.radial_converges
    rw [← hF a ha] at h
    exact h
  · have h := (hG a ha).some.metric_converges
    rw [← hF a ha] at h
    exact h
  · have h := (hG a ha).some.exhausts
    rw [← hF a ha] at h
    exact h

/-- **The cone family over the good-age cone data** (`codimTwoConeFamilyGen_frontier` with the
good-age sibling in place of the every-age cone data). -/
theorem codimTwoConeFamilyGen_of_goodAge {n : ℕ}
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hData : CodimTwoRegularSliceConeDataGoodAgeStatementGen.{u} E n)
    (hCone : SplitRadialConeStructureStatement.{u} n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n) :
    CodimTwoConeFamilyStatementGen.{u} E n :=
  codimTwoConeFamilyGen_of_children
    (codimTwoConeChartsGen_of_children (codimTwoConeLocalChartsGen_of_radial
      (codimTwoConeRadialChartsGen_of_goodAge
        (codimTwoConeRadialChartsGoodAgeGen_of_children hData hCone)
        (codimTwoConeRadialAgePropagationGen_of_glue hG hCoord hRadT hMet hExh))))
    (codimTwoConeChartMassGen n)

/-- **`hConeLimG` over `hSlice`, the good-age cone data and the four same-chart transfers.** -/
theorem codimTwoConeSliceLimitGen_of_goodAge [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} E n)
    (hData : CodimTwoRegularSliceConeDataGoodAgeStatementGen.{u} E n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n :=
  codimTwoConeSliceLimitGen_of_open_children
    (codimTwoConeFamilyGen_of_goodAge limitRowSpacetimeGlueAlong hData
      (splitRadialConeStructure n) hCoord hRadT hMet hExh)
    (codimTwoConeTightnessGen_frontier limitRowSpacetimeGlueAlong limitRowSpacetimeWholeSequence
      limitRowAlongCapture chartKernelNashLocalU hSlice)
    (codimTwoSliceGradientBoundGen n)

/-- **`hConeLimG` over `hSlice`, the Along children, `RowSplitLarge` and the four same-chart
transfers** (`codimTwoConeSliceLimitGen_of_sliceAlongForwardReach` without the forward reach
and the weak left identity: the cone data is taken at one good age). -/
theorem codimTwoConeSliceLimitGen_of_sliceAlongGoodAge [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} E n)
    (hpot : CodimTwoBadRowGluePotentialAlongStatement.{u} E n)
    (hmass : CodimTwoBadRowSliceMassAlongStatement.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n :=
  codimTwoConeSliceLimitGen_of_goodAge hSlice
    (codimTwoRegularSliceConeDataGoodAge_of_along
      (codimTwoBadRowSliceConvergenceAlong_of_children hpot hmass) hlarge)
    hCoord hRadT hMet hExh

/-- **`hConeLimG` over `hSlice`, `RowSplitLarge` and the four same-chart transfers**: the Along
convergence is the proved `codimTwoBadRowSliceConvergenceAlong`. -/
theorem codimTwoConeSliceLimitGen_of_sliceLargeGoodAge [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n :=
  codimTwoConeSliceLimitGen_of_goodAge hSlice
    (codimTwoRegularSliceConeDataGoodAge_of_along codimTwoBadRowSliceConvergenceAlong hlarge)
    hCoord hRadT hMet hExh

end RicciFlow.Bamler.Structure
