/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSlicePreimageLimitProof
import RicciFlow.Analysis.Manifold.LocalReadSubseqGlue
import RicciFlow.Bamler.MetricFlow.RegularPart

/-! # The local preimage limit by a diagonal argument

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5800–5838 (the points
`(x'_i, t'_i) → x'_∞` within `𝒞`, l.5815), with Bamler II, Theorem 9.31.
`CodimTwoSliceWindowPreimageLocalLimitStatementGen` (`CodimTwoSlicePreimageLimitProof.lean`) is
proved here (`codimTwoSliceWindowPreimageLocalLimit_of_pointSubseq`) over one strictly smaller
child, with the diagonal argument proved generically
(`RicciFlow.Analysis.Manifold.exists_subseq_of_local_subseq`, `LocalReadSubseqGlue.lean`):

* `CodimTwoSlicePreimagePointSubseqStatementGen` (Arzelà–Ascoli near one point,
  Bamler-specific): every `x ∈ N` has an open neighbourhood `O`, fixed before the subsequence,
  such that every subsequence `ψ₀` has a further subsequence `ψ₁` along which the preimages
  `θ_{ψ₀ ψ₁ j}` converge on `O`, pointwise in space-time and through regular-chart reads, to a
  limit in `ℛ*_{-a}` with isometric regular-chart patches.

The limits are unique because they lie in the regular part: the natural topology is `R₁` and a
regular point is inseparable only from itself (`IsRegularPoint.eq_of_inseparable`). The limit
properties are local in the limit (`IsRegularSliceIsometricPatch.congr`,
`LocalReadConvergenceAt.congr`) and survive reindexing (`LocalReadConvergenceAt.reindex`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An isometric regular-chart patch of `ι` at `x` is one of every `ι'` equal to `ι` near `x`. -/
theorem IsRegularSliceIsometricPatch.congr {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {t : ℝ}
    {ι ι' : N → R.flow.SpaceTime} {x : N} (h : IsRegularSliceIsometricPatch g R t ι x)
    (hι : ι =ᶠ[𝓝 x] ι') : IsRegularSliceIsometricPatch g R t ι' x := by
  obtain ⟨c, c', hc', ht, W, V, θ, hW, hxW, hV, hVc, hθ, hθV, hιe, hiso⟩ := h
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hι
  refine ⟨c, c', hc', ht, W ∩ U, V, θ, hW.inter hUo, ⟨hxW, hxU⟩, hV, hVc,
    hθ.mono inter_subset_left, hθV.mono_left inter_subset_left, fun x' hx' => ?_,
    fun x' hx' => hiso x' hx'.1⟩
  obtain ⟨hmem, he⟩ := hιe x' hx'.1
  exact ⟨hmem, (hU x' hx'.2).symm.trans he⟩

/-- In a metric flow, limits of a sequence at regular points are unique. -/
theorem MetricFlow.eq_of_tendsto_regularPart {I : Set ℝ} {F : MetricFlow.{u} I}
    {y₁ y₂ : F.SpaceTime} (h₁ : y₁ ∈ F.regularPart) {u : ℕ → F.SpaceTime}
    (hu₁ : Tendsto u atTop (𝓝 y₁)) (hu₂ : Tendsto u atTop (𝓝 y₂)) : y₁ = y₂ :=
  (IsRegularPoint.eq_of_inseparable h₁ (tendsto_nhds_unique_inseparable hu₁ hu₂)).symm

variable (E) in
/-- **Child (Arzelà–Ascoli near one point; Bamler II Theorem 9.31(a)).** In the situation of
`CodimTwoSliceWindowPreimageLocalLimitStatementGen`, every `x ∈ N` has an open neighbourhood
`O` such that every subsequence `ψ₀` has a further subsequence `ψ₁` and a map
`ι : N → ℛ*_{-a}` with, at every `x' ∈ O`: `θ_{ψ₀ ψ₁ j} x' → ι x'` in the natural topology,
`ι x' ∈ ℛ*`, an isometric regular-chart patch of `ι` at `-a` around `x'`, and `θ_{ψ₀ ψ₁ j} → ι`
through local reads at `x'` (`LocalReadConvergenceAt`).

Why true. Take a compact neighbourhood `K` of `x` and `K' ⊆ ℛ*_{-a}` from the hypothesis on
`θ`. On `K`, `θ_j = (D.map_j|)⁻¹ ∘ L'.chart_j` (`D.injOn` at the common time `-a`), and both
`L'.chart_j` and `D.map_j` (near `K'`) are almost isometric for `g_j(T_j - a)`
(`L'.metric_converges`, `D.slice_metric`); so `θ_j` is almost distance non-increasing from `g`
to `g'_{-a}` along paths, uniformly in `j`. A Lebesgue number of a regular-chart cover of `K'`
(charts with `-a` interior to their times and `c.dim = n`, `D.dim_eq`) gives a radius `ρ`
such that `θ_j` maps the `ρ`-ball `O` around `x` into one chart around `y` whenever
`θ_j x` is near `y`; `O` does not depend on the subsequence. Given `ψ₀`, the compactness of
`K'` in the first countable natural topology gives `ψ₁` with `θ_{ψ₀ ψ₁ j} x → y ∈ K'`. Read in
that chart, the `θ_j` are isometries between `C^∞`-convergent coordinate metrics
(`L'.chart_j^* g_j → g`, `D.map_j^* g_j → g'_{-a}`) with values in a compact set, so all their
derivatives are bounded (`isometryDerivBounds`), and Arzelà–Ascoli
(`exists_common_full_jet_limits`, a diagonal over the orders) gives a further subsequence
converging in `C^∞` on compacta of `O` to an isometry `θ : (O, g) → g'_{-a}`, whose
differential is bijective (equal dimensions). Then `ι = c(c'⁻¹ ∘ θ, -a)` on `O`, the pointwise
limit by continuity of the chart, lies in `K' ⊆ ℛ*` (`K'` is closed in `ℛ`).

Strictly smaller than `CodimTwoSliceWindowPreimageLocalLimitStatementGen`: no common
subsequence for all of `N` (the diagonal argument is proved in
`codimTwoSliceWindowPreimageLocalLimit_of_pointSubseq`). -/
def CodimTwoSlicePreimagePointSubseqStatementGen (n : ℕ) : Prop :=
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
      ∀ (w : ℝ) (M : ℕ), (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
        [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
        (g : SmoothRiemannianMetric (𝓡 n) N)
        (L' : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ i)) (-a) g)
        (D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
          κ), w < -a →
        ∀ θ : ℕ → N → R.flow.SpaceTime, (∀ K : Set N, IsCompact K →
          ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧
            K' ⊆ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat ∧
            (∀ z ∈ K', (z.time : ℝ) = -a) ∧
            ∀ᶠ j in atTop, ∀ x ∈ K, θ j x ∈ K' ∧ θ j x ∈ D.domain j ∧
              L'.chart j x = D.map j (θ j x)) →
        ∀ x : N, ∃ O : Set N, IsOpen O ∧ x ∈ O ∧ ∀ ψ₀ : ℕ → ℕ, StrictMono ψ₀ →
          ∃ ψ₁ : ℕ → ℕ, StrictMono ψ₁ ∧ ∃ ι : N → R.flow.SpaceTime, ∀ x' ∈ O,
            Tendsto (fun j => θ (ψ₀ (ψ₁ j)) x') atTop (𝓝 (ι x')) ∧
            (ι x' ∈ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat ∧
              IsRegularSliceIsometricPatch g R (-a) ι x' ∧
              LocalReadConvergenceAt n (fun j => θ (ψ₀ (ψ₁ j))) ι x')

/-- **The local preimage limit** (`CodimTwoSliceWindowPreimageLocalLimitStatementGen`) over the
pointwise Arzelà–Ascoli child, by the diagonal argument `exists_subseq_of_local_subseq`. -/
theorem codimTwoSliceWindowPreimageLocalLimit_of_pointSubseq {n : ℕ}
    (hP : CodimTwoSlicePreimagePointSubseqStatementGen.{u} E n) :
    CodimTwoSliceWindowPreimageLocalLimitStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
    N _ _ _ _ _ g L' D hwa θ hθ
  have hloc := hP hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ
    a ha N g L' D hwa θ hθ
  obtain ⟨ψ, hψ, ι, hι⟩ := exists_subseq_of_local_subseq θ R.flow.regularPart
    (fun y₁ hy₁ _ _ _ hu₁ hu₂ => MetricFlow.eq_of_tendsto_regularPart hy₁ hu₁ hu₂)
    (fun Θ' ι x => ι x ∈ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat ∧
      IsRegularSliceIsometricPatch g R (-a) ι x ∧ LocalReadConvergenceAt n Θ' ι x)
    (fun _ _ _ h => D.star_subset_regular h.1)
    (fun _ _ _ x h hι => ⟨hι.eq_of_nhds ▸ h.1, h.2.1.congr hι, h.2.2.congr hι⟩)
    (fun _ _ _ _ _ hσ hΘ h => ⟨h.1, h.2.1, h.2.2.reindex hσ hΘ⟩) hloc
  exact ⟨ψ, hψ, ι, fun x => (hι x).2.1, fun x => (hι x).2.2.1,
    localReadConvergence_iff.2 fun x => (hι x).2.2.2⟩

end RicciFlow.Bamler.Structure
