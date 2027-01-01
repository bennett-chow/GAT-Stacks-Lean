/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsCoordProof

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # The metric transfer child from the age drift

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorems 9.31 and 9.58.

The metric transfer child `CodimTwoConeSameChartsMetricTransferStatementGen` asks that the
pull-backs by the age-`a₀` charts of the metrics at time `Tᵢ - a` converge to `ds² + |dy|²`.
The pull-backs of the metrics at time `Tᵢ - a₀` do (`G₀.metric_converges`), so the content is
the **age drift** of the metrics at the same points of `Mᵢ`
(`CodimTwoConeSameChartsMetricDriftStatementGen`).

* `coneChartMetricCoord_contDiffOn`: the coordinate expression of a pulled-back metric is
  smooth where the map is smooth;
* `codimTwoConeSameChartsMetricTransfer_of_drift` (headline) and
  `codimTwoConeSameChartsMetricDrift_of_transfer` (the drift child is no stronger).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The coordinate expression `(z, v, w) ↦ g(dψ v, dψ w)` is smooth on `U × V × V` where `ψ`
is smooth on the open set `U`. -/
theorem coneChartMetricCoord_contDiffOn {k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {ψ : ConeHalfModel k → M} {U : Set (ConeHalfModel k)} (hU : IsOpen U)
    (hψ : ContMDiffOn 𝓘(ℝ, ConeHalfModel k) 𝓘(ℝ, E) ∞ ψ U) :
    ContDiffOn ℝ ∞ (coneChartMetricCoord g ψ) (U ×ˢ univ) := by
  have hP := g.contDiffOn_pullback_inner (r := ∞) (s := ∞) le_rfl (by simp) hU hψ
  have h1 := hP.comp contDiffOn_fst (fun q (hq : q ∈ U ×ˢ
    (univ : Set (ConeHalfModel k × ConeHalfModel k))) => hq.1)
  have h2 := h1.clm_apply (contDiff_fst.comp contDiff_snd).contDiffOn
  have h3 := h2.clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn
  exact h3.congr fun q _ => rfl

/-- The Euclidean metric `ds² + |dy|²` of the half-space model is smooth in coordinates. -/
theorem coneEuclideanMetricCoord_contDiff (k : ℕ) :
    ContDiff ℝ ∞ (coneEuclideanMetricCoord k) := by
  unfold coneEuclideanMetricCoord
  exact ((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).mul
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).add
    ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).inner ℝ
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))

variable (E) in
/-- **Child (metric drift; lines 5915–5935, Paper II Theorems 9.31 and 9.58).** Under the
hypotheses of `CodimTwoConeSameChartsMetricTransferStatementGen`, along a further subsequence
`ν ∘ μ` the pull-backs by the **same** age-`a₀` charts of the metrics at times `Tᵢ - a` and
`Tᵢ - a₀` differ by `o(1)` in `C^p` on `K × B₁ × B₁`.

Why true: it follows from the target and `G₀.metric_converges` (both ages have the limit
`ds² + |dy|²`; `codimTwoConeSameChartsMetricDrift_of_transfer`). Directly: on the
`∂_t`-orbits of the chart images (compact subsets of `ℛ*` of the static, Ricci-flat limit)
`D.joint_metric` and `D.time_vector` give `Ricᵢ → 0` in `C^∞`, so `∂_t gᵢ = -2 Ricᵢ → 0`, and
integrating at fixed points of `Mᵢ` between `Tᵢ - a₀` and `Tᵢ - a` gives the drift bound. -/
def CodimTwoConeSameChartsMetricDriftStatementGen (n : ℕ) : Prop :=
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
        ∀ a ∈ Ioo (1 : ℝ) 2,
          ∀ b : Link,
            ∀ K : Set (ConeHalfModel (codimTwoSplitDim n)), IsCompact K → K ⊆ {z | 0 < z.1} →
            ∀ p : ℕ,
          ∀ w : ℝ, w < -2 → ∀ M : ℕ, (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
          Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
            (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
            (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
          ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
            (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
            (hcompat : RegularPartsCompatible
              (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
          ∀ ν : ℕ → ℕ, StrictMono ν →
          LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
            (s ∘ ν) →
          ∃ μ : ℕ → ℕ, StrictMono μ ∧
            MapCPConvergenceOn (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) p
              (fun k q => coneChartMetricCoord ((X (φ (s (ν (μ k))))).S.base.metric
                  ((X (φ (s (ν (μ k))))).T - a)) (G₀.chart (ν (μ k)) b) q -
                coneChartMetricCoord ((X (φ (s (ν (μ k))))).S.base.metric
                  ((X (φ (s (ν (μ k))))).T - a₀)) (G₀.chart (ν (μ k)) b) q)
              (fun _ => 0)

/-- Eventually along `κ`, the metric reads at ages `a` and `a₀` are smooth at the points of
`K × B₁ × B₁`. -/
theorem CodimTwoConeRadialAgeChartsGen.eventually_metric_contDiffAt_pair {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y} {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ}
    {σ : ℕ → ℕ} {Link : Type} [Fintype Link] {a₀ : ℝ}
    (G₀ : CodimTwoConeRadialAgeChartsGen X y σ Link a₀) (a : ℝ) (b : Link)
    {K : Set (ConeHalfModel (codimTwoSplitDim n))}
    (hK : IsCompact K) (hKU : K ⊆ {z | 0 < z.1}) {κ : ℕ → ℕ} (hκ : StrictMono κ) (p : ℕ) :
    ∀ᶠ k in atTop, ∀ q ∈ K ×ˢ (Metric.closedBall (0 : ConeHalfModel (codimTwoSplitDim n)) 1 ×ˢ
        Metric.closedBall (0 : ConeHalfModel (codimTwoSplitDim n)) 1),
      ContDiffAt ℝ p (coneChartMetricCoord ((X (σ (κ k))).S.base.metric ((X (σ (κ k))).T - a))
        (G₀.chart (κ k) b)) q ∧
      ContDiffAt ℝ p (coneChartMetricCoord ((X (σ (κ k))).S.base.metric ((X (σ (κ k))).T - a₀))
        (G₀.chart (κ k) b)) q := by
  filter_upwards [hκ.tendsto_atTop.eventually (G₀.chart_local K hK hKU)] with k hk q hq
  obtain ⟨U, hU, hKU', hsm, -⟩ := hk
  have hq' : q ∈ U ×ˢ (univ : Set (ConeHalfModel (codimTwoSplitDim n) ×
      ConeHalfModel (codimTwoSplitDim n))) := ⟨hKU' hq.1, mem_univ _⟩
  have hn : U ×ˢ (univ : Set (ConeHalfModel (codimTwoSplitDim n) ×
      ConeHalfModel (codimTwoSplitDim n))) ∈ 𝓝 q := (hU.prod isOpen_univ).mem_nhds hq'
  exact ⟨((coneChartMetricCoord_contDiffOn _ hU (hsm b)).contDiffAt hn).of_le
      (by exact_mod_cast le_top),
    ((coneChartMetricCoord_contDiffOn _ hU (hsm b)).contDiffAt hn).of_le
      (by exact_mod_cast le_top)⟩

/-- **The metric transfer child from the metric drift child.** -/
theorem codimTwoConeSameChartsMetricTransfer_of_drift {n : ℕ}
    (hD : CodimTwoConeSameChartsMetricDriftStatementGen.{u} E n) :
    CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b K hK hKU p
    w hw M hM hS hI hIn hcompat ν hν D
  obtain ⟨μ, hμ, hd⟩ := hD hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀
    a ha b K hK hKU p w hw M hM hS hI hIn hcompat ν hν D
  have hκ : StrictMono (ν ∘ μ) := hν.comp hμ
  exact ⟨μ, hμ, mapCPConvergenceOn_of_drift ((G₀.metric_converges b K hK hKU p).comp_subseq hκ)
    hd (fun q _ => (coneEuclideanMetricCoord_contDiff _).contDiffAt.of_le
      (by exact_mod_cast le_top))
    (G₀.eventually_metric_contDiffAt_pair a b hK hKU hκ p)⟩

/-- **The metric drift child is no stronger than the transfer child.** -/
theorem codimTwoConeSameChartsMetricDrift_of_transfer {n : ℕ}
    (hT : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n) :
    CodimTwoConeSameChartsMetricDriftStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b K hK hKU p
    w hw M hM hS hI hIn hcompat ν hν D
  obtain ⟨μ, hμ, hc⟩ := hT hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀
    a ha b K hK hKU p w hw M hM hS hI hIn hcompat ν hν D
  have hκ : StrictMono (ν ∘ μ) := hν.comp hμ
  exact ⟨μ, hμ, mapCPConvergenceOn_drift_of hc
    ((G₀.metric_converges b K hK hKU p).comp_subseq hκ)
    (fun q _ => (coneEuclideanMetricCoord_contDiff _).contDiffAt.of_le
      (by exact_mod_cast le_top))
    (G₀.eventually_metric_contDiffAt_pair a b hK hKU hκ p)⟩

end RicciFlow.Bamler.Structure
