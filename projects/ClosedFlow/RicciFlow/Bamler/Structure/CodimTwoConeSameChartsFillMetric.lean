/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsTransferProof
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsPrimeMetric
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsCoreControl

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # The unprimed metric and exhaustion same-chart transfers

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorems 9.31 and 9.58.

* `LimitRowSpacetimeSliceMetricTransportStatement' E` (**new child**, add-only primed sibling of
  `LimitRowSpacetimeSliceMetricTransportStatement`): the metric transport through **varying**
  patch maps `θ_k → θ` in `C^∞` on compacta of `U`.
* `codimTwoConeSameChartsMetricTransfer_of_capture` (**proved over children**): the frozen
  metric transfer binder `CodimTwoConeSameChartsMetricTransferStatementGen` over the capture
  child `CodimTwoConeSameChartsPatchCaptureStatementGen`, the varying metric transport and the
  existing static-metric child `CodimTwoConeSliceMetricStaticStatementGen`. It mirrors the
  coordinate transfer of `CodimTwoConeSameChartsTransferProof.lean`: on each capture patch the
  age-`a` pull-backs converge to the pull-back of `g'_{-a} = g'_{-a₀}` by `c'⁻¹ ∘ θ`, which is
  Euclidean by `G₀.metric_converges` at age `a₀` and bilinearity; finitely many patches cover
  `K`, with one common subsequence.
* `codimTwoConeSameChartsExhaustionTransfer_of_controls` (**proved over children**): the frozen
  exhaustion transfer binder over the three existing control children
  `CodimTwoConeSameChartsRadiusTransferStatementGen`,
  `CodimTwoConeSameChartsPotentialBoundTransferStatementGen` and
  `CodimTwoConeSameChartsRadialFloorTransferStatementGen`.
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

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (metric transport through varying patch maps; Paper II, Theorem 9.31).** As
`LimitRowSpacetimeSliceMetricTransportStatement`, with patch maps `θ_k → θ` in `C^∞` on compacta
of an open `U` of the half-space model (the `θ_k` eventually smooth, `θ` smooth with
`θ(U) ⊆ V`): the pull-backs of the row metrics at time `T_k + t₂` by `Ψ_k(t₁, ·) ∘ θ_k` converge
in `C^∞` on compacta of `U × E × E` to the pull-back by `c'⁻¹ ∘ θ` of the chart metric at `t₂`.

Why true: as for the fixed-patch statement, `Ψ_k(t₁, ·)^* g_k(T_k + t₂) → g'_{t₂}` in `C^∞` on
compacta of `V` (through `Ψ_k(t₁, ·) = Ψ_k(t₂, ·) ∘ τ_k`, `τ_k → id`, and `D.slice_metric`);
for a compact `K ⊆ U` eventually `θ_k(K)` lies in a compact neighbourhood of `θ(K)` in `V`, and
the coefficients of `θ_k^* h_k` are `h_k ∘ θ_k` paired with `dθ_k`, which converge in `C^∞`
when `h_k → h` and `θ_k → θ` do (chain rule, bilinearity for unbounded vectors). With
`θ_k = θ` this is the fixed-patch statement. -/
def LimitRowSpacetimeSliceMetricTransportStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (w : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)) (κ : ℕ → ℕ),
    StrictMono κ → ∀ D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat κ,
    ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ∀ V : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen V → V ⊆ c'.target →
    ∀ (t₁ t₂ : ℝ) (h₁ : t₁ ∈ c.times) (_h₂ : t₂ ∈ c.times), uIcc t₁ t₂ ⊆ interior c.times →
    (∀ v ∈ V, ∀ t ∈ uIcc t₁ t₂, ∀ h : t ∈ c.times,
      c.toSpaceTime (c'.symm v, ⟨t, h⟩) ∈ limitRowStar Z φ R C M w hI hIn hcompat) →
    ∀ (m : ℕ) (U : Set (ConeHalfModel m))
      (θ : ℕ → ConeHalfModel m → EuclideanSpace ℝ (Fin c.dim))
      (θi : ConeHalfModel m → EuclideanSpace ℝ (Fin c.dim)),
      IsOpen U → ContDiffOn ℝ ∞ θi U → MapsTo θi U V → MapCInfConvergenceOnCompacts U θ θi →
      (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (θ k) U) →
      MapCInfConvergenceOnCompacts (U ×ˢ (univ : Set (ConeHalfModel m × ConeHalfModel m)))
        (fun k => coneChartMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t₂))
          (fun z => lrstSliceRead (D.map k) c c' t₁ h₁ (θ k z)))
        (fun q => (c.metric t₂).inner (c'.symm (θi q.1))
          (mfderiv 𝓘(ℝ, ConeHalfModel m) (𝓡 c.dim) (fun z => c'.symm (θi z)) q.1 q.2.1)
          (mfderiv 𝓘(ℝ, ConeHalfModel m) (𝓡 c.dim) (fun z => c'.symm (θi z)) q.1 q.2.2))

/-- **The frozen metric transfer binder** over the capture child, the varying metric transport
child and the static-metric child. -/
theorem codimTwoConeSameChartsMetricTransfer_of_capture {n : ℕ}
    (hcap : CodimTwoConeSameChartsPatchCaptureStatementGen.{u} E n)
    (hmet : LimitRowSpacetimeSliceMetricTransportStatement'.{u} E)
    (hstat : CodimTwoConeSliceMetricStaticStatementGen.{u} E n) :
    CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b K hK hKU p
    w hw M hlt hS hI hIn hcompat ν hν D
  have hA : -a ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hA₀ : -a₀ ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith [ha₀.2], by linarith [ha₀.1]⟩
  have huIcc : uIcc (-a₀) (-a) ⊆ Icc (-2 : ℝ) (-1) :=
    uIcc_subset_Icc (Ioo_subset_Icc_self hA₀) (Ioo_subset_Icc_self hA)
  have huIcc₀ : uIcc (-a₀) (-a₀) ⊆ Icc (-2 : ℝ) (-1) :=
    uIcc_subset_Icc (Ioo_subset_Icc_self hA₀) (Ioo_subset_Icc_self hA₀)
  have hU := fun z : K => hcap hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀
    b w hw M hlt hS hI hIn hcompat ν hν D z.1 (hKU z.2)
  choose U hUo hzU hUs hUcap using hU
  have hlocal : ∀ (j : K) (σ : ℕ → ℕ), StrictMono σ → ∃ μ : ℕ → ℕ, StrictMono μ ∧
      MapCInfConvergenceOnCompacts
        (U j ×ˢ (univ : Set (ConeHalfModel (codimTwoSplitDim n) ×
          ConeHalfModel (codimTwoSplitDim n))))
        (fun k => coneChartMetricCoord ((X (φ (s (ν ((σ ∘ μ) k))))).S.base.metric
          ((X (φ (s (ν ((σ ∘ μ) k))))).T - a)) (G₀.chart (ν ((σ ∘ μ) k)) b))
        (coneEuclideanMetricCoord (codimTwoSplitDim n)) := by
    intro j σ hσ
    obtain ⟨μ, hμ, c, c', hc', hIcc, V, hV, hVt, horbit, θ, θi, hθi, hθV, hθ, hθk, hchart⟩ :=
      hUcap j σ hσ
    refine ⟨μ, hμ, ?_⟩
    have hAt : -a ∈ c.times := interior_subset (hIcc (Ioo_subset_Icc_self hA))
    have hA₀t : -a₀ ∈ c.times := interior_subset (hIcc (Ioo_subset_Icc_self hA₀))
    have hκ : StrictMono ((s ∘ ν) ∘ (σ ∘ μ)) := (hs.comp hν).comp (hσ.comp hμ)
    have hcoord : ∀ᶠ k in atTop,
        ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) (X (φ (s (ν (σ (μ k)))))).M),
        ∀ q ∈ U j ×ˢ (univ : Set (ConeHalfModel (codimTwoSplitDim n) ×
          ConeHalfModel (codimTwoSplitDim n))),
        coneChartMetricCoord g (G₀.chart (ν (σ (μ k))) b) q =
          coneChartMetricCoord g
            (fun z => lrstSliceRead (D.map (σ (μ k))) c c' (-a₀) hA₀t (θ k z)) q := by
      filter_upwards [hchart] with k hk g q hq
      have hev : G₀.chart (ν (σ (μ k))) b =ᶠ[𝓝 q.1]
          (fun z => lrstSliceRead (D.map (σ (μ k))) c c' (-a₀) hA₀t (θ k z)) :=
        Filter.eventually_of_mem ((hUo j).mem_nhds hq.1) fun z hz => by
          obtain ⟨_, he⟩ := hk z hz
          exact he
      obtain ⟨_, he⟩ := hk q.1 hq.1
      simp only [coneChartMetricCoord]
      rw [he, hev.mfderiv_eq]
      rfl
    have h1 := hmet (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat _ hκ
      (D.subseq (hσ.comp hμ)) c c' hc' V hV hVt (-a₀) (-a) hA₀t hAt (huIcc.trans hIcc)
      (fun v hv t ht h => horbit v hv t (huIcc ht) h) _ (U j) θ θi (hUo j) hθi hθV hθ hθk
    have h0 := hmet (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat _ hκ
      (D.subseq (hσ.comp hμ)) c c' hc' V hV hVt (-a₀) (-a₀) hA₀t hA₀t (huIcc₀.trans hIcc)
      (fun v hv t ht h => horbit v hv t (huIcc₀ ht) h) _ (U j) θ θi (hUo j) hθi hθV hθ hθk
    have hst' : ∀ z ∈ U j, (c.metric (-a)).inner (c'.symm (θi z)) =
        (c.metric (-a₀)).inner (c'.symm (θi z)) := fun z hz =>
      hstat hE Y X y δ htol hδ hsplit hst hss φ R C hRC w hw M hlt hS hI hIn hcompat _ hκ
        (D.subseq (hσ.comp hμ)) c c' hc' hIcc V hV hVt horbit (θi z) (hθV hz) (-a) hA
        (-a₀) hA₀
    have hunit : ∀ z ∈ U j, ∀ v w : ConeHalfModel (codimTwoSplitDim n), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        (c.metric (-a₀)).inner (c'.symm (θi z))
          (mfderiv 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) (𝓡 c.dim) (fun z => c'.symm (θi z))
            z v)
          (mfderiv 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) (𝓡 c.dim) (fun z => c'.symm (θi z))
            z w) = coneEuclideanMetricCoord (codimTwoSplitDim n) (z, v, w) := by
      intro z hz v w hv hw
      have hq : ((z, v, w) : ConeHalfModel (codimTwoSplitDim n) ×
          ConeHalfModel (codimTwoSplitDim n) × ConeHalfModel (codimTwoSplitDim n)) ∈
          U j ×ˢ (univ : Set (ConeHalfModel (codimTwoSplitDim n) ×
            ConeHalfModel (codimTwoSplitDim n))) := ⟨hz, mem_univ _⟩
      have t₁ := sameChartsPrime_tendsto_of_mapCP
        (h0 {(z, v, w)} isCompact_singleton (singleton_subset_iff.2 hq) 0) (mem_singleton _)
      have hG := G₀.metric_converges b {z} isCompact_singleton
        (singleton_subset_iff.2 (hUs j hz)) 0
      have t₂ := (sameChartsPrime_tendsto_of_mapCP hG
        (show ((z, v, w) : ConeHalfModel (codimTwoSplitDim n) ×
          ConeHalfModel (codimTwoSplitDim n) × ConeHalfModel (codimTwoSplitDim n)) ∈
          {z} ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) from
          ⟨mem_singleton _, mem_closedBall_zero_iff.2 hv, mem_closedBall_zero_iff.2 hw⟩)).comp
        (hν.comp (hσ.comp hμ)).tendsto_atTop
      refine tendsto_nhds_unique t₁ (t₂.congr' (hcoord.mono fun k hk => ?_))
      simp only [Function.comp_apply]
      rw [hk _ (z, v, w) hq, sub_eq_add_neg]
      rfl
    refine h1.congr_eventually ((hUo j).prod isOpen_univ) (hcoord.mono fun k hk q hq => ?_)
      (fun q hq => ?_)
    · simp only [Function.comp_apply]
      rw [hk _ q hq, sub_eq_add_neg]
      rfl
    · obtain ⟨z, v, w⟩ := q
      have hz : z ∈ U j := hq.1
      dsimp only
      rw [hst' z hz]
      exact (sameChartsPrime_eq_of_unit
        (fun v w => (c.metric (-a₀)).inner (c'.symm (θi z))
          (mfderiv 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) (𝓡 c.dim) (fun z => c'.symm (θi z))
            z v)
          (mfderiv 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) (𝓡 c.dim) (fun z => c'.symm (θi z))
            z w))
        (fun v w => coneEuclideanMetricCoord (codimTwoSplitDim n) (z, v, w))
        (fun r v w => sameChartsPrime_bilin_smul _ _ r v w)
        (fun r v w => coneEuclideanMetricCoord_smul _ z v w r) (hunit z hz) v w).symm
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩)
  obtain ⟨μ, hμ, hall⟩ := exists_subseq_forall_of_finite (ι := t) (fun _ => True)
    (fun j κ => MapCInfConvergenceOnCompacts
      (U j.1 ×ˢ (univ : Set (ConeHalfModel (codimTwoSplitDim n) ×
        ConeHalfModel (codimTwoSplitDim n))))
      (fun k => coneChartMetricCoord ((X (φ (s (ν (κ k))))).S.base.metric
        ((X (φ (s (ν (κ k))))).T - a)) (G₀.chart (ν (κ k)) b))
      (coneEuclideanMetricCoord (codimTwoSplitDim n)))
    (fun _ _ _ _ => trivial) (fun _ _ _ hμ h => h.comp_subseq hμ)
    (fun j κ hκ _ => hlocal j.1 κ hκ) id strictMono_id trivial
  have hcover : K ×ˢ (univ : Set (ConeHalfModel (codimTwoSplitDim n) ×
      ConeHalfModel (codimTwoSplitDim n))) ⊆
      ⋃ j : t, U j.1 ×ˢ (univ : Set (ConeHalfModel (codimTwoSplitDim n) ×
        ConeHalfModel (codimTwoSplitDim n))) := by
    intro q hq
    have h := ht hq.1
    simp only [mem_iUnion] at h
    obtain ⟨i, hi, hzi⟩ := h
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi, mem_univ _⟩
  have hcov := mapCInfConvergenceOnCompacts_of_open_cover _
    (fun j : t => U j.1 ×ˢ (univ : Set (ConeHalfModel (codimTwoSplitDim n) ×
      ConeHalfModel (codimTwoSplitDim n))))
    (fun j => (hUo j.1).prod isOpen_univ) hcover _ _ hall
  exact ⟨μ, hμ, hcov _ (hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
    (prod_mono subset_rfl (subset_univ _)) p⟩

/-- **The frozen exhaustion transfer binder** over the three control children. -/
theorem codimTwoConeSameChartsExhaustionTransfer_of_controls {n : ℕ}
    (hR : CodimTwoConeSameChartsRadiusTransferStatementGen.{u} E n)
    (hF : CodimTwoConeSameChartsPotentialBoundTransferStatementGen.{u} E n)
    (hQ : CodimTwoConeSameChartsRadialFloorTransferStatementGen.{u} E n) :
    CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n :=
  codimTwoConeSameChartsExhaustionTransfer_of_control
    (codimTwoConeSameChartsControlTransfer_of_children hR hF hQ)

end RicciFlow.Bamler.Structure
