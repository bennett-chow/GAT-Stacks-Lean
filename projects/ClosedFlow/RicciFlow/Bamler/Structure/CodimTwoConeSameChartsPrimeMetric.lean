/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsPrimeProof
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsExhaustionProof

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # The primed metric and exhaustion same-chart children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorem 9.31.

* `codimTwoConeSameChartsMetricPrime_of_children`: `CodimTwoConeSameChartsMetricStatementGen'`
  from the metric transport child and the static-metric child
  (`CodimTwoConeSameChartsPrimeChildren.lean`). On a patch of the cone map the charts are
  `Ψ_k(-a₀, ·) ∘ θ`; the metric transport child gives the age-`a` pull-backs a limit
  `θ^* g'_{-a}`, the static child identifies it with `θ^* g'_{-a₀}`, which the age-`a₀` field
  of `G₀` (and bilinearity) identifies with `ds² + |dy|²`.
* `codimTwoConeSameChartsExhaustionPrime_of_control`:
  `CodimTwoConeSameChartsExhaustionStatementGen'` from the control transfer child
  `CodimTwoConeSameChartsControlTransferStatementGen` (`CodimTwoConeSameChartsExhaustionProof`),
  using the glued maps of the compatibility and the subsequence principle; no glue input.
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

/-! ## Helpers -/

/-- Values converge at the points of a set of `C^p` convergence. -/
theorem sameChartsPrime_tendsto_of_mapCP {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set V} {p : ℕ} {f : ℕ → V → W} {g : V → W}
    (h : MapCPConvergenceOn K p f g) {x : V} (hx : x ∈ K) :
    Tendsto (fun k => f k x) atTop (𝓝 (g x)) :=
  (tendstoUniformlyOn_of_cPConvergence (h.mono_order (Nat.zero_le p))).tendsto_at hx

/-- Bilinear expressions scale quadratically. -/
theorem sameChartsPrime_bilin_smul {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : G →L[ℝ] G →L[ℝ] ℝ) (A : F →L[ℝ] G)
    (r : ℝ) (v w : F) : B (A (r • v)) (A (r • w)) = r * r * B (A v) (A w) := by
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The Euclidean metric of the half-space model scales quadratically. -/
theorem coneEuclideanMetricCoord_smul (m : ℕ) (z v w : ConeHalfModel m) (r : ℝ) :
    coneEuclideanMetricCoord m (z, r • v, r • w) =
      r * r * coneEuclideanMetricCoord m (z, v, w) := by
  simp only [coneEuclideanMetricCoord, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

/-- Two functions scaling quadratically in `(v, w)` that agree on the unit balls agree. -/
theorem sameChartsPrime_eq_of_unit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : F → F → ℝ) (hf : ∀ r v w, f (r • v) (r • w) = r * r * f v w)
    (hg : ∀ r v w, g (r • v) (r • w) = r * r * g v w)
    (h : ∀ v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → f v w = g v w) (v w : F) : f v w = g v w := by
  set r : ℝ := ‖v‖ + ‖w‖ + 1 with hr
  have hr0 : 0 < r := by positivity
  have hv : ‖r⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0]
    linarith [norm_nonneg w]
  have hw : ‖r⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0]
    linarith [norm_nonneg v]
  have ev : r • r⁻¹ • v = v := smul_inv_smul₀ hr0.ne' v
  have ew : r • r⁻¹ • w = w := smul_inv_smul₀ hr0.ne' w
  rw [← ev, ← ew, hf, hg, h _ _ hv hw]

/-! ## The primed metric child -/

/-- **The primed metric child** over the metric transport child and the static-metric
child. -/
theorem codimTwoConeSameChartsMetricPrime_of_children {n : ℕ}
    (hmet : LimitRowSpacetimeSliceMetricTransportStatement.{u} E)
    (hstat : CodimTwoConeSliceMetricStaticStatementGen.{u} E n) :
    CodimTwoConeSameChartsMetricStatementGen'.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ hL a ha b K hK
    hKU p
  have hA : -a ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hA₀ : -a₀ ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith [ha₀.2], by linarith [ha₀.1]⟩
  have hloc : ∀ z₀ : {z : ConeHalfModel (codimTwoSplitDim n) // 0 < z.1},
      ∃ U : Set (ConeHalfModel (codimTwoSplitDim n)), IsOpen U ∧
        (z₀ : ConeHalfModel (codimTwoSplitDim n)) ∈ U ∧
        MapCInfConvergenceOnCompacts
          (U ×ˢ (univ : Set (ConeHalfModel (codimTwoSplitDim n) ×
            ConeHalfModel (codimTwoSplitDim n))))
          (fun i => coneChartMetricCoord ((X (φ (s i))).S.base.metric ((X (φ (s i))).T - a))
            (G₀.chart i b))
          (coneEuclideanMetricCoord (codimTwoSplitDim n)) := by
    rintro ⟨z₀, hz₀⟩
    obtain ⟨c, c', hc', hIcc, U, V, θ, hU, hz₀U, hUs, hV, hVt, hθ, hθV, hcone, horbit⟩ :=
      hL.patch b z₀ hz₀
    refine ⟨U, hU, hz₀U, ?_⟩
    have hAt : -a ∈ c.times := interior_subset (hIcc (Ioo_subset_Icc_self hA))
    have hA₀t : -a₀ ∈ c.times := interior_subset (hIcc (Ioo_subset_Icc_self hA₀))
    have hchart : ∀ i, ∀ z ∈ U,
        G₀.chart i b z = lrstSliceRead (hL.maps.map i) c c' (-a₀) hA₀t (θ z) := by
      intro i z hz
      obtain ⟨h, he⟩ := hcone z hz
      rw [hL.chart_eq i b z (hUs hz), he]
      rfl
    have hcoord : ∀ i (g : SmoothRiemannianMetric 𝓘(ℝ, E) (X (φ (s i))).M),
        ∀ q ∈ U ×ˢ (univ : Set (ConeHalfModel (codimTwoSplitDim n) ×
          ConeHalfModel (codimTwoSplitDim n))),
        coneChartMetricCoord g (G₀.chart i b) q =
          coneChartMetricCoord g (fun z => lrstSliceRead (hL.maps.map i) c c' (-a₀) hA₀t (θ z))
            q := by
      intro i g q hq
      have hev : G₀.chart i b =ᶠ[𝓝 q.1]
          (fun z => lrstSliceRead (hL.maps.map i) c c' (-a₀) hA₀t (θ z)) :=
        Filter.eventually_of_mem (hU.mem_nhds hq.1) fun z hz => hchart i z hz
      simp only [coneChartMetricCoord]
      rw [hchart i q.1 hq.1, hev.mfderiv_eq]
      rfl
    have huIcc : uIcc (-a₀) (-a) ⊆ Icc (-2 : ℝ) (-1) :=
      uIcc_subset_Icc (Ioo_subset_Icc_self hA₀) (Ioo_subset_Icc_self hA)
    have huIcc₀ : uIcc (-a₀) (-a₀) ⊆ Icc (-2 : ℝ) (-1) :=
      uIcc_subset_Icc (Ioo_subset_Icc_self hA₀) (Ioo_subset_Icc_self hA₀)
    have h1 := hmet (fun i => (X i).toLimitRow) φ R C hL.M hL.w hL.hI hL.hIn hL.hcompat s hs
      hL.maps c c' hc' V hV hVt (-a₀) (-a) hA₀t hAt (huIcc.trans hIcc)
      (fun v hv t ht h => horbit v hv t (huIcc ht) h) _ U θ hU hθ hθV
    have h0 := hmet (fun i => (X i).toLimitRow) φ R C hL.M hL.w hL.hI hL.hIn hL.hcompat s hs
      hL.maps c c' hc' V hV hVt (-a₀) (-a₀) hA₀t hA₀t (huIcc₀.trans hIcc)
      (fun v hv t ht h => horbit v hv t (huIcc₀ ht) h) _ U θ hU hθ hθV
    -- the static limit
    have hst' : ∀ z ∈ U, (c.metric (-a)).inner (c'.symm (θ z)) =
        (c.metric (-a₀)).inner (c'.symm (θ z)) := fun z hz =>
      hstat hE Y X y δ htol hδ hsplit hst hss φ R C hRC hL.w hL.w_lt hL.M hL.shiftStart_lt
        hL.setting hL.hI hL.hIn hL.hcompat s hs hL.maps c c' hc' hIcc V hV hVt horbit
        (θ z) (hθV hz) (-a) hA (-a₀) hA₀
    -- the age-`a₀` limit is Euclidean
    have hunit : ∀ z ∈ U, ∀ v w : ConeHalfModel (codimTwoSplitDim n), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        (c.metric (-a₀)).inner (c'.symm (θ z))
          (mfderiv 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) (𝓡 c.dim) (fun z => c'.symm (θ z))
            z v)
          (mfderiv 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) (𝓡 c.dim) (fun z => c'.symm (θ z))
            z w) = coneEuclideanMetricCoord (codimTwoSplitDim n) (z, v, w) := by
      intro z hz v w hv hw
      have hq : ((z, v, w) : ConeHalfModel (codimTwoSplitDim n) ×
          ConeHalfModel (codimTwoSplitDim n) × ConeHalfModel (codimTwoSplitDim n)) ∈
          U ×ˢ (univ : Set (ConeHalfModel (codimTwoSplitDim n) ×
            ConeHalfModel (codimTwoSplitDim n))) := ⟨hz, mem_univ _⟩
      have t₁ := sameChartsPrime_tendsto_of_mapCP
        (h0 {(z, v, w)} isCompact_singleton (singleton_subset_iff.2 hq) 0) (mem_singleton _)
      have hG := G₀.metric_converges b {z} isCompact_singleton
        (singleton_subset_iff.2 (hUs hz)) 0
      have t₂ := sameChartsPrime_tendsto_of_mapCP hG
        (show ((z, v, w) : ConeHalfModel (codimTwoSplitDim n) ×
          ConeHalfModel (codimTwoSplitDim n) × ConeHalfModel (codimTwoSplitDim n)) ∈
          {z} ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) from
          ⟨mem_singleton _, mem_closedBall_zero_iff.2 hv, mem_closedBall_zero_iff.2 hw⟩)
      refine tendsto_nhds_unique t₁ (t₂.congr fun i => ?_)
      rw [hcoord i _ (z, v, w) hq, sub_eq_add_neg]
      rfl
    refine h1.congr (hU.prod isOpen_univ) (fun i q hq => ?_) (fun q hq => ?_)
    · rw [hcoord i _ q hq, sub_eq_add_neg]
      rfl
    · obtain ⟨z, v, w⟩ := q
      have hz : z ∈ U := hq.1
      dsimp only
      rw [hst' z hz]
      refine (sameChartsPrime_eq_of_unit
        (fun v w => (c.metric (-a₀)).inner (c'.symm (θ z))
          (mfderiv 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) (𝓡 c.dim) (fun z => c'.symm (θ z))
            z v)
          (mfderiv 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) (𝓡 c.dim) (fun z => c'.symm (θ z))
            z w))
        (fun v w => coneEuclideanMetricCoord (codimTwoSplitDim n) (z, v, w))
        (fun r v w => sameChartsPrime_bilin_smul _ _ r v w)
        (fun r v w => coneEuclideanMetricCoord_smul _ z v w r) (hunit z hz) v w).symm
  choose U hUo hzU hUc using hloc
  have hall := mapCInfConvergenceOnCompacts_of_open_cover
    ({z : ConeHalfModel (codimTwoSplitDim n) | 0 < z.1} ×ˢ
      (univ : Set (ConeHalfModel (codimTwoSplitDim n) × ConeHalfModel (codimTwoSplitDim n))))
    (fun z => U z ×ˢ (univ : Set (ConeHalfModel (codimTwoSplitDim n) ×
      ConeHalfModel (codimTwoSplitDim n))))
    (fun z => (hUo z).prod isOpen_univ)
    (fun q hq => mem_iUnion.2 ⟨⟨q.1, hq.1⟩, hzU ⟨q.1, hq.1⟩, mem_univ _⟩) _ _ hUc
  exact hall _ (hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
    (prod_mono hKU (subset_univ _)) p

/-! ## The primed exhaustion child -/

/-- **The primed exhaustion child** over the control transfer child, with the glued maps of
the compatibility. -/
theorem codimTwoConeSameChartsExhaustionPrime_of_control {n : ℕ}
    (hC : CodimTwoConeSameChartsControlTransferStatementGen.{u} E n) :
    CodimTwoConeSameChartsExhaustionStatementGen'.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ hL a ha ρ hρ
  obtain ⟨ρ', hρ', hc⟩ := hC hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a₀ ha₀ a ha ρ hρ
  obtain ⟨K, hK, hKU, hev⟩ := G₀.exhausts ρ' hρ'
  refine ⟨K, hK, hKU, ?_⟩
  have hctl : ∀ᶠ i in atTop,
      (X (φ (s i))).coneGoodSet (y (φ (s i))) ((X (φ (s i))).T - a) ρ ⊆
        (X (φ (s i))).coneGoodSet (y (φ (s i))) ((X (φ (s i))).T - a₀) ρ' :=
    eventually_of_forall_subseq fun σ hσ =>
      hc hL.w hL.w_lt hL.M hL.shiftStart_lt hL.setting hL.hI hL.hIn hL.hcompat σ hσ
        (hL.maps.subseq hσ)
  filter_upwards [hctl, hev] with i h1 h2
  exact h1.trans h2

end RicciFlow.Bamler.Structure
