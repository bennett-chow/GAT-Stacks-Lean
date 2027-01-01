/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSliceChartFloorProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabChildren
import RicciFlow.Bamler.Structure.RowSliceGenChartRadiusProof

/-! # The curvature child of the slice chart floor

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7240–7242; Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (order `2`).

`weakBckwdsDevSliceChartCurvFloor` proves `WeakBckwdsDevSliceChartCurvFloorStatement`
(`WeakBckwdsDevSliceChartFloorProof.lean`) with no children, so
`weakBckwdsDevSliceChartFloor_of_curvFloor` closes the slice chart floor.

* `SplitStaticLimitGen.exists_eventually_normSq_rm04_le_chart`: the port of
  `RowSliceCoreGen.exists_eventually_normSq_rm04_le_genA` to a static split limit `L`
  (`metric_converges`, `exhausts`, `chart_smooth`): on `B̄(y₀, s)` with `B̄(y₀, 2s) ⊆ c.target`,
  `|Rm_{g_i(t_i + τ)}|² ≤ B` at `ψ_i(c⁻¹ x)` for `|τ| ≤ θ` and large `i`, once the rows are
  regular on `[t_i - 1, t_i + 1]`.
* `SplitStaticLimitGen.exists_nhds_curvatureRadius_floor`: about every `z ∈ L.Limit` there are
  a neighbourhood `O` and `ρ > 0` with `r_Rm(ψ_i w, t_i) ≥ ρ` for `w ∈ O` and large `i`, for the
  rows restricted to any time interval. The ball capture `chartBallCapture'` centred at `c w`
  (coercivity from `metric_converges` at order `0`) puts the row ball of radius
  `√(μ/2) s/2` about `ψ_i w` in `ψ_i(c⁻¹ B̄(c z, s))`.
* The parent: `closure V` is compact, so finitely many such `O` cover it; the rows are regular
  on `[t_i - 1, t_i + 1] ⊆ [kernelStart, time]` once `D ≥ 3`, and the slab row is the row
  restricted to its kernel slab, at the slice time `t_i`.

Flatness of the cone, `hBoot`, `Box210`, `Thm214Nash` and endpoint floors are not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates in
/-- **`|Rm|²` of the rows is eventually bounded on a chart ball of a static split limit**
(the port of `RowSliceCoreGen.exists_eventually_normSq_rm04_le_genA`). -/
theorem SplitStaticLimitGen.exists_eventually_normSq_rm04_le_chart {n k : ℕ}
    [NeZero (Module.finrank ℝ E)] (hdim : Module.finrank ℝ E = n)
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ} (L : SplitStaticLimitGen n k X y t)
    (hreg : ∀ᶠ i in atTop, Icc (t (L.subsequence i) - 1) (t (L.subsequence i) + 1) ⊆
      (X (L.subsequence i)).domain.regular)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n)))
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit) {y₀ : EuclideanSpace ℝ (Fin n)}
    {s : ℝ} (hs : 0 < s) (hsub : Metric.closedBall y₀ (2 * s) ⊆ c.target) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ B : ℝ, ∀ᶠ i in atTop, ∀ τ ∈ Icc (-θ) θ,
      ∀ x ∈ Metric.closedBall y₀ s,
        normSq0S ((X (L.subsequence i)).data.S.base.metric (t (L.subsequence i) + τ))
          (L.chart i (c.symm x)) 4
          (metricRm04At ((X (L.subsequence i)).data.S.base.metric (t (L.subsequence i) + τ))
            (L.chart i (c.symm x))) ≤ B := by
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hmd : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_of_mem_atlas hc
  have hdimV : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  -- the metric convergence on `B̄(y₀, 2s)`
  obtain ⟨η, hη, hconv⟩ := L.metric_converges c hc _ hsub (isCompact_closedBall _ _)
  obtain ⟨η', hη'⟩ : ∃ η' : ℝ, η' = min η (1 / 2) := ⟨_, rfl⟩
  have hη'0 : 0 < η' := by
    rw [hη']
    exact lt_min hη (by norm_num)
  have hη'η : η' ≤ η := by
    rw [hη']
    exact min_le_left _ _
  have hη'1 : η' ≤ 1 / 2 := by
    rw [hη']
    exact min_le_right _ _
  -- the exhaustion index
  have hK2 : IsCompact (c.symm '' Metric.closedBall y₀ (2 * s)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hcs.continuousOn.mono hsub)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((L.exhausts _ hK2).and hreg)
  have hdom : ∀ i, N₀ ≤ i → ∀ y ∈ Metric.closedBall y₀ (2 * s), c.symm y ∈ L.domain i :=
    fun i hi y hy => (hN₀ i hi).1 ⟨y, hy, rfl⟩
  have hreg' : ∀ i, N₀ ≤ i → Icc (t (L.subsequence i) - 1) (t (L.subsequence i) + 1) ⊆
      (X (L.subsequence i)).domain.regular := fun i hi => (hN₀ i hi).2
  -- the open set `U₀` and the compact set `K'`
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : Set (ℝ × EuclideanSpace ℝ (Fin n)),
      U₀ = Ioo (-η') η' ×ˢ Metric.ball y₀ (2 * s) := ⟨_, rfl⟩
  have hU₀o : IsOpen U₀ := by
    rw [hU₀]
    exact isOpen_Ioo.prod Metric.isOpen_ball
  obtain ⟨K', hK'⟩ : ∃ K' : Set (ℝ × EuclideanSpace ℝ (Fin n)),
      K' = Icc (-(η' / 2)) (η' / 2) ×ˢ Metric.closedBall y₀ s := ⟨_, rfl⟩
  have hK'c : IsCompact K' := by
    rw [hK']
    exact isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK'U₀ : K' ⊆ U₀ := by
    rw [hK', hU₀]
    rintro q ⟨hq1, hq2⟩
    exact ⟨⟨by linarith [hq1.1], by linarith [hq1.2]⟩,
      Metric.closedBall_subset_ball (by linarith) hq2⟩
  have hOsub : ∀ x : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n), (x.1, x.2.1) ∈ U₀ →
      x.1 ∈ Ioo (-1 : ℝ) 1 ∧ x.2.1 ∈ Metric.closedBall y₀ (2 * s) := by
    intro x hx
    rw [hU₀] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have h1 : x.1 ∈ Ioo (-η') η' := hx1
    have h2 : x.2.1 ∈ Metric.ball y₀ (2 * s) := hx2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, Metric.ball_subset_closedBall h2⟩
  -- the row and limit reads
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) → ℝ, F = fun m =>
        rowMetricCoord (X (L.subsequence (m + N₀))).data.S.base.metric (t (L.subsequence (m + N₀)))
          (L.chart (m + N₀)) c := ⟨_, rfl⟩
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) → ℝ, F₀ = limitMetricCoord L.metric c := ⟨_, rfl⟩
  have hFs : ∀ m, ContDiffOn ℝ ∞ (F m) ((fun x : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (x.1, x.2.1)) ⁻¹' U₀) := by
    intro m x hx
    obtain ⟨hx1, hx2⟩ := hOsub x hx
    have hT : x.2.1 ∈ c.target := hsub hx2
    have hD := hdom (m + N₀) (Nat.le_add_left _ _) _ hx2
    have hΦ : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart (m + N₀) ∘ c.symm) x.2.1 :=
      ((L.chart_smooth (m + N₀)).contMDiffAt ((L.domain_open (m + N₀)).mem_nhds hD)).comp
        x.2.1 ((hcs x.2.1 hT).contMDiffAt (c.open_target.mem_nhds hT))
    rw [hF]
    exact ((X (L.subsequence (m + N₀))).rowMetricCoord_contDiffAt_genA
      (hreg' _ (Nat.le_add_left _ _)) _ c hx1
      hΦ).contDiffWithinAt
  have hB₀ : ContDiffOn ℝ ∞ (pullbackMetricCoefficients L.metric c.symm) c.target :=
    contDiffOn_pullback_metric_coefficients _ c.open_target hcs
  have hF₀s : ContDiffOn ℝ ∞ F₀ ((fun x : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (x.1, x.2.1)) ⁻¹' U₀) := by
    rw [hF₀]
    have h1 := (hB₀.comp (contDiff_fst.comp contDiff_snd).contDiffOn
      (s := (fun x : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) => (x.1, x.2.1)) ⁻¹' U₀)
      fun x hx => hsub (hOsub x hx).2).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn)
    exact h1.clm_apply ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn)
  have hhom : ∀ m (q : ℝ × EuclideanSpace ℝ (Fin n)) (a : ℝ) (v w : EuclideanSpace ℝ (Fin n)),
      F m (q.1, q.2, a • v, a • w) = a ^ 2 • F m (q.1, q.2, v, w) := by
    intro m q a v w
    rw [hF]
    exact bilin_smul_smul_genA (pullbackMetricCoefficients
      ((X (L.subsequence (m + N₀))).data.S.base.metric (t (L.subsequence (m + N₀)) + q.1))
      (L.chart (m + N₀) ∘ c.symm) q.2) a v w
  have hhom₀ : ∀ (q : ℝ × EuclideanSpace ℝ (Fin n)) (a : ℝ) (v w : EuclideanSpace ℝ (Fin n)),
      F₀ (q.1, q.2, a • v, a • w) = a ^ 2 • F₀ (q.1, q.2, v, w) := by
    intro q a v w
    rw [hF₀]
    exact bilin_smul_smul_genA (pullbackMetricCoefficients L.metric c.symm q.2) a v w
  have hS : ∀ q ∈ U₀, ∀ v w : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      (q.1, q.2, v, w) ∈ Icc (-η) η ×ˢ (Metric.closedBall y₀ (2 * s) ×ˢ
        (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) := by
    intro q hq v w hv hw
    rw [hU₀] at hq
    obtain ⟨hq1, hq2⟩ := hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · change q.1 ∈ Icc (-η) η
      exact ⟨by linarith [hq1.1], by linarith [hq1.2]⟩
    · change q.2 ∈ Metric.closedBall y₀ (2 * s)
      exact Metric.ball_subset_closedBall hq2
    · change v ∈ Metric.closedBall 0 1
      exact mem_closedBall_zero_iff.2 hv
    · change w ∈ Metric.closedBall 0 1
      exact mem_closedBall_zero_iff.2 hw
  have hconvF : ∀ p, MapCPConvergenceOn (Icc (-η) η ×ˢ (Metric.closedBall y₀ (2 * s) ×ˢ
      (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p F F₀ := by
    intro p
    rw [hF, hF₀]
    exact (hconv p).comp_subseq (φ := fun m => m + N₀) fun a b hab => Nat.add_lt_add_right hab N₀
  have hGconv := mapCInfConvergence_gram_of_unitReads_genA hU₀o hFs hF₀s hS hconvF hhom hhom₀
  -- smoothness of the Gram matrices on `U₀`
  have hmemO : ∀ (q : ℝ × EuclideanSpace ℝ (Fin n)) (v w : EuclideanSpace ℝ (Fin n)),
      q ∈ U₀ → (q.1, q.2, v, w) ∈ (fun x : ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (x.1, x.2.1)) ⁻¹' U₀ :=
    fun q _ _ hq => hq
  have hGs : ∀ m, ContDiffOn ℝ ∞ (fun (q : ℝ × EuclideanSpace ℝ (Fin n))
      (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) =>
      F m (q.1, q.2, chartModelBasis (EuclideanSpace ℝ (Fin n)) i,
        chartModelBasis (EuclideanSpace ℝ (Fin n)) j)) U₀ := fun m =>
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      (hFs m).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        fun q hq => hmemO q _ _ hq
  have hG₀s : ContDiffOn ℝ ∞ (fun (q : ℝ × EuclideanSpace ℝ (Fin n))
      (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) =>
      F₀ (q.1, q.2, chartModelBasis (EuclideanSpace ℝ (Fin n)) i,
        chartModelBasis (EuclideanSpace ℝ (Fin n)) j)) U₀ :=
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      hF₀s.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        fun q hq => hmemO q _ _ hq
  -- non-degeneracy of the limit jets
  have hd₀ : ∀ q ∈ K', (Matrix.of (jet2 (fun y (i j : Fin (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin n)))) => F₀ ((q.1, y).1, (q.1, y).2,
        chartModelBasis (EuclideanSpace ℝ (Fin n)) i,
        chartModelBasis (EuclideanSpace ℝ (Fin n)) j)) q.2).1).det ≠ 0 := by
    intro q hq
    rw [hK'] at hq
    obtain ⟨-, hq2⟩ := hq
    have hq2' : q.2 ∈ c.target := hsub (Metric.closedBall_subset_closedBall (by linarith) hq2)
    have hG : (fun y (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) =>
        F₀ ((q.1, y).1, (q.1, y).2, chartModelBasis (EuclideanSpace ℝ (Fin n)) i,
          chartModelBasis (EuclideanSpace ℝ (Fin n)) j)) =
        coefficientGram (pullbackMetricCoefficients L.metric c.symm) := by
      funext y i j
      rw [hF₀]
      rfl
    rw [hG]
    exact ChartScalar.det_coefficientGram_ne_zero' fun v hv =>
      pullbackMetricCoefficients_pos L.metric (hmd.symm.mfderiv_injective hq2') hv
  obtain ⟨B, n₀, hn₀⟩ := eventually_rmNormJet_le hU₀o hK'c hK'U₀ hGs hG₀s hGconv hd₀
  refine ⟨η' / 2, half_pos hη'0, B, eventually_atTop.2 ⟨n₀ + N₀, fun i hi τ hτ x hx => ?_⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, i = m + N₀ := ⟨i - N₀, by omega⟩
  have hqK : (τ, x) ∈ K' := by
    rw [hK']
    exact ⟨hτ, hx⟩
  obtain ⟨hdet, hle⟩ := hn₀ m (by omega) (τ, x) hqK
  have hsl : ∀ y ∈ Metric.ball y₀ (2 * s), (τ, y) ∈ U₀ := fun y hy => by
    rw [hU₀]
    exact ⟨show τ ∈ Ioo (-η') η' from ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hy⟩
  have hxb : x ∈ Metric.ball y₀ (2 * s) := Metric.closedBall_subset_ball (by linarith) hx
  have hGψ : coefficientGram (pullbackMetricCoefficients
      ((X (L.subsequence (m + N₀))).data.S.base.metric (t (L.subsequence (m + N₀)) + τ))
      (L.chart (m + N₀) ∘ c.symm)) =
      fun y (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) =>
        F m (τ, y, chartModelBasis (EuclideanSpace ℝ (Fin n)) i,
          chartModelBasis (EuclideanSpace ℝ (Fin n)) j) := by
    funext y i j
    rw [hF]
    rfl
  have hGc : ContinuousOn (fun y (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) =>
      F m (τ, y, chartModelBasis (EuclideanSpace ℝ (Fin n)) i,
        chartModelBasis (EuclideanSpace ℝ (Fin n)) j)) (Metric.ball y₀ (2 * s)) :=
    (hGs m).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => hsl y hy
  have hψs : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart (m + N₀) ∘ c.symm)
      (Metric.ball y₀ (2 * s)) :=
    (L.chart_smooth (m + N₀)).comp (hcs.mono fun y hy => hsub (Metric.ball_subset_closedBall hy))
      fun y hy => hdom _ (Nat.le_add_left _ _) y (Metric.ball_subset_closedBall hy)
  have hrow := normSq_rm04_eq_rmNormJet_of_det _ Metric.isOpen_ball hGψ hGc hψs hdimV hxb hdet
  exact hrow.trans_le hle

open DifferentialGeometry.Analysis.Parabolic in
/-- **A curvature-radius floor on a neighbourhood of each limit point.** For a static split
limit `L` whose rows are eventually regular on `[t_i - 1, t_i + 1]`, every `z` has a
neighbourhood `O` and `ρ > 0` with `r_Rm(ψ_i w, t_i) ≥ ρ` for all `w ∈ O`, large `i`, and the
rows restricted to any time interval `D'`. -/
theorem SplitStaticLimitGen.exists_nhds_curvatureRadius_floor {n k : ℕ}
    [NeZero (Module.finrank ℝ E)] (hdim : Module.finrank ℝ E = n)
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ} (L : SplitStaticLimitGen n k X y t)
    (hreg : ∀ᶠ i in atTop, Icc (t (L.subsequence i) - 1) (t (L.subsequence i) + 1) ⊆
      (X (L.subsequence i)).domain.regular) (z : L.Limit) :
    ∃ O : Set L.Limit, IsOpen O ∧ z ∈ O ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ w ∈ O,
      ∀ D' : RealTimeInterval, ENNReal.ofReal ρ ≤
        curvatureRadius ((X (L.subsequence i)).data.S.timeRestrict D') (L.chart i w)
          (t (L.subsequence i)) := by
  have hn : 0 < n := hdim ▸ Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  set c := chartAt (EuclideanSpace ℝ (Fin n)) z with hcdef
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit := chart_mem_atlas _ z
  have hzs : z ∈ c.source := mem_chart_source _ z
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.mp c.open_target _ (c.map_source hzs)
  set s : ℝ := ε / 4 with hsdef
  have hs : 0 < s := by positivity
  have hsubT : ∀ {b : ℝ}, b ≤ 3 * s → Metric.closedBall (c z) b ⊆ c.target := fun hb =>
    (Metric.closedBall_subset_ball (by linarith)).trans hεT
  -- the curvature bound on `c⁻¹ B̄(c z, s)`
  obtain ⟨θ, hθ, B, hB⟩ := L.exists_eventually_normSq_rm04_le_chart hdim hreg c hc hs
    (hsubT (by linarith))
  -- coercivity of the row metrics on `B̄(c z, s)` at the slice times
  obtain ⟨μ, hμ, hμle⟩ := exists_pullback_coeff_lower_gen L.metric hc hs.le
    (hsubT (b := s) (by linarith)) hn
  obtain ⟨η, hη, hconv⟩ := L.metric_converges c hc _ (hsubT (b := s) (by linarith))
    (isCompact_closedBall _ _)
  obtain ⟨k0, hk0⟩ := hconv 0 (μ / 2) (half_pos hμ)
  have hK2 : IsCompact (c.symm '' Metric.closedBall (c z) (2 * s)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (hcs.continuousOn.mono (hsubT (b := 2 * s) (by linarith)))
  -- the radius
  set A : ℝ := Real.sqrt (max B 0) + 1 with hA
  have hA0 : 0 < A := by positivity
  set r : ℝ := Real.sqrt (μ / 2) * (s / 2) with hrdef
  have hr : 0 < r := mul_pos (Real.sqrt_pos.2 (half_pos hμ)) (half_pos hs)
  set ρ' : ℝ := min r (min (Real.sqrt θ) (Real.sqrt A)⁻¹) with hρ'
  have hρ'0 : 0 < ρ' :=
    lt_min hr (lt_min (Real.sqrt_pos.2 hθ) (inv_pos.2 (Real.sqrt_pos.2 hA0)))
  have hρr : ρ' ≤ r := min_le_left _ _
  have hρθ : ρ' ^ 2 ≤ θ := by
    have h1 : ρ' ≤ Real.sqrt θ := (min_le_right _ _).trans (min_le_left _ _)
    calc ρ' ^ 2 ≤ Real.sqrt θ ^ 2 := pow_le_pow_left₀ hρ'0.le h1 2
      _ = θ := Real.sq_sqrt hθ.le
  have hρA : A ≤ ρ'⁻¹ ^ 2 := by
    have h1 : ρ' ≤ (Real.sqrt A)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : Real.sqrt A ≤ ρ'⁻¹ := by
      rw [le_inv_comm₀ (Real.sqrt_pos.2 hA0) hρ'0]
      exact h1
    calc A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA0.le).symm
      _ ≤ ρ'⁻¹ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c z) (s / 2),
    c.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hzs, Metric.mem_ball_self (half_pos hs)⟩, ρ', hρ'0, ?_⟩
  filter_upwards [hB, L.exhausts _ hK2, eventually_ge_atTop k0] with i hiB hiD hik w hw D'
  -- the lower bound of the row coefficients
  have hlow : ∀ x ∈ Metric.closedBall (c z) s, ∀ v, μ / 2 * ‖v‖ ^ 2 ≤
      pullbackMetricCoefficients ((X (L.subsequence i)).data.S.base.metric (t (L.subsequence i)))
        (L.chart i ∘ c.symm) x v v := by
    intro x hx
    refine le_bilin_of_unit_gen _ fun u hu => ?_
    have hmem : ((0, x, u, u) : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) ∈ Icc (-η) η ×ˢ (Metric.closedBall (c z) s ×ˢ
          (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) :=
      ⟨⟨by linarith, hη.le⟩, hx, by simp [hu], by simp [hu]⟩
    have h0 := hk0 i hik 0 le_rfl _ hmem
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    have h4 := (abs_le.mp h0).1
    have hRw : rowMetricCoord (X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))
        (L.chart i) c (0, x, u, u) =
        pullbackMetricCoefficients
          ((X (L.subsequence i)).data.S.base.metric (t (L.subsequence i) + 0))
          (L.chart i ∘ c.symm) x u u := rfl
    have hL : limitMetricCoord L.metric c (0, x, u, u) =
        pullbackMetricCoefficients L.metric c.symm x u u := rfl
    rw [hRw, hL, add_zero] at h4
    have h3 := hμle x hx u hu
    linarith
  have hΦ : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart i ∘ c.symm)
      (Metric.ball (c z) (2 * s)) :=
    (L.chart_smooth i).comp (hcs.mono (Metric.ball_subset_closedBall.trans
      (hsubT (b := 2 * s) (by linarith)))) fun x hx =>
        hiD ⟨x, Metric.ball_subset_closedBall hx, rfl⟩
  have hwb : dist (c w) (c z) < s / 2 := hw.2
  have hball' : Metric.closedBall (c w) (s / 2) ⊆ Metric.closedBall (c z) s := by
    intro x hx
    rw [Metric.mem_closedBall] at hx ⊢
    linarith [dist_triangle x (c w) (c z)]
  have hball : Metric.closedBall (c w) (s / 2) ⊆ Metric.ball (c z) (2 * s) :=
    hball'.trans (Metric.closedBall_subset_ball (by linarith))
  have hΦw : (L.chart i ∘ c.symm) (c w) = L.chart i w := by
    simp only [Function.comp_apply, c.left_inv hw.1]
  apply IsParabolicBoundRadius.le_radius
  refine And.intro hρ'0 ?_
  intro s' _ hst q hq
  have hq' : riemannianEDistOf ((X (L.subsequence i)).data.S.base.metric (t (L.subsequence i)))
      ((L.chart i ∘ c.symm) (c w)) q < ENNReal.ofReal (Real.sqrt (μ / 2) * (s / 2)) := by
    rw [hΦw]
    exact hq.trans_le (ENNReal.ofReal_le_ofReal hρr)
  obtain ⟨x, hx, rfl⟩ := RicciFlow.Geometry.chartBallCapture'.{u} E n
    (X (L.subsequence i)).data.M
    ((X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))) (L.chart i ∘ c.symm)
    (Metric.ball (c z) (2 * s)) (c w) (s / 2) (μ / 2) hdim.symm Metric.isOpen_ball hΦ
    (half_pos hμ) hball (fun x hx => hlow x (hball' hx)) q hq'
  have hτ : s' - t (L.subsequence i) ∈ Icc (-θ) θ := by
    have h1 := abs_le.1 (hst.trans hρθ)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hb := hiB _ hτ x (hball' hx)
  have hs' : t (L.subsequence i) + (s' - t (L.subsequence i)) = s' := by ring
  rw [hs'] at hb
  change Real.sqrt (normSq0S ((X (L.subsequence i)).data.S.base.metric s')
    ((L.chart i ∘ c.symm) x) 4
    (metricRm04 ((X (L.subsequence i)).data.S.base.metric s') ((L.chart i ∘ c.symm) x))) ≤
      ρ'⁻¹ ^ 2
  rw [metricRm04_apply]
  have hsq : Real.sqrt (normSq0S ((X (L.subsequence i)).data.S.base.metric s')
      ((L.chart i ∘ c.symm) x) 4
      (metricRm04At ((X (L.subsequence i)).data.S.base.metric s') ((L.chart i ∘ c.symm) x))) ≤
      Real.sqrt (max B 0) := Real.sqrt_le_sqrt (hb.trans (le_max_left _ _))
  linarith

/-- **The curvature child, proved** (`WeakBckwdsDevSliceChartCurvFloorStatement`; see the
module docstring). -/
theorem weakBckwdsDevSliceChartCurvFloor : WeakBckwdsDevSliceChartCurvFloorStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L ξ hξ θ₀ V hcl hsub hD
  -- the rows are eventually regular on `[t_i - 1, t_i + 1]`
  have hreg : ∀ᶠ i in atTop, Icc (t (L.subsequence i) - 1) (t (L.subsequence i) + 1) ⊆
      (X (L.subsequence i)).domain.regular := by
    filter_upwards [L.strictMono.tendsto_atTop.eventually
      (h.window_tendsto.eventually_ge_atTop 3)] with i hi
    have hti := ht (L.subsequence i)
    have hks := h.kernel_start (L.subsequence i)
    refine (Icc_subset_Icc ?_ ?_).trans (h.regular (L.subsequence i))
    · linarith [hti.2]
    · linarith [hti.1]
  have hloc := L.toSplitStaticLimitGen.exists_nhds_curvatureRadius_floor hdim hreg
  choose O hOo hwO ρ hρ hρev using hloc
  obtain ⟨T, hT⟩ := hcl.elim_finite_subcover (fun w : closure V => O w) (fun w => hOo w)
    (fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, hwO w⟩)
  set ρ₀ : ℝ := (1 + ∑ i ∈ T, (ρ i)⁻¹)⁻¹ with hρ₀
  have hsum0 : 0 ≤ ∑ i ∈ T, (ρ i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hρ i)).le
  have hρ₀pos : 0 < ρ₀ := inv_pos.2 (by linarith)
  have hρ₀le : ∀ i ∈ T, ρ₀ ≤ ρ i := by
    intro i hi
    rw [hρ₀]
    refine (inv_le_comm₀ (by linarith) (hρ i)).2 ?_
    have := Finset.single_le_sum (f := fun j : closure V => (ρ j)⁻¹)
      (fun j _ => (inv_pos.2 (hρ j)).le) hi
    linarith
  refine ⟨ρ₀, hρ₀pos, ?_⟩
  have hall : ∀ᶠ j in atTop, ∀ i ∈ T, ∀ w' ∈ O i, ∀ D' : RealTimeInterval,
      ENNReal.ofReal (ρ i) ≤ curvatureRadius ((X (L.subsequence j)).data.S.timeRestrict D')
        (L.chart j w') (t (L.subsequence j)) :=
    (eventually_all_finset T).2 fun i _ => hρev i
  filter_upwards [hξ.tendsto_atTop.eventually hall] with j hj w hw
  obtain ⟨i, hiT, hwi⟩ := mem_iUnion₂.1 (hT hw)
  have e : (weakBckwdsDevSlabRows h L hξ hD j).T -
      ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j))) = t (L.subsequence (ξ j)) := by
    change (X (L.subsequence (ξ j))).time - _ = _
    ring
  rw [e]
  exact (ENNReal.ofReal_le_ofReal (hρ₀le i hiT)).trans (hj i hiT w hwi _)

/-- **The slice chart floor, proved**: `weakBckwdsDevSliceChartFloor_of_curvFloor` over the
proved curvature child. -/
theorem weakBckwdsDevSliceChartFloor : WeakBckwdsDevSliceChartFloorStatement.{u} E :=
  weakBckwdsDevSliceChartFloor_of_curvFloor weakBckwdsDevSliceChartCurvFloor

end RicciFlow.Bamler.Structure
