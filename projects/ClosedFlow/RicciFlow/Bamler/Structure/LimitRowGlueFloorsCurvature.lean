/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsCurvatureJet
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsChildren
import RicciFlow.Bamler.Structure.Thm1560RowGramSmoothProof
import RicciFlow.Bamler.Structure.LimitRowStarDim
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Curvature.IndexCoefficients

/-! # The curvature child of the glued-map radius floor

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21(a), order `2`), for the maps `ψ_k = G.map k` of a
gluing core `G` (`LimitRowGlueMapsCore`).

`limitRowGlueFloorsCurvature` proves `LimitRowGlueFloorsCurvatureStatement E`
(`LimitRowGlueFloorsChildren.lean`): on a compact `L' ⊆ ℛ*`, `|Rm_{g_k(T_k + t(x))}|(ψ_k x)`
is bounded for large `k`.

*Proof.*

* `LimitRowGlueMapsCore.contDiffOn_rowMetricCoord`: the row Gram reads of `ψ_k` are jointly
  smooth on chart regions of `U_k` (`joint_smooth`, as `thm1560RowGramSmooth`).
* `LimitRowGlueMapsCore.exists_eventually_normSq_rm04_le_chart`: on a compact set `K` of chart
  coordinates of `ℛ*`, the row Gram matrices converge in `C^∞` (`joint_metric`), so their
  spatial two-jets are eventually non-degenerate with bounded `rmNormJet`
  (`eventually_rmNormJet_le`), and `|Rm_{g_k}|²(ψ_k ·) = rmNormJet` of those jets
  (`normSq_rm04_eq_rmNormJet_of_det`; `dim c = dim E` by `limitRowStarDim`).
* `exists_nhds_chartCoords`: each point of `ℛ*` has a neighbourhood whose points are the chart
  points of one compact set of chart coordinates inside `ℛ*`.
* Finitely many such neighbourhoods cover `L'`; `|Rm|` of the row solution is
  `curvDerivNorm 0` (`sqrt_rm04_le_of_curvDerivNorm`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-! ## Joint smoothness of the row Gram reads of the glued maps -/

/-- **Joint smoothness of the row Gram reads of `ψ_k`** (as `thm1560RowGramSmooth`): on
`lrstChartRegion c c' U_k` the time `T_k + σ` lies in the regular slab of the row (`hlt`), and
the read of `ψ_k` is jointly smooth there (`joint_smooth`). -/
theorem LimitRowGlueMapsCore.contDiffOn_rowMetricCoord
    (G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hR κ)
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (k : ℕ) (hk : M ≤ κ k) :
    ContDiffOn ℝ ∞
      (lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (G.map k) c c')
      (lrstChartRegion c c' (G.domain k)) := by
  set Zk := Z (φ (κ k)) with hZk
  have hJ := G.joint_smooth c k c' hc'
  have hO := isOpen_lrstChartRegion₀ c c' (G.domain_open k)
  have hlt' : Zk.shiftStart < a := by
    have h := hlt (κ k - M)
    rwa [Nat.sub_add_cancel hk] at h
  intro q hq
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have hσ : q.1 ∈ Ioo a 0 := by
    obtain ⟨hsw, -⟩ := G.domain_subset k (hq3 (interior_subset hq1))
    simpa only [RegularChart.toSpaceTime_time] using hsw
  have hp₀ : (q.1, q.2.1) ∈ lrstChartRegion₀ c c' (G.domain k) := ⟨hq1, hq2, hq3⟩
  have hF := (hJ _ hp₀).contMDiffAt (hO.mem_nhds hp₀)
  have htime : Zk.T + (q.1, q.2.1).1 ∈ Ioo (splittingStart Zk.T Zk.tolerance 1) Zk.T := by
    rw [LimitRow.shiftStart_eq] at hlt'
    exact ⟨by simp only; linarith [hσ.1], by simp only; linarith [hσ.2]⟩
  have hB := contDiffAt_pullbackMetricCoefficients_partial Zk.isSolutionOn.smoothMetric
    isOpen_Ioo Zk.regularSlab Zk.T hF htime
  have hcomp := ((hB.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
    ).clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hev : ∀ᶠ x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) in 𝓝 q, x.1 ∈ interior c.times :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hq1)
  filter_upwards [hev] with x hx
  have hx' : x.1 ∈ c.times := interior_subset hx
  simp only [lrstRowMetricCoord, hx', ↓reduceDIte, Function.comp_apply,
    DifferentialGeometry.Geometry.pullbackMetricCoefficients_apply,
    lrstRead_slice_eq _ _ c c' hx']
  rfl

/-! ## Curvature bounds on chart compacta -/

open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry in
/-- **`|Rm|²` along `ψ_k` is eventually bounded on chart compacta of `ℛ*`** (Theorem 9.21(a)
at order `2`). On an open `U₀ ⊇ K` (chart region over `U_N`, at the times of a slab of the
chart flow), the row Gram matrices `G_n → G` in `C^∞` (`joint_metric`), the limit two-jets are
non-degenerate, so eventually the row two-jets are non-degenerate with `rmNormJet ≤ B`
(`eventually_rmNormJet_le`), and `|Rm_{g_k}|²(ψ_k ·)` is `rmNormJet` of the row two-jet
(`normSq_rm04_eq_rmNormJet_of_det`). -/
theorem LimitRowGlueMapsCore.exists_eventually_normSq_rm04_le_chart
    (G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hR κ)
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hκ : StrictMono κ) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))}
    (hKsub : K ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat))
    (hKc : IsCompact K) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ K, ∀ hq : q.1 ∈ c.times,
      normSq0S ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1))
        (G.map k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩))) 4
        (metricRm04At ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1))
          (G.map k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)))) ≤ B := by
  classical
  rcases K.eq_empty_or_nonempty with hK0 | ⟨q₀, hq₀⟩
  · exact ⟨0, Eventually.of_forall fun k q hq => absurd (hK0 ▸ hq) (notMem_empty q)⟩
  have hq₀t : q₀.1 ∈ c.times := interior_subset (hKsub hq₀).1
  have hd : c.dim = Module.finrank ℝ E :=
    limitRowStarDim Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat c
      (c'.symm q₀.2, ⟨q₀.1, hq₀t⟩) ((hKsub hq₀).2.2 hq₀t)
  have hdimV : Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have hmd : c'.MDifferentiable (𝓡 c.dim) (𝓡 c.dim) := mdifferentiable_of_mem_atlas hc'
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  -- a slab `[c₁, d₁]` of chart times whose interior contains the times of `K`
  have hKt : IsCompact (Prod.fst '' K) := hKc.image continuous_fst
  obtain ⟨t₀, ht₀⟩ := hKt.exists_isLeast ⟨q₀.1, q₀, hq₀, rfl⟩
  obtain ⟨t₁, ht₁⟩ := hKt.exists_isGreatest ⟨q₀.1, q₀, hq₀, rfl⟩
  have hint : ∀ t ∈ Prod.fst '' K, t ∈ interior c.times := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hKsub hq).1
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.1 isOpen_interior t₀ (hint t₀ ht₀.1)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 isOpen_interior t₁ (hint t₁ ht₁.1)
  have hc₁ : t₀ - δ₀ / 2 ∈ c.times := interior_subset (hball₀ (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith⟩))
  have hd₁ : t₁ + δ₁ / 2 ∈ c.times := interior_subset (hball₁ (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith⟩))
  have ht01 : t₀ ≤ t₁ := ht₀.2 ht₁.1
  have hcd : t₀ - δ₀ / 2 < t₁ + δ₁ / 2 := by linarith
  have hslab : Icc (t₀ - δ₀ / 2) (t₁ + δ₁ / 2) ⊆ c.times := c.ordConnected_times.out hc₁ hd₁
  have hSol := c.isRicciFlowOn.isSolutionOn_closed hcd hslab
  have hP : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      pullbackMetricCoefficients (c.metric q.1) c'.symm q.2)
      (Ioo (t₀ - δ₀ / 2) (t₁ + δ₁ / 2) ×ˢ c'.target) :=
    ChartScalar.contDiffOn_joint_pullbackMetricCoefficients hSol.smoothMetric isOpen_Ioo
      (fun t ht => ht) c'.open_target hcs
  -- the index `N` with the chart image of `K` in `U_N`
  set d₀ := c.toSpaceTime (c'.symm q₀.2, ⟨q₀.1, hq₀t⟩) with hd₀
  have hrc : ContinuousOn (lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c') K :=
    (continuousOn_lrstRead_id c c' d₀).mono fun q hq =>
      ⟨interior_subset (hKsub hq).1, (hKsub hq).2.1⟩
  have hKst : lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c' '' K ⊆
      limitRowStar Z φ R C M a hI hIn hcompat := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d₀ _ q).1 (hKsub hq)).2.2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (G.exhausts _ (hKc.image_of_continuousOn hrc) hKst)
  set N := max N₀ M with hN
  set U₀ := lrstChartRegion₀ c c' (G.domain N) ∩
    (Ioo (t₀ - δ₀ / 2) (t₁ + δ₁ / 2) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin c.dim)))) with hU₀
  have hU₀o : IsOpen U₀ :=
    (isOpen_lrstChartRegion₀ c c' (G.domain_open N)).inter (isOpen_Ioo.prod isOpen_univ)
  have hKU₀ : K ⊆ U₀ := by
    intro q hq
    have hdom := hN₀ N (le_max_left _ _) ⟨q, hq, rfl⟩
    refine ⟨(mem_lrstChartRegion₀_iff c c' d₀ _ q).2 ⟨(hKsub hq).1, (hKsub hq).2.1, hdom⟩,
      ⟨?_, ?_⟩, mem_univ _⟩
    · linarith [ht₀.2 ⟨q, hq, rfl⟩]
    · linarith [ht₁.2 ⟨q, hq, rfl⟩]
  have hU₀sub (n : ℕ) : U₀ ⊆ lrstChartRegion₀ c c' (G.domain (n + N)) := fun q hq =>
    ⟨hq.1.1, hq.1.2.1, fun h => G.domain_mono (by omega) (hq.1.2.2 h)⟩
  have hU₀P : U₀ ⊆ Ioo (t₀ - δ₀ / 2) (t₁ + δ₁ / 2) ×ˢ c'.target := fun q hq =>
    ⟨hq.2.1, hq.1.2.1⟩
  have hU₀R : U₀ ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) :=
    fun q hq => ⟨hq.1.1, hq.1.2.1, fun h => G.domain_subset N (hq.1.2.2 h)⟩
  -- the row and limit Gram matrices
  set bas := chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) with hbas
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) → ℝ, F = fun n =>
        lrstRowMetricCoord (Z (φ (κ (n + N)))).S.base.metric (Z (φ (κ (n + N)))).T
          (G.map (n + N)) c c' := ⟨_, rfl⟩
  have hFs (n : ℕ) : ContDiffOn ℝ ∞ (F n) (lrstChartRegion c c' (G.domain (n + N))) := by
    rw [hFdef]
    exact G.contDiffOn_rowMetricCoord hlt c c' hc' (n + N)
      ((le_max_right N₀ M).trans ((Nat.le_add_left N n).trans (hκ.id_le _)))
  set Gr : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → Fin (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin c.dim))) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ :=
    fun n q i j => F n (q.1, q.2, bas i, bas j) with hGr
  have hF₀O : ContDiffOn ℝ ∞ (lrstChartMetricCoord c c')
      ((fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) ⁻¹' U₀) := by
    have h1 := (hP.mono hU₀P).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun x hx => hx) (s := (fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) ⁻¹' U₀)
    exact (h1.clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).clm_apply
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  set G₀ : ℝ × EuclideanSpace ℝ (Fin c.dim) → Fin (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin c.dim))) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ :=
    fun q i j => lrstChartMetricCoord c c' (q.1, q.2, bas i, bas j) with hG₀
  have hG₀eq (t : ℝ) : (fun y => G₀ (t, y)) =
      coefficientGram (pullbackMetricCoefficients (c.metric t) c'.symm) := by
    funext y i j
    rfl
  have hGs (n : ℕ) : ContDiffOn ℝ ∞ (Gr n) U₀ := by
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    refine (hFs n).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      fun q hq => ?_
    exact hU₀sub n hq
  have hG₀s : ContDiffOn ℝ ∞ G₀ U₀ := by
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    exact hF₀O.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      fun q hq => hq
  -- `C^∞` convergence of the Gram matrices on `U₀`
  have hconv : MapCInfConvergenceOnCompacts U₀ Gr G₀ :=
    mapCInfConvergence_gram_of_reads (F := F) (F₀ := lrstChartMetricCoord c c') hU₀o
      (fun n => (hFs n).mono fun x hx => hU₀sub n hx) hF₀O
      fun S hSc hSO p => by
        rw [hFdef]
        exact (G.joint_metric c c' hc' S hSc (fun x hx => hU₀R (hSO hx)) p).comp_subseq
          (φ := fun n => n + N) (fun x y h => Nat.add_lt_add_right h N)
  -- eventual bound of `rmNormJet` of the spatial two-jets on `K`
  have hd₀ : ∀ q ∈ K, (Matrix.of (jet2 (fun y => G₀ (q.1, y)) q.2).1).det ≠ 0 := by
    intro q hq
    rw [hG₀eq q.1]
    exact ChartScalar.det_coefficientGram_ne_zero' fun v hv =>
      pullbackMetricCoefficients_pos (c.metric q.1) (hmd.symm.mfderiv_injective (hKsub hq).2.1) hv
  obtain ⟨B, n₀, hn₀⟩ := eventually_rmNormJet_le hU₀o hKc hKU₀ hGs hG₀s hconv hd₀
  refine ⟨B, eventually_atTop.2 ⟨n₀ + N, fun k hk q hq hq1 => ?_⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + N := ⟨k - N, by omega⟩
  obtain ⟨hdetn, hle⟩ := hn₀ n (by omega) q hq
  set g := (Z (φ (κ (n + N)))).S.base.metric ((Z (φ (κ (n + N)))).T + q.1) with hg
  set Ψ : EuclideanSpace ℝ (Fin c.dim) → (Z (φ (κ (n + N)))).M :=
    fun y => G.map (n + N) (c.toSpaceTime (c'.symm y, ⟨q.1, hq1⟩)) with hΨ
  have hGΨ : coefficientGram (pullbackMetricCoefficients g Ψ) = fun y => Gr n (q.1, y) := by
    funext y i j
    simp only [hGr, hFdef, lrstRowMetricCoord, hq1, ↓reduceDIte, coefficientGram_apply,
      pullbackMetricCoefficients_apply]
    rfl
  have hsl : IsOpen {y : EuclideanSpace ℝ (Fin c.dim) | (q.1, y) ∈ U₀} :=
    hU₀o.preimage (continuous_const.prodMk continuous_id)
  have hGnc : ContinuousOn (fun y => Gr n (q.1, y)) {y | (q.1, y) ∈ U₀} :=
    (hGs n).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => hy
  have hΨs : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ Ψ {y | (q.1, y) ∈ U₀} :=
    (G.slice_smooth c (n + N) q.1 hq1).comp (hcs.mono fun y hy => (hU₀sub n hy).2.1)
      fun y hy => (hU₀sub n hy).2.2 hq1
  have hrow := normSq_rm04_eq_rmNormJet_of_det g hsl hGΨ hGnc hΨs hdimV (hKU₀ hq) hdetn
  have e1 : normSq0S g (G.map (n + N) (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq1⟩))) 4
      (metricRm04At g (G.map (n + N) (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq1⟩)))) =
      rmNormJet _ (jet2 (fun y => Gr n (q.1, y)) q.2) := hrow
  rw [e1]
  exact hle

/-! ## Neighbourhoods of points of `ℛ*` in chart coordinates -/

/-- **Points of `ℛ*` have chart neighbourhoods with compact coordinates.** A point `x ∈ ℛ*` is
`c(p, t)` for a regular chart `c` with `t` interior to the chart times (`ℛ* ⊆ ℛ`, times `< 0`);
with `c' = chartAt p`, a closed ball `K` about `(t, c' p)` lies in the open chart region of
`ℛ*`, and the chart image of the half-size box is a neighbourhood of `x` whose points are
chart points of `K`. -/
theorem exists_nhds_chartCoords (hRt : R.times = Iic 0)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {x : R.flow.SpaceTime} (hx : x ∈ limitRowStar Z φ R C M a hI hIn hcompat) :
    ∃ c : R.flow.RegularChart, ∃ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
      ∃ K : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)), IsCompact K ∧
        K ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) ∧
        ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∃ q ∈ K, ∃ hq : q.1 ∈ c.times,
          c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩) = y := by
  have hreg := limitRowStar_subset_regularPart hRt hS hI hIn hcompat hx
  obtain ⟨c, hct, ⟨p, τ⟩, hpτ⟩ := hreg
  have hx0 : (x.time : ℝ) < 0 := hx.1.2
  have hτx : (τ : ℝ) = x.time := by rw [← hpτ, RegularChart.toSpaceTime_time]
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hRt]; exact h
  have hIic : R.times ∈ 𝓝 (x.time : ℝ) :=
    Filter.mem_of_superset (Iic_mem_nhds hx0) fun r hr => hmem r hr
  rw [nhdsWithin_eq_nhds.2 hIic] at hct
  have hτi : (τ : ℝ) ∈ interior c.times := by
    rw [hτx]
    exact mem_interior_iff_mem_nhds.2 hct
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) p with hc'
  have hc'a : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ p
  have hps : p ∈ c'.source := mem_chart_source _ p
  have hOo : IsOpen (lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat)) :=
    isOpen_lrstChartRegion₀ c c' (isOpen_limitRowStar hRt hS hI hIn hcompat)
  have hq₀ : ((τ : ℝ), c' p) ∈
      lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) := by
    refine ⟨hτi, c'.map_source hps, fun h => ?_⟩
    have hxe : c.toSpaceTime (c'.symm (c' p), ⟨(τ : ℝ), h⟩) = x := by
      rw [c'.left_inv hps]
      exact hpτ
    rw [hxe]
    exact hx
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hOo _ hq₀
  refine ⟨c, c', hc'a, Metric.closedBall ((τ : ℝ), c' p) (ε / 2), isCompact_closedBall _ _,
    (Metric.closedBall_subset_ball (by linarith)).trans hεO, ?_⟩
  set A : Set c.Carrier := c'.source ∩ c' ⁻¹' Metric.ball (c' p) (ε / 2) with hA
  set T : Set c.times := {σ | dist (σ : ℝ) τ < ε / 2} with hT
  have hAn : A ∈ 𝓝 p :=
    inter_mem (c'.open_source.mem_nhds hps)
      ((c'.continuousAt hps).preimage_mem_nhds (Metric.ball_mem_nhds _ (by linarith)))
  have hTn : T ∈ 𝓝 τ :=
    (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const).mem_nhds
      (by simp only [mem_ofPred_eq, dist_self]; linarith)
  refine ⟨c.toSpaceTime '' (A ×ˢ T), ?_, ?_⟩
  · rw [← hpτ]
    exact c.isOpenEmbedding_toSpaceTime.isOpenMap.image_mem_nhds (prod_mem_nhds hAn hTn)
  · rintro _ ⟨⟨z, σ⟩, ⟨hz, hσ⟩, rfl⟩
    refine ⟨((σ : ℝ), c' z), ?_, σ.2, ?_⟩
    · rw [Metric.mem_closedBall, Prod.dist_eq]
      exact max_le (le_of_lt hσ) (le_of_lt hz.2)
    · rw [c'.left_inv hz.1]

/-! ## The curvature child -/

omit [NeZero (Module.finrank ℝ E)] in
/-- **The curvature child of the glued-map radius floor** (Bamler II Theorem 9.21(a) at order
`2`; see the module docstring). -/
theorem limitRowGlueFloorsCurvature : LimitRowGlueFloorsCurvatureStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G L' hL' hL's
  have hloc : ∀ x ∈ L', ∃ U ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ k in atTop, ∀ y ∈ U,
      normSq0S ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + (y.time : ℝ))) (G.map k y) 4
        (metricRm04At ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + (y.time : ℝ)))
          (G.map k y)) ≤ B := by
    intro x hx
    obtain ⟨c, c', hc', K, hKc, hKsub, U, hU, hUK⟩ :=
      exists_nhds_chartCoords hZ.2.1 hS (hL's hx)
    obtain ⟨B, hB⟩ := G.exists_eventually_normSq_rm04_le_chart hlim hZ hlt hS hκ c c' hc'
      hKsub hKc
    refine ⟨U, hU, B, ?_⟩
    filter_upwards [hB] with k hk y hy
    obtain ⟨q, hq, hq1, rfl⟩ := hUK y hy
    have ht : ((c.toSpaceTime (c'.symm q.2, ⟨q.1, hq1⟩)).time : ℝ) = q.1 :=
      RegularChart.toSpaceTime_time _ _
    rw [ht]
    exact hk q hq hq1
  choose! U hU B hB using hloc
  obtain ⟨t, htL, hcover⟩ := hL'.elim_nhds_subcover U hU
  refine ⟨Real.sqrt (∑ x ∈ t, |B x|), ?_⟩
  filter_upwards [(Filter.eventually_all_finset t).2 fun x hx => hB x (htL x hx)] with k hk
  intro x hx
  obtain ⟨x₀, hx₀, hxU⟩ := mem_iUnion₂.1 (hcover hx)
  refine sqrt_rm04_le_of_curvDerivNorm _ _ _ _ ?_
  change Real.sqrt (normSq0S ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + (x.time : ℝ)))
    (G.map k x) 4 (metricRm04 ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + (x.time : ℝ)))
      (G.map k x))) ≤ _
  rw [metricRm04_apply]
  refine Real.sqrt_le_sqrt ((hk x₀ hx₀ x hxU).trans ?_)
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun y => |B y|) (fun y _ => abs_nonneg _) hx₀)

end RicciFlow.Bamler.Structure
