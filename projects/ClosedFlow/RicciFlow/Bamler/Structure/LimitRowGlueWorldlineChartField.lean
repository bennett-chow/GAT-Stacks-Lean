/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsSlice
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsWorldlineChart
import RicciFlow.Bamler.Structure.LimitRowGlueWorldlineChartFieldCalculus

/-! # The chart field child of the chart worldlines

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21(a)), for the maps `ψ_k = G.map k` of a gluing core.

`limitRowGlueWorldlineChartField` proves `LimitRowGlueWorldlineChartFieldStatement E`
(`LimitRowGlueFloorsWorldlineChart.lean`), and `limitRowGlueFloorsWorldlineChart` the chart
worldline statement through `limitRowGlueFloorsWorldlineChart_of_field`.

*Proof.* Let `K_b = B̄(w, 3ε/2) ⊆ B(w, 2ε)`. As in `exists_nhds_sliceCapture`, the limit chart
metrics are uniformly coercive on `K_b` (`exists_coercive_of_pos_on`), so by `joint_metric` at
order `0` the pulled back row metrics satisfy `G_k(v, v) ≥ (c/2)|v|²` on `K_b` for `k ≥ k₀`.
By `time_vector` at order `0`, `|g_k(∂_σΨ_k, d_zΨ_k u)| ≤ (c/2) δ` on `K_b` for `|u| ≤ 1` and
`k ≥ k₁`. For `k` past both and with the chart image of `K_b` inside `U_k` (`exhausts`), the read
`Ψ_k` is smooth near `K_b` (`joint_smooth`), `d_zΨ_k` is invertible there (coercivity and
`limitRowStarDim`), and `X_k = wcfField E Ψ_k = -(d_zΨ_k)⁻¹ ∂_σΨ_k` has `dΨ_k(1, X_k) = 0`
(`wcfField_spec`), `|X_k| ≤ δ` (`wcf_norm_le`), and is `C¹` on `B(w, 3ε/2)`
(`wcfField_contDiffAt`), hence Lipschitz on `B̄(w, ε)` (`wcf_lipschitzOnWith`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The chart field child** (Bamler II Theorem 9.21(a); see the module docstring). -/
theorem limitRowGlueWorldlineChartField : LimitRowGlueWorldlineChartFieldStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G c c' hc' w ε hε hball δ hδ
  classical
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall w (3 * ε / 2) with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall w _
  have hKbs : Kb ⊆ lrstChartRegion₀ c c' Star :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hw : w ∈ lrstChartRegion₀ c c' Star := hball (Metric.mem_ball_self (by linarith))
  have hwt : w.1 ∈ c.times := interior_subset hw.1
  have hd : c.dim = Module.finrank ℝ E :=
    limitRowStarDim Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat c
      (c'.symm w.2, ⟨w.1, hwt⟩) (hw.2.2 hwt)
  -- a slab of chart times around the times of `K_b`
  have hmemt : ∀ s : ℝ, |s - w.1| < 2 * ε → s ∈ c.times := by
    intro s hs
    have hb : (s, w.2) ∈ Metric.ball w (2 * ε) := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hs (by linarith)
    exact interior_subset (hball hb).1
  set lo : ℝ := w.1 - 7 * ε / 4 with hlo
  set hi : ℝ := w.1 + 7 * ε / 4 with hhi
  have hlot : lo ∈ c.times := hmemt _ (by rw [abs_lt]; constructor <;> linarith)
  have hhit : hi ∈ c.times := hmemt _ (by rw [abs_lt]; constructor <;> linarith)
  have hslab : Icc lo hi ⊆ c.times := c.ordConnected_times.out hlot hhit
  have hlohi : lo < hi := by linarith
  have hSol := c.isRicciFlowOn.isSolutionOn_closed hlohi hslab
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hmd : c'.MDifferentiable (𝓡 c.dim) (𝓡 c.dim) := mdifferentiable_of_mem_atlas hc'
  have hP : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      pullbackMetricCoefficients (c.metric q.1) c'.symm q.2) (Ioo lo hi ×ˢ c'.target) :=
    ChartScalar.contDiffOn_joint_pullbackMetricCoefficients hSol.smoothMetric isOpen_Ioo
      (fun t ht => ht) c'.open_target hcs
  have hKbP : Kb ⊆ Ioo lo hi ×ˢ c'.target := by
    intro q hq
    have h1 : |q.1 - w.1| ≤ 3 * ε / 2 := by
      have h2 := Metric.mem_closedBall.1 hq
      rw [Prod.dist_eq] at h2
      rw [← Real.dist_eq]
      exact (le_max_left _ _).trans h2
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    exact ⟨⟨by linarith, by linarith⟩, (hKbs hq).2.1⟩
  -- uniform coercivity of the limit chart metrics on `K_b`
  obtain ⟨cc, hcc, hcoer⟩ := exists_coercive_of_pos_on hKbc
    (B := fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      pullbackMetricCoefficients (c.metric q.1) c'.symm q.2)
    (hP.continuousOn.mono hKbP)
    (fun q hq v hv => pullbackMetricCoefficients_pos (c.metric q.1)
      (hmd.symm.mfderiv_injective (hKbs hq).2.1) hv)
  -- `C⁰` convergence of the pulled back row metrics on `K_b × B̄ × B̄`
  set S4 : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)) :=
    (fun p : (ℝ × EuclideanSpace ℝ (Fin c.dim)) ×
        (EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) =>
      (p.1.1, p.1.2, p.2.1, p.2.2)) ''
      (Kb ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1)) with hS4
  have hS4c : IsCompact S4 :=
    (hKbc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image
      (by fun_prop)
  have hS4s : S4 ⊆ lrstChartRegion c c' Star := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hKbs hp.1).1, (hKbs hp.1).2.1, (hKbs hp.1).2.2⟩
  obtain ⟨k₀, hk₀⟩ := G.joint_metric c c' hc' S4 hS4c hS4s 0 (cc / 2) (by positivity)
  have hlower : ∀ k, k₀ ≤ k → ∀ q ∈ Kb, ∀ hq : q.1 ∈ c.times,
      ∀ v : EuclideanSpace ℝ (Fin c.dim), cc / 2 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients
        ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1))
        (lrstSliceRead (G.map k) c c' q.1 hq) q.2 v v := by
    intro k hk q hq hq1
    refine le_mul_norm_sq_of_sphere fun u hu => ?_
    have hu1 : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 :=
      mem_closedBall_zero_iff.2 hu.le
    have hm : ((q.1, q.2, u, u) : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) ∈ S4 :=
      ⟨((q.1, q.2), (u, u)), ⟨hq, hu1, hu1⟩, rfl⟩
    have hb := hk₀ k hk 0 le_rfl _ hm
    simp only [CheegerGromovCompactness.mapDerivNorm, norm_iteratedFDeriv_zero,
      Real.norm_eq_abs] at hb
    have he1 : lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (G.map k) c c'
        (q.1, q.2, u, u) = pullbackMetricCoefficients
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1))
          (lrstSliceRead (G.map k) c c' q.1 hq1) q.2 u u := by
      simp only [lrstRowMetricCoord, hq1, ↓reduceDIte]
      rfl
    have he2 : lrstChartMetricCoord c c' (q.1, q.2, u, u) =
        pullbackMetricCoefficients (c.metric q.1) c'.symm q.2 u u := rfl
    have hc := hcoer q hq u hu
    rw [he1, he2] at hb
    linarith [(abs_le.1 hb).1]
  -- `C⁰` smallness of the mixed coefficient on `K_b × B̄`
  set S3 : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) :=
    (fun p : (ℝ × EuclideanSpace ℝ (Fin c.dim)) × EuclideanSpace ℝ (Fin c.dim) =>
      (p.1.1, p.1.2, p.2)) '' (Kb ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1)
    with hS3
  have hS3c : IsCompact S3 := (hKbc.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hS3s : S3 ⊆ lrstChartRegion c c' Star := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hKbs hp.1).1, (hKbs hp.1).2.1, (hKbs hp.1).2.2⟩
  obtain ⟨k₁, hk₁⟩ := G.time_vector c c' hc' S3 hS3c hS3s 0 (cc / 2 * δ) (by positivity)
  have htime : ∀ k, k₁ ≤ k → ∀ q ∈ Kb, ∀ u : EuclideanSpace ℝ (Fin c.dim), ‖u‖ ≤ 1 →
      |lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (G.map k)
        (Z (φ (κ k))).p c c' (q.1, q.2, u)| ≤ cc / 2 * δ := by
    intro k hk q hq u hu
    have hm : ((q.1, q.2, u) : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)) ∈ S3 :=
      ⟨((q.1, q.2), u), ⟨hq, mem_closedBall_zero_iff.2 hu⟩, rfl⟩
    have hb := hk₁ k hk 0 le_rfl _ hm
    simpa only [CheegerGromovCompactness.mapDerivNorm, norm_iteratedFDeriv_zero,
      Real.norm_eq_abs, sub_zero] using hb
  -- the compact `L'`: the chart image of `K_b`
  set d₀ := c.toSpaceTime (c'.symm w.2, ⟨w.1, hwt⟩) with hd₀
  set Lr := lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c' '' Kb with hLrdef
  have hrc : ContinuousOn (lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c') Kb :=
    (continuousOn_lrstRead_id c c' d₀).mono fun q hq =>
      ⟨interior_subset (hKbs hq).1, (hKbs hq).2.1⟩
  have hLrc : IsCompact Lr := hKbc.image_of_continuousOn hrc
  have hLrs : Lr ⊆ Star := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d₀ _ q).1 (hKbs hq)).2.2
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop k₁, G.exhausts Lr hLrc hLrs]
    with k hk0 hk1 hkdom
  set Ψ := lrstRead (G.map k) (Z (φ (κ k))).p c c' with hΨ
  have hreg : ∀ q ∈ Kb, q ∈ lrstChartRegion₀ c c' (G.domain k) := fun q hq =>
    (mem_lrstChartRegion₀_iff c c' d₀ _ q).2 ⟨(hKbs hq).1, (hKbs hq).2.1, hkdom ⟨q, hq, rfl⟩⟩
  have hO : IsOpen (lrstChartRegion₀ c c' (G.domain k)) :=
    isOpen_lrstChartRegion₀ c c' (G.domain_open k)
  have hsm : ∀ q ∈ Kb,
      ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞ Ψ q :=
    fun q hq => (G.joint_smooth c k c' hc').contMDiffAt (hO.mem_nhds (hreg q hq))
  have hmdq : ∀ q ∈ Kb, MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψ q :=
    fun q hq => (hsm q hq).mdifferentiableAt (by simp)
  have hslice : ∀ (σ : ℝ) (hσ : σ ∈ c.times),
      (fun z' => Ψ (σ, z')) = lrstSliceRead (G.map k) c c' σ hσ := by
    intro σ hσ
    funext z'
    simp only [hΨ, lrstRead, hσ, ↓reduceDIte]
  -- coercivity and smallness for `d_zΨ`
  have hcoerA : ∀ q ∈ Kb, ∀ v : EuclideanSpace ℝ (Fin c.dim), cc / 2 * ‖v‖ ^ 2 ≤
      ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1)).inner (Ψ q)
        (wcfSpaceDeriv E Ψ q v) (wcfSpaceDeriv E Ψ q v) := by
    rintro ⟨σ, z⟩ hq v
    have hσ : σ ∈ c.times := interior_subset (hKbs hq).1
    have h := hlower k hk0 (σ, z) hq hσ v
    dsimp only at h
    rw [pullbackMetricCoefficients_apply, ← hslice σ hσ,
      wcf_mfderiv_slice_right (hmdq _ hq)] at h
    exact h
  have htimeA : ∀ q ∈ Kb, ∀ u : EuclideanSpace ℝ (Fin c.dim), ‖u‖ ≤ 1 →
      |((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1)).inner (Ψ q)
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψ q
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin c.dim))))
        (wcfSpaceDeriv E Ψ q u)| ≤ cc / 2 * δ := by
    rintro ⟨σ, z⟩ hq u hu
    have h := htime k hk1 (σ, z) hq u hu
    simp only [lrstTimeCoord] at h
    rw [← hΨ, wcf_mfderiv_slice_left (hmdq _ hq), wcf_mfderiv_slice_right (hmdq _ hq)] at h
    exact h
  have hinv : ∀ q ∈ Kb, (wcfSpaceDeriv E Ψ q).IsInvertible := by
    intro q hq
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) (Ψ q)) :=
      inferInstanceAs (FiniteDimensional ℝ E)
    have hdimT : Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) =
        Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (Ψ q)) := by
      change _ = Module.finrank ℝ E
      exact hdimE
    exact wcf_isInvertible_of_coercive (by positivity) hdimT (hcoerA q hq)
  -- the field
  have hεK : Metric.closedBall w ε ⊆ Kb := Metric.closedBall_subset_closedBall (by linarith)
  have hV : Metric.ball w (3 * ε / 2) ⊆ Kb := Metric.ball_subset_closedBall
  obtain ⟨K, hK⟩ := wcf_lipschitzOnWith Metric.isOpen_ball (isCompact_closedBall w ε)
    (convex_closedBall w ε) (Metric.closedBall_subset_ball (by linarith))
    fun q hq => wcfField_contDiffAt hdimE Metric.isOpen_ball
      (fun q' hq' => (hsm q' (hV hq')).of_le ENat.LEInfty.out)
      (fun q' hq' => hinv q' (hV hq')) hq
  refine ⟨wcfField E Ψ, K, hK, fun q hq => ?_⟩
  have hqK := hεK hq
  exact ⟨wcf_norm_le (by positivity) hδ.le (wcfSpaceDeriv_wcfField (hinv q hqK))
    (hcoerA q hqK _) (htimeA q hqK), hmdq q hqK, wcfField_spec (hinv q hqK)⟩

/-- **The chart worldline child**, through the chart field child. -/
theorem limitRowGlueFloorsWorldlineChart : LimitRowGlueFloorsWorldlineChartStatement.{u} E :=
  limitRowGlueFloorsWorldlineChart_of_field limitRowGlueWorldlineChartField

end RicciFlow.Bamler.Structure
