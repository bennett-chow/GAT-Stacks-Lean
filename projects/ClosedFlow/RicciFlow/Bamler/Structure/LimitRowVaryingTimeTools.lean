/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowImageWorldlineStaticProof
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlue

/-! # Varying-time tools for glued maps along a subsequence

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21(a)).

`LimitRowSpacetimeMapsAlong'.chartField` is the chart field of the proved
`limitRowGlueWorldlineChartField` (`LimitRowGlueWorldlineChartField.lean`) for glued maps
`D : LimitRowSpacetimeMapsAlong'` along any `κ`, with no slab-limit, tolerance or `Setting`
hypothesis: its proof reads only `joint_metric`, `time_vector`, `joint_smooth`, `exhausts`,
`domain_open` and `dim_eq`, all fields of `D`. Its integral curves
(`iws_worldline_of_small_field`) move the image of a chart point to a chart point at a nearby
time. `LimitRowSpacetimeMapsAlong'.chartLower` is the uniform coercivity of the pulled back row
metrics on the same coordinate ball, used by the ball capture at varying times.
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

/-- **Uniform coercivity of the pulled back row metrics on a coordinate ball.** For glued maps
`D` along `κ`, a regular chart `c`, an atlas chart `c'` and a coordinate ball with
`B(w, 2ε)` in the chart region of `ℛ*`, there are `λ > 0` and `k₀` with
`λ |v|² ≤ (Ψ_k^σ)^* g_k(T_k + σ)(v, v)` on `B̄(w, 3ε/2)` for `k ≥ k₀`. -/
theorem LimitRowSpacetimeMapsAlong'.chartLower [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ)
    (c : R.flow.RegularChart) {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball w (2 * ε) ⊆
      lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat)) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ q ∈ Metric.closedBall w (3 * ε / 2),
      ∀ hq : q.1 ∈ c.times, ∀ v : EuclideanSpace ℝ (Fin c.dim), lam * ‖v‖ ^ 2 ≤
        pullbackMetricCoefficients ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1))
          (lrstSliceRead (D.map k) c c' q.1 hq) q.2 v v := by
  classical
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall w (3 * ε / 2) with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall w _
  have hKbs : Kb ⊆ lrstChartRegion₀ c c' Star :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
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
  obtain ⟨k₀, hk₀⟩ := D.joint_metric c c' hc' S4 hS4c hS4s 0 (cc / 2) (by positivity)
  have hlower : ∀ k, k₀ ≤ k → ∀ q ∈ Kb, ∀ hq : q.1 ∈ c.times,
      ∀ v : EuclideanSpace ℝ (Fin c.dim), cc / 2 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients
        ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1))
        (lrstSliceRead (D.map k) c c' q.1 hq) q.2 v v := by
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
    have he1 : lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (D.map k) c c'
        (q.1, q.2, u, u) = pullbackMetricCoefficients
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1))
          (lrstSliceRead (D.map k) c c' q.1 hq1) q.2 u u := by
      simp only [lrstRowMetricCoord, hq1, ↓reduceDIte]
      rfl
    have he2 : lrstChartMetricCoord c c' (q.1, q.2, u, u) =
        pullbackMetricCoefficients (c.metric q.1) c'.symm q.2 u u := rfl
    have hc := hcoer q hq u hu
    rw [he1, he2] at hb
    linarith [(abs_le.1 hb).1]
  exact ⟨cc / 2, by positivity, k₀, hlower⟩

/-- **The chart field of glued maps along `κ`** (`limitRowGlueWorldlineChartField` for
`D : LimitRowSpacetimeMapsAlong'`, with no slab-limit or `Setting` hypothesis). If
`B(w, 2ε)` lies in the chart region of `ℛ*`, then for every `δ > 0` and all large `k` there is
a Lipschitz field `X` on `B̄(w, ε)` with `|X| ≤ δ` and `dΨ_k(1, X) = 0`,
`Ψ_k = lrstRead ψ_k p_k c c'`. -/
theorem LimitRowSpacetimeMapsAlong'.chartField [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ)
    (c : R.flow.RegularChart) {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball w (2 * ε) ⊆
      lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k in atTop,
      ∃ X : ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim), ∃ K : ℝ≥0,
        LipschitzOnWith K X (Metric.closedBall w ε) ∧ ∀ q ∈ Metric.closedBall w ε,
          ‖X q‖ ≤ δ ∧
          MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E)
            (lrstRead (D.map k) (Z (φ (κ k))).p c c') q ∧
          mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E)
            (lrstRead (D.map k) (Z (φ (κ k))).p c c') q (1, X q) = 0 := by
  classical
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall w (3 * ε / 2) with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall w _
  have hKbs : Kb ⊆ lrstChartRegion₀ c c' Star :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hw : w ∈ lrstChartRegion₀ c c' Star := hball (Metric.mem_ball_self (by linarith))
  have hwt : w.1 ∈ c.times := interior_subset hw.1
  have hd : c.dim = Module.finrank ℝ E := D.dim_eq c (c'.symm w.2, ⟨w.1, hwt⟩) (hw.2.2 hwt)
  obtain ⟨lam, hlam, k₀, hlower⟩ := D.chartLower c hc' w hε hball
  -- `C⁰` smallness of the mixed coefficient on `K_b × B̄`
  set S3 : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) :=
    (fun p : (ℝ × EuclideanSpace ℝ (Fin c.dim)) × EuclideanSpace ℝ (Fin c.dim) =>
      (p.1.1, p.1.2, p.2)) '' (Kb ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1)
    with hS3
  have hS3c : IsCompact S3 := (hKbc.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hS3s : S3 ⊆ lrstChartRegion c c' Star := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hKbs hp.1).1, (hKbs hp.1).2.1, (hKbs hp.1).2.2⟩
  obtain ⟨k₁, hk₁⟩ := D.time_vector c c' hc' S3 hS3c hS3s 0 (lam * δ) (by positivity)
  have htime : ∀ k, k₁ ≤ k → ∀ q ∈ Kb, ∀ u : EuclideanSpace ℝ (Fin c.dim), ‖u‖ ≤ 1 →
      |lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (D.map k)
        (Z (φ (κ k))).p c c' (q.1, q.2, u)| ≤ lam * δ := by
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
  filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop k₁, D.exhausts Lr hLrc hLrs]
    with k hk0 hk1 hkdom
  set Ψ := lrstRead (D.map k) (Z (φ (κ k))).p c c' with hΨ
  have hreg : ∀ q ∈ Kb, q ∈ lrstChartRegion₀ c c' (D.domain k) := fun q hq =>
    (mem_lrstChartRegion₀_iff c c' d₀ _ q).2 ⟨(hKbs hq).1, (hKbs hq).2.1, hkdom ⟨q, hq, rfl⟩⟩
  have hO : IsOpen (lrstChartRegion₀ c c' (D.domain k)) :=
    isOpen_lrstChartRegion₀ c c' (D.domain_open k)
  have hsm : ∀ q ∈ Kb,
      ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞ Ψ q :=
    fun q hq => (D.joint_smooth c k c' hc').contMDiffAt (hO.mem_nhds (hreg q hq))
  have hmdq : ∀ q ∈ Kb, MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψ q :=
    fun q hq => (hsm q hq).mdifferentiableAt (by simp)
  have hslice : ∀ (σ : ℝ) (hσ : σ ∈ c.times),
      (fun z' => Ψ (σ, z')) = lrstSliceRead (D.map k) c c' σ hσ := by
    intro σ hσ
    funext z'
    simp only [hΨ, lrstRead, hσ, ↓reduceDIte]
  -- coercivity and smallness for `d_zΨ`
  have hcoerA : ∀ q ∈ Kb, ∀ v : EuclideanSpace ℝ (Fin c.dim), lam * ‖v‖ ^ 2 ≤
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
        (wcfSpaceDeriv E Ψ q u)| ≤ lam * δ := by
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

end RicciFlow.Bamler.Structure
