/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsCapture
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsCurvature
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartMetricChildren

/-! # The slice capture child of the glued-map floors

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21(a)), for the maps `ψ_k = G.map k` of a gluing core.

`limitRowGlueFloorsSliceCapture` proves `LimitRowGlueFloorsSliceCaptureStatement E`
(`LimitRowGlueFloorsCapture.lean`).

*Proof.* Each point `x₀ ∈ ℛ*` has a regular chart `c`, a chart `c'` of its carrier and a
coordinate ball `B(w, 2ε)` inside the chart region of `ℛ*`, such that a neighbourhood of `x₀`
consists of chart points of `B(w, ε / 2)` (`exists_nhds_chartBall`). On the compact
`K_b = B̄(w, ε)` the limit chart metrics are uniformly coercive (`exists_coercive_of_pos_on`),
so by `joint_metric` at order `0` the pulled back row metrics satisfy
`ψ_k^* g_k(T_k + σ) ≥ (c / 2) |·|²` on `K_b` for large `k`. For `x = c(c'⁻¹ z₀, σ)` with
`(σ, z₀) ∈ B(w, ε / 2)` the slice `z ↦ ψ_k(c(c'⁻¹ z, σ))` on `B(z₀, ε / 2)` is smooth
(`slice_smooth`), an immersion between manifolds of the same dimension (`limitRowStarDim`),
hence a local diffeomorphism, and injective (`injOn`) once the chart image of `K_b` lies in
`U_k` (`exhausts`). The ball capture (`ball_subset_image_of_metric_lower_on_opens`) with the
Euclidean metric gives the `g_k(T_k + σ)`-ball of radius `(ε / 4) √(c / 2)` about `ψ_k x`
inside the image of `B̄(z₀, ε / 4)`. Finitely many neighbourhoods cover `K`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Coercivity of bilinear forms -/

section Forms

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **From the unit sphere to all vectors**: a lower bound `c ≤ A u u` on unit vectors gives
`c ‖v‖² ≤ A v v`. -/
theorem le_mul_norm_sq_of_sphere {A : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ}
    (h : ∀ u : V, ‖u‖ = 1 → c ≤ A u u) (v : V) : c * ‖v‖ ^ 2 ≤ A v v := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hu : ‖(‖v‖⁻¹ • v)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h1 := h _ hu
  have hxx : A (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = ‖v‖⁻¹ ^ 2 * A v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hxx] at h1
  have hpos : 0 ≤ ‖v‖ ^ 2 := by positivity
  calc c * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ ^ 2 * A v v * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h1 hpos
    _ = A v v := by field_simp

/-- **Uniform coercivity on compacta**: a continuous family of bilinear forms on a
finite-dimensional space, positive definite at each point of a compact set, is bounded below
by a positive constant on unit vectors there. -/
theorem exists_coercive_of_pos_on [FiniteDimensional ℝ V] {Q : Set X} (hQ : IsCompact Q)
    {B : X → V →L[ℝ] V →L[ℝ] ℝ} (hB : ContinuousOn B Q)
    (hpos : ∀ y ∈ Q, ∀ v : V, v ≠ 0 → 0 < B y v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Q, ∀ v : V, ‖v‖ = 1 → c ≤ B y v v := by
  set S : Set (X × V) := Q ×ˢ Metric.sphere (0 : V) 1 with hSdef
  have hS : IsCompact S := hQ.prod (isCompact_sphere 0 1)
  have hcont : ContinuousOn (fun p : X × V => B p.1 p.2 p.2) S :=
    ((hB.comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd).clm_apply
      continuousOn_snd
  rcases S.eq_empty_or_nonempty with hne | hne
  · refine ⟨1, one_pos, fun y hy v hv => ?_⟩
    have hm : (y, v) ∈ S := ⟨hy, mem_sphere_zero_iff_norm.2 hv⟩
    rw [hne] at hm
    exact hm.elim
  obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hne hcont
  have hp₀ne : p₀.2 ≠ 0 := by
    intro h0
    have h1 := hp₀.2
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at h1
    exact zero_ne_one h1
  exact ⟨B p₀.1 p₀.2 p₀.2, hpos _ hp₀.1 _ hp₀ne, fun y hy v hv =>
    isMinOn_iff.mp hmin (y, v) ⟨hy, mem_sphere_zero_iff_norm.2 hv⟩⟩

end Forms

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-! ## Chart balls about points of `ℛ*` -/

/-- **Points of `ℛ*` have chart balls**: a point `x ∈ ℛ*` has a regular chart `c`, a chart
`c'` of its carrier, a coordinate ball `B(w, 2ε)` inside the chart region of `ℛ*`, and a
neighbourhood whose points are chart points of `B(w, ε / 2)` (as `exists_nhds_chartCoords`). -/
theorem exists_nhds_chartBall (hRt : R.times = Iic 0)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {x : R.flow.SpaceTime} (hx : x ∈ limitRowStar Z φ R C M a hI hIn hcompat) :
    ∃ c : R.flow.RegularChart, ∃ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
      ∃ w : ℝ × EuclideanSpace ℝ (Fin c.dim), ∃ ε : ℝ, 0 < ε ∧
        Metric.ball w (2 * ε) ⊆
          lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) ∧
        ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∃ q ∈ Metric.ball w (ε / 2), ∃ hq : q.1 ∈ c.times,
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
  refine ⟨c, c', hc'a, ((τ : ℝ), c' p), ε / 2, by linarith, ?_, ?_⟩
  · rw [show 2 * (ε / 2) = ε by ring]
    exact hεO
  set A : Set c.Carrier := c'.source ∩ c' ⁻¹' Metric.ball (c' p) (ε / 4) with hA
  set T : Set c.times := {σ | dist (σ : ℝ) τ < ε / 4} with hT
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
    · rw [Metric.mem_ball, Prod.dist_eq]
      have hz2 : dist (c' z) (c' p) < ε / 4 := hz.2
      have hσ2 : dist (σ : ℝ) τ < ε / 4 := hσ
      exact max_lt (by linarith) (by linarith)
    · rw [c'.left_inv hz.1]

/-! ## Local slice capture -/

/-- **Slice capture near a point of `ℛ*`** (see the module docstring): a neighbourhood `U` of
`x₀ ∈ ℛ*`, a compact `L' ⊆ ℛ*` and `r > 0` such that, for large `k`, for `x ∈ U` every point
of the `g_k(T_k + t(x))`-ball of radius `r` about `ψ_k x` is `ψ_k x'` with `x' ∈ L'` and
`t(x') = t(x)`. -/
theorem LimitRowGlueMapsCore.exists_nhds_sliceCapture
    (G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hR κ)
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {x₀ : R.flow.SpaceTime} (hx₀ : x₀ ∈ limitRowStar Z φ R C M a hI hIn hcompat) :
    ∃ U ∈ 𝓝 x₀, ∃ L' : Set R.flow.SpaceTime, IsCompact L' ∧
      L' ⊆ limitRowStar Z φ R C M a hI hIn hcompat ∧ ∃ r : ℝ, 0 < r ∧
      ∀ᶠ k in atTop, ∀ x ∈ U, ∀ y : (Z (φ (κ k))).M,
        riemannianEDistOf (I := 𝓘(ℝ, E))
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + (x.time : ℝ))) (G.map k x) y <
            ENNReal.ofReal r →
        ∃ x' ∈ L', (x'.time : ℝ) = x.time ∧ G.map k x' = y := by
  classical
  obtain ⟨c, c', hc', w, ε, hε, hball, U, hU, hUq⟩ := exists_nhds_chartBall hZ.2.1 hS hx₀
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall w ε with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall w ε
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
  set lo : ℝ := w.1 - 3 * ε / 2 with hlo
  set hi : ℝ := w.1 + 3 * ε / 2 with hhi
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
    have h1 : |q.1 - w.1| ≤ ε := by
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
  have hLr : ∀ q ∈ Kb, ∀ h : q.1 ∈ c.times, c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩) ∈ Lr :=
    fun q hq h => ⟨q, hq, by simp only [lrstRead, h, ↓reduceDIte, lrstSliceRead]⟩
  -- the radius
  set L : ℝ := Real.sqrt (2 / cc) with hLdef
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hL2 : L ^ 2 = 2 / cc := Real.sq_sqrt (by positivity)
  have hδ : (0 : ℝ) < ε / 4 := by positivity
  refine ⟨U, hU, Lr, hLrc, hLrs, ε / 4 / L, div_pos hδ hL, ?_⟩
  filter_upwards [eventually_ge_atTop k₀, G.exhausts Lr hLrc hLrs] with k hk hkdom
  intro x hx y hy
  obtain ⟨q, hqb, hq1, rfl⟩ := hUq x hx
  rw [RegularChart.toSpaceTime_time] at hy ⊢
  set g := (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1) with hg
  set f := lrstSliceRead (G.map k) c c' q.1 hq1 with hf
  have hzK : ∀ z ∈ Metric.ball q.2 (ε / 2), (q.1, z) ∈ Kb := by
    intro z hz
    have hq' := Metric.mem_ball.1 hqb
    rw [Prod.dist_eq] at hq'
    have h1 : dist q.1 w.1 < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hq'
    have h2 : dist q.2 w.2 < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hq'
    have h3 : dist z q.2 < ε / 2 := Metric.mem_ball.1 hz
    rw [hKb, Metric.mem_closedBall, Prod.dist_eq]
    exact max_le (by linarith) (by linarith [dist_triangle z q.2 w.2])
  have hfs : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ f (Metric.ball q.2 (ε / 2)) :=
    (G.slice_smooth c k q.1 hq1).comp (hcs.mono fun z hz => (hKbs (hzK z hz)).2.1)
      fun z hz => hkdom (hLr _ (hzK z hz) hq1)
  have hlow : ∀ z ∈ Metric.ball q.2 (ε / 2), ∀ v : EuclideanSpace ℝ (Fin c.dim),
      cc / 2 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients g f z v v :=
    fun z hz v => hlower k hk (q.1, z) (hzK z hz) hq1 v
  have hloc : ∀ z ∈ Metric.ball q.2 (ε / 2), IsLocalDiffeomorphAt (𝓡 c.dim) 𝓘(ℝ, E) ∞ f z := by
    intro z hz
    have hinjd : Function.Injective (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f z) := by
      intro u₁ u₂ h12
      by_contra hne
      have hc : cc / 2 * ‖u₁ - u₂‖ ^ 2 ≤ g.inner (f z)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f z (u₁ - u₂))
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f z (u₁ - u₂)) := hlow z hz (u₁ - u₂)
      have h0 : mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f z (u₁ - u₂) = 0 := by
        rw [map_sub, h12, sub_self]
      rw [h0] at hc
      simp only [map_zero] at hc
      have hne' : (u₁ - u₂ : EuclideanSpace ℝ (Fin c.dim)) ≠ 0 := sub_ne_zero.mpr hne
      have hpos : 0 < cc / 2 * ‖u₁ - u₂‖ ^ 2 :=
        mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr hne') 2)
      linarith
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 c.dim) z) =
        Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (f z)) := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) = Module.finrank ℝ E
      rw [finrank_euclideanSpace_fin, hd]
    refine
      DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      Metric.isOpen_ball hz hfs
      ⟨((mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f z : TangentSpace (𝓡 c.dim) z →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, E) (f z)).linearEquivOfInjective hinjd
          hdim).toContinuousLinearEquiv, ?_⟩
    ext v
    rfl
  let U' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin c.dim)) :=
    ⟨Metric.ball q.2 (ε / 2), Metric.isOpen_ball⟩
  let f' : U' → (Z (φ (κ k))).M := fun z => f z
  have hf' : IsLocalDiffeomorph (𝓡 c.dim) 𝓘(ℝ, E) ∞ f' :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open U' (fun z => hloc z.val z.2)
  have hinj' : Function.Injective f' := by
    intro z₁ z₂ h12
    have hK₁ := hzK _ z₁.2
    have hK₂ := hzK _ z₂.2
    have hx₁ := hkdom (hLr _ hK₁ hq1)
    have hx₂ := hkdom (hLr _ hK₂ hq1)
    have hxx := G.injOn k _ hx₁ _ hx₂ rfl h12
    have hpp := c.isOpenEmbedding_toSpaceTime.injective hxx
    have hss : c'.symm z₁.val = c'.symm z₂.val := congrArg Prod.fst hpp
    exact Subtype.ext (c'.symm.injOn (hKbs hK₁).2.1 (hKbs hK₂).2.1 hss)
  have hcb := riemannianClosedBallOf_euclideanMetric q.2 hδ.le
  have hsrc : riemannianClosedBallOf (euclideanMetric (E := EuclideanSpace ℝ (Fin c.dim)))
      q.2 (ε / 4) ⊆ (U' : Set (EuclideanSpace ℝ (Fin c.dim))) := by
    rw [hcb]
    exact Metric.closedBall_subset_ball (by linarith)
  have hcpt : IsCompact (riemannianClosedBallOf
      (euclideanMetric (E := EuclideanSpace ℝ (Fin c.dim))) q.2 (ε / 4)) := by
    rw [hcb]
    exact isCompact_closedBall _ _
  have hlow' : ∀ z : U', z.val ∈ riemannianClosedBallOf
      (euclideanMetric (E := EuclideanSpace ℝ (Fin c.dim))) q.2 (ε / 4) →
      ∀ v : TangentSpace (𝓡 c.dim) z,
        (euclideanMetric (E := EuclideanSpace ℝ (Fin c.dim))).inner z.val v v ≤
          L ^ 2 * g.inner (f' z) (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f' z v)
            (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f' z v) := by
    intro z _ v
    rw [DifferentialGeometry.mfderiv_restrict_open f U' z]
    have h1 : cc / 2 * ‖v‖ ^ 2 ≤ g.inner (f z.val) (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f z.val v)
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f z.val v) := hlow z.val z.2 v
    have key : ∀ w : EuclideanSpace ℝ (Fin c.dim),
        (euclideanMetric (E := EuclideanSpace ℝ (Fin c.dim))).inner z.val w w = ‖w‖ ^ 2 :=
      fun w => real_inner_self_eq_norm_sq w
    rw [key v, hL2]
    calc ‖v‖ ^ 2 = 2 / cc * (cc / 2 * ‖v‖ ^ 2) := by field_simp
      _ ≤ 2 / cc * g.inner (f z.val) (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f z.val v)
            (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f z.val v) := by gcongr
  have hcap := ball_subset_image_of_metric_lower_on_opens g euclideanMetric U' f' hf' hinj'
    ⟨q.2, Metric.mem_ball_self (by linarith)⟩ hδ hL hcpt hsrc hlow'
  obtain ⟨z, -, hzy⟩ := hcap (show y ∈ riemannianBallOf g (f q.2) (ε / 4 / L) from hy)
  refine ⟨c.toSpaceTime (c'.symm z.val, ⟨q.1, hq1⟩), hLr _ (hzK _ z.2) hq1, ?_, hzy⟩
  rw [RegularChart.toSpaceTime_time]

/-! ## The slice capture child -/

omit [NeZero (Module.finrank ℝ E)] in
/-- **The slice capture child of the glued-map floors** (Bamler II Theorem 9.21(a); see the
module docstring). -/
theorem limitRowGlueFloorsSliceCapture : LimitRowGlueFloorsSliceCaptureStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G K hK hKs
  have hloc := fun x (hx : x ∈ K) => G.exists_nhds_sliceCapture hlim hZ hlt hS (hKs hx)
  choose! U hU L' hL' hL's r hr hcap using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover U hU
  have hsum : 0 ≤ ∑ x ∈ t, (r x)⁻¹ :=
    Finset.sum_nonneg fun x hx => (inv_pos.2 (hr x (htK x hx))).le
  have hle : ∀ x ∈ t, (∑ x ∈ t, (r x)⁻¹ + 1)⁻¹ ≤ r x := by
    intro x hx
    have hrx := hr x (htK x hx)
    have h1 : (r x)⁻¹ ≤ ∑ x ∈ t, (r x)⁻¹ + 1 := by
      have := Finset.single_le_sum (f := fun y => (r y)⁻¹)
        (fun y hy => (inv_pos.2 (hr y (htK y hy))).le) hx
      linarith
    simpa using inv_anti₀ (inv_pos.2 hrx) h1
  refine ⟨⋃ x ∈ t, L' x, t.isCompact_biUnion fun x hx => hL' x (htK x hx),
    iUnion₂_subset fun x hx => hL's x (htK x hx), (∑ x ∈ t, (r x)⁻¹ + 1)⁻¹,
    inv_pos.2 (by linarith), ?_⟩
  filter_upwards [(Filter.eventually_all_finset t).2 fun x hx => hcap x (htK x hx)] with k hk
  intro x hx y hy
  obtain ⟨x₀, hx₀, hxU⟩ := mem_iUnion₂.1 (hcover hx)
  obtain ⟨x', hx', ht', hm⟩ := hk x₀ hx₀ x hxU y
    (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal (hle x₀ hx₀)))
  exact ⟨x', mem_iUnion₂.2 ⟨x₀, hx₀, hx'⟩, ht', hm⟩

end RicciFlow.Bamler.Structure
