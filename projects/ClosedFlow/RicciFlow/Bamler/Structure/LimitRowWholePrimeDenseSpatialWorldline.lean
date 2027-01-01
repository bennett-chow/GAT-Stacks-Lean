/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseSpatial
import RicciFlow.Bamler.Structure.LimitRowGlueWorldlineChartField
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsDensityEqProof
import RicciFlow.Analysis.Manifold.PullbackSegmentDistance

/-! # Worldline closeness of the glued images

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430; journal Theorem 9.21(a)).

`limitRowWholePrimeDenseSpatialWorldline` proves the frozen
`LimitRowWholePrimeDenseSpatialWorldlineStatement E` (`LimitRowWholePrimeDenseSpatial.lean`).

*Proof.* The glued maps `D` along the whole sequence give a gluing core `G` with the same maps
(the density limit of `D` is `v^∞` on `ℛ*`, `limitRowAlongWholeTestsDensityEq`). Let `x ∈ ℛ*`
be the chart point of `q₀ = (t(x), z₀)` for a regular chart `c` and a chart `c'` of its carrier
(`exists_nhds_chartBall`), and take `ρ > 0` with `B(q₀, ρ)` inside the chart region of
`int V ∩ ℛ*`. On `K_b = B̄(q₀, ρ / 2)` the limit coefficients are bounded by `Λ₀`, so by
`joint_metric` at order `0` the pulled back row metrics satisfy
`Ψ_k(σ, ·)^* g_k(T_k + σ) ≤ (Λ₀ + 1) |·|²` there for large `k`. The proved chart worldline
statement (`limitRowGlueFloorsWorldlineChart`, through the integral curves of
`∂_σ - (d_zΨ_k)⁻¹ ∂_σΨ_k`) gives `η > 0` such that, for large `k` and `|τ - t(x)| ≤ η`,
`Ψ_k(τ, z'_k) = ψ_k x` for some `z'_k` with `|z'_k - z₀| ≤ ρ₁`. With `x' = c(z₀, τ) ∈ V ∩ ℛ*`,
the segment `[z₀, z'_k]` at time `τ` gives
`d_{g_k(T_k + τ)}(ψ_k x', ψ_k x) ≤ √(Λ₀ + 1) ρ₁ ≤ ε` for `ρ₁` small
(`riemannianEDistOf_le_of_pullbackMetric_segment`).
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

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Worldline closeness of the glued images** (the frozen
`LimitRowWholePrimeDenseSpatialWorldlineStatement E`); see the module docstring. -/
theorem limitRowWholePrimeDenseSpatialWorldline :
    LimitRowWholePrimeDenseSpatialWorldlineStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D x hx ε hε V hV
  have hR : R.times = Iic 0 := hZ.2.1
  have hSo : IsOpen (limitRowStar Z φ R C M a hI hIn hcompat) :=
    isOpen_limitRowStar hR hS hI hIn hcompat
  -- the gluing core of `D`
  obtain ⟨G, hG⟩ : ∃ G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hR id,
      G.map = D.map :=
    ⟨{ domain := D.domain
       map := D.map
       domain_open := D.domain_open
       domain_mono := D.domain_mono
       domain_subset := D.domain_subset
       exhausts := D.exhausts
       injOn := D.injOn
       slice_smooth := D.slice_smooth
       slice_metric := D.slice_metric
       joint_smooth := D.joint_smooth
       joint_metric := D.joint_metric
       time_vector := D.time_vector
       density_joint := fun c c' hc' =>
        (D.density_joint c c' hc').congr (isOpen_lrstChartRegion₀ c c' hSo)
          (fun _ _ _ => rfl) fun q hq => by
            have hq1 : q.1 ∈ c.times := interior_subset hq.1
            simp only [lrstChartFun, hq1, ↓reduceDIte]
            exact (limitRowAlongWholeTestsDensityEq (E := E) Y Z hlim φ R C hZ a M hlt hS
              hI hIn hcompat id strictMono_id D _ (hq.2.2 hq1)).symm
       kernel_pairs := D.kernel_pairs }, rfl⟩
  -- a chart point `q₀` of `x`
  obtain ⟨c, c', hc', w, ε₀, hε₀, hball, U, hU, hUq⟩ := exists_nhds_chartBall hR hS hx
  obtain ⟨q₀, hq₀b, hq₀t, hq₀x⟩ := hUq x (mem_of_mem_nhds hU)
  have hxt : (x.time : ℝ) = q₀.1 := by rw [← hq₀x]; rfl
  -- a coordinate ball of `int V ∩ ℛ*` about `q₀`
  have hWo : IsOpen (lrstChartRegion₀ c c'
      (interior V ∩ limitRowStar Z φ R C M a hI hIn hcompat)) :=
    isOpen_lrstChartRegion₀ c c' (isOpen_interior.inter hSo)
  have hq₀W : q₀ ∈ lrstChartRegion₀ c c'
      (interior V ∩ limitRowStar Z φ R C M a hI hIn hcompat) := by
    have h0 := hball (Metric.mem_ball.2
      (lt_of_lt_of_le (Metric.mem_ball.1 hq₀b) (by linarith)))
    refine ⟨h0.1, h0.2.1, fun h => ?_⟩
    have hxe : c.toSpaceTime (c'.symm q₀.2, ⟨q₀.1, h⟩) = x := hq₀x
    rw [hxe]
    exact ⟨mem_interior_iff_mem_nhds.2 hV, hx⟩
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hWo q₀ hq₀W
  have hWS : Metric.ball q₀ ρ ⊆
      lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) :=
    fun q hq => ⟨(hρW hq).1, (hρW hq).2.1, fun h => ((hρW hq).2.2 h).2⟩
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall q₀ (ρ / 2) with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall q₀ (ρ / 2)
  have hKbs : Kb ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hWS
  have hq₀K : q₀ ∈ Kb := Metric.mem_closedBall_self (by linarith)
  -- a slab of chart times around the times of `K_b`
  have hsb : ∀ s : ℝ, |s - q₀.1| < ρ → (s, q₀.2) ∈ Metric.ball q₀ ρ := by
    intro s hs
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_lt hs hρ
  have hmemt : ∀ s : ℝ, |s - q₀.1| < ρ → s ∈ c.times := fun s hs =>
    interior_subset (hρW (hsb s hs)).1
  set lo : ℝ := q₀.1 - 3 * ρ / 4 with hlo
  set hi : ℝ := q₀.1 + 3 * ρ / 4 with hhi
  have hlot : lo ∈ c.times := hmemt _ (by rw [abs_lt]; constructor <;> linarith)
  have hhit : hi ∈ c.times := hmemt _ (by rw [abs_lt]; constructor <;> linarith)
  have hslab : Icc lo hi ⊆ c.times := c.ordConnected_times.out hlot hhit
  have hlohi : lo < hi := by linarith
  have hSol := c.isRicciFlowOn.isSolutionOn_closed hlohi hslab
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hP : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      pullbackMetricCoefficients (c.metric q.1) c'.symm q.2) (Ioo lo hi ×ˢ c'.target) :=
    ChartScalar.contDiffOn_joint_pullbackMetricCoefficients hSol.smoothMetric isOpen_Ioo
      (fun t ht => ht) c'.open_target hcs
  have hKbP : Kb ⊆ Ioo lo hi ×ˢ c'.target := by
    intro q hq
    have h1 : |q.1 - q₀.1| ≤ ρ / 2 := by
      have h2 := Metric.mem_closedBall.1 hq
      rw [Prod.dist_eq] at h2
      rw [← Real.dist_eq]
      exact (le_max_left _ _).trans h2
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    exact ⟨⟨by linarith, by linarith⟩, (hKbs hq).2.1⟩
  -- a bound for the limit chart metrics on `K_b`
  obtain ⟨Λ₀, hΛ₀⟩ := hKbc.exists_bound_of_continuousOn (hP.continuousOn.mono hKbP)
  have hΛ₀0 : 0 ≤ Λ₀ := (norm_nonneg _).trans (hΛ₀ q₀ hq₀K)
  have hlim1 : ∀ q ∈ Kb, ∀ u : EuclideanSpace ℝ (Fin c.dim), ‖u‖ ≤ 1 →
      pullbackMetricCoefficients (c.metric q.1) c'.symm q.2 u u ≤ Λ₀ := by
    intro q hq u hu
    set P := pullbackMetricCoefficients (c.metric q.1) c'.symm q.2 with hPdef
    have h1 : ‖P u u‖ ≤ ‖P‖ * ‖u‖ * ‖u‖ := P.le_opNorm₂ u u
    have h3 : 0 ≤ ‖P‖ := norm_nonneg _
    have h4 : 0 ≤ ‖u‖ := norm_nonneg _
    have h6 : ‖u‖ * ‖u‖ ≤ 1 := by nlinarith
    have h5 : ‖P‖ * ‖u‖ * ‖u‖ ≤ ‖P‖ := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right h3 h6
    have h7 : ‖P u u‖ ≤ Λ₀ := h1.trans (h5.trans (hΛ₀ q hq))
    rw [Real.norm_eq_abs] at h7
    exact (le_abs_self _).trans h7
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
  have hS4s : S4 ⊆ lrstChartRegion c c' (limitRowStar Z φ R C M a hI hIn hcompat) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hKbs hp.1).1, (hKbs hp.1).2.1, (hKbs hp.1).2.2⟩
  obtain ⟨k₀, hk₀⟩ := D.joint_metric c c' hc' S4 hS4c hS4s 0 1 one_pos
  set Λ : ℝ := Λ₀ + 1 with hΛ
  have hΛ0 : 0 ≤ Λ := by linarith
  have hupper : ∀ k, k₀ ≤ k → ∀ q ∈ Kb, ∀ hq : q.1 ∈ c.times,
      ∀ v : EuclideanSpace ℝ (Fin c.dim), pullbackMetricCoefficients
        ((Z (φ k)).S.base.metric ((Z (φ k)).T + q.1))
        (lrstSliceRead (D.map k) c c' q.1 hq) q.2 v v ≤ Λ * ‖v‖ ^ 2 := by
    intro k hk q hq hq1 v
    refine RicciFlow.Analysis.Manifold.bilin_apply_self_le_of_unit _ (fun u hu => ?_) v
    have hu1 : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 :=
      mem_closedBall_zero_iff.2 hu
    have hm : ((q.1, q.2, u, u) : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) ∈ S4 :=
      ⟨((q.1, q.2), (u, u)), ⟨hq, hu1, hu1⟩, rfl⟩
    have hb := hk₀ k hk 0 le_rfl _ hm
    simp only [CheegerGromovCompactness.mapDerivNorm, norm_iteratedFDeriv_zero,
      Real.norm_eq_abs] at hb
    have hb' : |pullbackMetricCoefficients ((Z (φ k)).S.base.metric ((Z (φ k)).T + q.1))
        (lrstSliceRead (D.map k) c c' q.1 hq1) q.2 u u -
        pullbackMetricCoefficients (c.metric q.1) c'.symm q.2 u u| ≤ 1 := by
      convert hb using 3
      · simp only [lrstRowMetricCoord, hq1, ↓reduceDIte]
        rfl
      · rfl
    linarith [(abs_le.1 hb').2, hlim1 q hq u hu]
  -- the compact chart image of `K_b`
  set Lr := lrstRead (fun y : R.flow.SpaceTime => y) x c c' '' Kb with hLrdef
  have hrc : ContinuousOn (lrstRead (fun y : R.flow.SpaceTime => y) x c c') Kb :=
    (continuousOn_lrstRead_id c c' x).mono fun q hq =>
      ⟨interior_subset (hKbs hq).1, (hKbs hq).2.1⟩
  have hLrc : IsCompact Lr := hKbc.image_of_continuousOn hrc
  have hLrs : Lr ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' x _ q).1 (hKbs hq)).2.2
  have hLr : ∀ q ∈ Kb, ∀ h : q.1 ∈ c.times, c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩) ∈ Lr :=
    fun q hq h => ⟨q, hq, by simp only [lrstRead, h, ↓reduceDIte, lrstSliceRead]⟩
  -- the real target `e ≤ ε` and the coordinate radius `ρ₁`
  set e : ℝ := (min ε 1).toReal with he_def
  have he : 0 < e := ENNReal.toReal_pos (lt_min hε one_pos).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have hee : ENNReal.ofReal e ≤ ε := by
    rw [he_def, ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  set ρ₁ : ℝ := min (ρ / 8) (e / (Real.sqrt Λ + 1)) with hρ₁def
  have hρ₁ : 0 < ρ₁ := lt_min (by linarith) (div_pos he (by positivity))
  have hρ₁8 : ρ₁ ≤ ρ / 8 := min_le_left _ _
  have hball₁ : Metric.ball q₀ (2 * ρ₁) ⊆
      lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) :=
    (Metric.ball_subset_ball (by linarith)).trans hWS
  -- the chart worldlines
  obtain ⟨η, hη, hev⟩ := limitRowGlueFloorsWorldlineChart (E := E) Y Z hlim φ R C hZ a M hlt
    hS hI hIn hcompat id strictMono_id G c c' hc' q₀ ρ₁ hρ₁ hball₁
  refine ⟨min η (ρ / 4), lt_min hη (by linarith), fun τ hτ => ?_⟩
  have hτη : |τ - q₀.1| < η := by rw [← hxt]; exact lt_of_lt_of_le hτ (min_le_left _ _)
  have hτρ : |τ - q₀.1| < ρ / 4 := by rw [← hxt]; exact lt_of_lt_of_le hτ (min_le_right _ _)
  have hτt : τ ∈ c.times := hmemt τ (by linarith)
  have hx'W := (hρW (hsb τ (by linarith))).2.2 hτt
  refine ⟨c.toSpaceTime (c'.symm q₀.2, ⟨τ, hτt⟩), interior_subset hx'W.1, hx'W.2, rfl, ?_⟩
  filter_upwards [hev, eventually_ge_atTop k₀, D.exhausts Lr hLrc hLrs] with k hk hk0 hkdom
  obtain ⟨z', hz'b, hz'e⟩ := hk q₀ (Metric.mem_ball_self (by linarith)) (τ - q₀.1) hτη.le
  have hτeq : q₀.1 + (τ - q₀.1) = τ := by ring
  rw [hτeq, hG] at hz'e
  set f := lrstSliceRead (D.map k) c c' τ hτt with hf
  have hfz : f z' = D.map k x := by
    have h1 : f z' = lrstRead (D.map k) (Z (φ k)).p c c' (τ, z') := by
      simp only [f, lrstRead, hτt, ↓reduceDIte]
    have h2 : lrstRead (D.map k) (Z (φ k)).p c c' q₀ = D.map k x := by
      simp only [lrstRead, hq₀t, ↓reduceDIte, lrstSliceRead]
      exact congrArg (D.map k) hq₀x
    rw [h1, ← h2]
    exact hz'e
  have hz'd : dist z' q₀.2 ≤ ρ₁ := by
    have h := Metric.mem_closedBall.1 hz'b
    rw [Prod.dist_eq] at h
    exact (le_max_right _ _).trans h
  have hzK : ∀ z ∈ Metric.ball q₀.2 (ρ / 2),
      ((τ, z) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Kb := by
    intro z hz
    have h1 : dist τ q₀.1 < ρ / 4 := by rw [Real.dist_eq]; exact hτρ
    have h2 : dist z q₀.2 < ρ / 2 := hz
    change dist (τ, z) q₀ ≤ ρ / 2
    rw [Prod.dist_eq]
    exact max_le (h1.le.trans (by linarith)) h2.le
  have hfs : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ f (Metric.ball q₀.2 (ρ / 2)) :=
    (D.slice_smooth c k τ hτt).comp (hcs.mono fun z hz => (hKbs (hzK z hz)).2.1)
      fun z hz => hkdom (hLr _ (hzK z hz) hτt)
  have hcb : Metric.closedBall q₀.2 ρ₁ ⊆ Metric.ball q₀.2 (ρ / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  have hsegB : segment ℝ q₀.2 z' ⊆ Metric.closedBall q₀.2 ρ₁ :=
    (convex_closedBall q₀.2 ρ₁).segment_subset (Metric.mem_closedBall_self hρ₁.le)
      (Metric.mem_closedBall.2 hz'd)
  have hseg := RicciFlow.Analysis.Manifold.riemannianEDistOf_le_of_pullbackMetric_segment
    ((Z (φ k)).S.base.metric ((Z (φ k)).T + τ)) (f := f) Metric.isOpen_ball
    (hfs.of_le (by exact_mod_cast le_top)) (hsegB.trans hcb) hΛ0
    (fun y hy => hupper k hk0 (τ, y) (hzK y (hcb (hsegB hy))) hτt (z' - q₀.2))
  rw [← hfz]
  refine hseg.trans ((ENNReal.ofReal_le_ofReal ?_).trans hee)
  have hn : ‖z' - q₀.2‖ ≤ ρ₁ := by rw [← dist_eq_norm]; exact hz'd
  have hs0 : 0 ≤ Real.sqrt Λ := Real.sqrt_nonneg _
  have hρe : ρ₁ ≤ e / (Real.sqrt Λ + 1) := min_le_right _ _
  have h1 : ρ₁ * (Real.sqrt Λ + 1) ≤ e := by rwa [le_div_iff₀ (by positivity)] at hρe
  nlinarith [mul_le_mul_of_nonneg_left hn hs0, norm_nonneg (z' - q₀.2)]

end RicciFlow.Bamler.Structure
