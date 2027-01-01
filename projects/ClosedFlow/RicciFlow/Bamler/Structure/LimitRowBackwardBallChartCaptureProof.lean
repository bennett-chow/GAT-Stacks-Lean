/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialLocalJetChildren
import RicciFlow.Bamler.Structure.WeakBckwdsDevAlong2VaryingProof

/-! # Backward balls about captured row points are captured (child J-ball)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound` (l.5827);
Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31 (a), (c)).

`limitRowBackwardBallChartCapture` proves the frozen child
`LimitRowBackwardBallChartCaptureStatement` (`WeakBckwdsDevRowRadialLocalJetChildren.lean`) with
no children. It is the argument of the proved `limitRowSpacetimeMapsSliceCaptureVarying`, made
uniform in the time `σ` and the row point `x`:

* `c'` is the chart of the carrier at `q₀`, `z₀ = c' q₀`, `w₀ = (t₀, z₀)`; a ball `B(w₀, 2ε₀)`
  with `ε₀ ≤ ε` lies in the chart region of `U_{k₀} ∋ c(q₀, t₀)`, cut down to `c'⁻¹ z ∈ V''`
  (`V'' ⊆ V'` open);
* `chartLower` gives `λ > 0` with `λ |v|² ≤ (Ψ_k^σ)^* g_k(T_k + σ)(v, v)` on `B̄(w₀, 3ε₀/2)`;
  `ρ = min (ε₀ / 8) (λ^{1/2} ε₀ / 2)`;
* eventually `p m = Ψ_{κ m}(s m, c' q'ₘ)` with `|c' q'ₘ - z₀| < ε₀ / 8`, `|s m - t₀| ≤ ε₀ / 8`,
  and the chart field (`chartField`, `δ = 1/2`) exists at `κ m`;
* for `σ ∈ [s m - ρ, s m]` the worldline (`iws_worldline_of_small_field`) writes
  `p m = Ψ_{κ m}(σ, z')` with `|z' - c' q'ₘ| ≤ ε₀ / 6`, and the ball capture `chartBallCapture'`
  centred at `z'` with radius `ε₀ / 2` writes every `x` with `d_{g(T + σ)}(p m, x) < ρ` as
  `Ψ_{κ m}(σ, y)`, `|y - z₀| < ε₀`; so `θ = c(c'⁻¹ y, σ) ∈ Q` since `|σ - t₀| ≤ ε₀ / 4 ≤ ε`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*` nor the static-limit times clause is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Backward balls about captured row points are captured** (child J-ball,
`LimitRowBackwardBallChartCaptureStatement`; see the module docstring). -/
theorem limitRowBackwardBallChartCapture : LimitRowBackwardBallChartCaptureStatement.{u} E := by
  intro _ Y Z _ φ R C _ M w _ hI hIn hcompat Dg c q₀ t₀ ht₀ _ V' hV' ε hε Q _ hQs hVQ κ hκ s p
    hs hcap
  classical
  set P₀ := c.toSpaceTime (q₀, ⟨t₀, interior_subset ht₀⟩) with hP₀
  have hP : P₀ ∈ limitRowStar Z φ R C M w hI hIn hcompat :=
    hQs (hVQ q₀ (mem_of_mem_nhds hV') t₀ (interior_subset ht₀)
      (by rw [sub_self, abs_zero]; exact hε.le))
  obtain ⟨k0, hk0⟩ := (Dg.exhausts {P₀} isCompact_singleton
    (singleton_subset_iff.mpr hP)).exists
  have hk0' : P₀ ∈ Dg.domain k0 := hk0 rfl
  have hn : c.dim = Module.finrank ℝ E := Dg.dim_eq c _ hP
  obtain ⟨V'', hV''V', hV''o, hq₀V''⟩ := mem_nhds_iff.mp hV'
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀ with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ q₀
  have hsrc : q₀ ∈ c'.source := mem_chart_source _ q₀
  set z₀ : EuclideanSpace ℝ (Fin c.dim) := c' q₀ with hz₀
  set w₀ : ℝ × EuclideanSpace ℝ (Fin c.dim) := (t₀, z₀) with hw₀
  set O : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := lrstChartRegion₀ c c' (Dg.domain k0) ∩
    Prod.snd ⁻¹' (c'.target ∩ c'.symm ⁻¹' V'') with hO
  have hOo : IsOpen O :=
    (isOpen_lrstChartRegion₀ c c' (Dg.domain_open k0)).inter
      ((c'.isOpen_inter_preimage_symm hV''o).preimage continuous_snd)
  have hw₀O : w₀ ∈ O := by
    refine ⟨⟨ht₀, c'.map_source hsrc, fun h => ?_⟩, c'.map_source hsrc, ?_⟩
    · rw [c'.left_inv hsrc]
      exact hk0'
    · rw [mem_preimage, c'.left_inv hsrc]
      exact hq₀V''
  obtain ⟨r₁, hr₁, hr₁O⟩ := Metric.isOpen_iff.mp hOo w₀ hw₀O
  set ε₀ : ℝ := min (r₁ / 2) ε with hε₀def
  have hε₀ : 0 < ε₀ := lt_min (half_pos hr₁) hε
  have hε₀r : 2 * ε₀ ≤ r₁ := by
    have := min_le_left (r₁ / 2) ε
    linarith
  have hε₀ε : ε₀ ≤ ε := min_le_right _ _
  have hball : Metric.ball w₀ (2 * ε₀) ⊆
      lrstChartRegion₀ c c' (limitRowStar Z φ R C M w hI hIn hcompat) := by
    intro q hq
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hr₁O (Metric.ball_subset_ball hε₀r hq)
    exact ⟨h1, h2, fun h => Dg.domain_subset k0 (h3 h)⟩
  obtain ⟨lam, hlam, k₁, hlower⟩ := Dg.chartLower c hc' w₀ hε₀ hball
  set ρ : ℝ := min (ε₀ / 8) (Real.sqrt lam * (ε₀ / 2)) with hρdef
  have hρ : 0 < ρ :=
    lt_min (by positivity) (mul_pos (Real.sqrt_pos.mpr hlam) (half_pos hε₀))
  have hρ8 : ρ ≤ ε₀ / 8 := min_le_left _ _
  have hρl : ρ ≤ Real.sqrt lam * (ε₀ / 2) := min_le_right _ _
  -- the neighbourhood of `q₀` in which `p m` is captured
  have hVn : c'.source ∩ c' ⁻¹' Metric.ball z₀ (ε₀ / 8) ∈ 𝓝 q₀ :=
    inter_mem (c'.open_source.mem_nhds hsrc)
      ((c'.continuousAt hsrc).preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity)))
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hcap _ hVn,
    hκ.tendsto_atTop.eventually (Dg.chartField c hc' w₀ hε₀ hball (δ := 1 / 2) (by norm_num)),
    eventually_ge_atTop (max k0 k₁),
    hs.eventually (Metric.closedBall_mem_nhds t₀ (show 0 < ε₀ / 8 by positivity))]
    with m hpm hkF hm hsm
  obtain ⟨q', ⟨hq'src, hq'b⟩, hsc, hpq⟩ := hpm
  obtain ⟨Xf, Kf, hXL, hX⟩ := hkF
  have hj : max k0 k₁ ≤ κ m := hm.trans (hκ.id_le m)
  have hj0 : k0 ≤ κ m := (le_max_left _ _).trans hj
  have hj1 : k₁ ≤ κ m := (le_max_right _ _).trans hj
  have hsm' : |s m - t₀| ≤ ε₀ / 8 := by
    rw [← Real.dist_eq]
    exact Metric.mem_closedBall.1 hsm
  have hq'b' : dist (c' q') z₀ < ε₀ / 8 := hq'b
  intro σ hσ x hx
  have hσs : |σ - s m| ≤ ε₀ / 4 := by
    rw [abs_le]
    constructor <;> linarith [hσ.1, hσ.2]
  have hσt : |σ - t₀| ≤ ε₀ / 4 := by
    have h := abs_le.1 hsm'
    rw [abs_le]
    constructor <;> linarith [hσ.1, hσ.2]
  -- the worldline of `p m` from the time `s m` to the time `σ`
  have hstart : ((s m, c' q') : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈
      Metric.ball w₀ (ε₀ / 2) := by
    rw [Metric.mem_ball, Prod.dist_eq, hw₀, Real.dist_eq]
    refine max_lt (by linarith) ?_
    change dist (c' q') z₀ < ε₀ / 2
    linarith
  obtain ⟨z', -, hz'd, hΨz'⟩ := iws_worldline_of_small_field (q := (s m, c' q'))
    (σ := σ - s m) hε₀ (by norm_num) le_rfl hXL hX hstart hσs
  have e : ((s m, c' q') : ℝ × EuclideanSpace ℝ (Fin c.dim)).1 + (σ - s m) = σ := by
    change s m + (σ - s m) = σ
    ring
  rw [e] at hΨz'
  have hz'd' : dist z' (c' q') ≤ ε₀ / 6 := by
    have h : dist z' (c' q') ≤ 1 / 2 * (ε₀ / 3) := hz'd
    linarith
  -- chart points at the time `σ` near `z₀`
  have hinO : ∀ y ∈ Metric.ball z₀ ε₀, ((σ, y) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ O := by
    intro y hy
    apply hr₁O
    rw [Metric.mem_ball, Prod.dist_eq, hw₀, Real.dist_eq]
    refine max_lt (by linarith) ?_
    have := Metric.mem_ball.1 hy
    change dist y z₀ < r₁
    linarith
  have hσc : σ ∈ c.times := interior_subset (hinO z₀ (Metric.mem_ball_self hε₀)).1.1
  have hcen : lrstSliceRead (Dg.map (κ m)) c c' σ hσc z' = p m := by
    have h1 := hΨz'
    rw [iws_read _ _ c c' hσc, iws_read _ _ c c' hsc, c'.left_inv hq'src] at h1
    exact h1.trans hpq.symm
  have hsub : Metric.closedBall z' (ε₀ / 2) ⊆ Metric.ball z₀ ε₀ := by
    intro y hy
    rw [Metric.mem_ball]
    have := Metric.mem_closedBall.1 hy
    linarith [dist_triangle y z' z₀, dist_triangle z' (c' q') z₀]
  have hsmooth : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
      (lrstSliceRead (Dg.map (κ m)) c c' σ hσc) (Metric.ball z₀ ε₀) :=
    (Dg.slice_smooth c (κ m) σ hσc).comp
      (contMDiffOn_chart_symm.mono fun y hy => (hinO y hy).2.1)
      fun y hy => Dg.domain_mono hj0 ((hinO y hy).1.2.2 hσc)
  have hlow : ∀ y ∈ Metric.closedBall z' (ε₀ / 2), ∀ v,
      lam * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients
        ((Z (φ (κ m))).S.base.metric ((Z (φ (κ m))).T + σ))
        (lrstSliceRead (Dg.map (κ m)) c c' σ hσc) y v v := by
    intro y hy v
    refine hlower (κ m) hj1 (σ, y) ?_ hσc v
    rw [Metric.mem_closedBall, Prod.dist_eq, hw₀, Real.dist_eq]
    have := Metric.mem_closedBall.1 hy
    refine max_le (by linarith) ?_
    change dist y z₀ ≤ 3 * ε₀ / 2
    linarith [dist_triangle y z' z₀, dist_triangle z' (c' q') z₀]
  have hxk : riemannianEDistOf ((Z (φ (κ m))).S.base.metric ((Z (φ (κ m))).T + σ))
      (lrstSliceRead (Dg.map (κ m)) c c' σ hσc z') x <
        ENNReal.ofReal (Real.sqrt lam * (ε₀ / 2)) := by
    rw [hcen]
    exact hx.trans_le (ENNReal.ofReal_le_ofReal hρl)
  obtain ⟨y, hy, hyx⟩ := RicciFlow.Geometry.chartBallCapture'.{u} E c.dim
    (Z (φ (κ m))).M ((Z (φ (κ m))).S.base.metric ((Z (φ (κ m))).T + σ))
    (lrstSliceRead (Dg.map (κ m)) c c' σ hσc) (Metric.ball z₀ ε₀) z' (ε₀ / 2) lam hn
    Metric.isOpen_ball hsmooth hlam hsub hlow x hxk
  exact ⟨c.toSpaceTime (c'.symm y, ⟨σ, hσc⟩),
    hVQ _ (hV''V' (hinO y (hsub hy)).2.2) σ hσc (hσt.trans (by linarith)), rfl, hyx.symm⟩

end RicciFlow.Bamler.Structure
