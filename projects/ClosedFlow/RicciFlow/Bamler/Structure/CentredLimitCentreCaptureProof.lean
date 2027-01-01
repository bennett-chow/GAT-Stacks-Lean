/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberLiftChildren
import RicciFlow.Bamler.Structure.LimitRowConvergentPointFloorProof

/-! # Child (c-i) of 7a-4(i), the centre capture, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7141
(the start of the lift); Bamler II, arXiv:2008.09298v2, Theorem 9.31(c).

`centredLimitCentreCapture` proves the frozen `CentredLimitCentreCaptureStatement`
(`CentredLimitFiberLiftChildren.lean`), with no open child.

*Route.*

1. The centres `pᵢ` converge within `C` along `κ ∘ κ'` to `x∞ = c(q, -1/2)`, a regular point
   (`-1/2` is interior to the chart times).
2. The proved `limitRowConvergentPointFloor` (Theorem 9.31(c), "only if") gives a floor
   `r_Rm ≥ ρ`, `f ≤ ρ⁻¹` at `(pᵢ, T - 1/2)` from some index `N` on.
3. The proved `limitRowFloorPointsClose'` (two sequences with a common limit, one with a floor)
   applied to the chart points `Lc₀.chart(q)` (the reach hypothesis) and the shifted centres
   gives `d_{T - 1/2}(Lc₀.chart(q), pᵢ) → 0`.
4. The generic `SliceConvergence.exists_tendsto_chart_eq_of_edist` (proved here) captures row
   points at vanishing distance from `Lc₀.chart(q)` as chart images `Lc₀.chart(q̃ₙ)`, `q̃ₙ → q`:
   in the chart of `c.Carrier` at `q`, the `C⁰` part of `metric_converges` gives a uniform lower
   bound `(λ/2)|v|²` of the pulled back row metrics on a coordinate ball, and the proved ball
   capture `chartBallCapture'` lifts row points at distance `< √(λ/2) r` into the closed
   coordinate ball of radius `r`, with `r = rₙ → 0`.

No binder beyond the frozen statement: no `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`,
`hOther`, `hBoot`, Nash transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time
nullity, all-`φ`/all-`Δ` hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Generic capture through a slice convergence -/

/-- **Row points at vanishing distance from a chart image are chart images of nearby points.**
For a slice convergence `Lc` onto `(N, g)` with `dim N = dim E`, a subsequence `ψ → ∞`, a point
`q ∈ N` and row points `xₙ` with `d_{T + t}(Lc.chart_{ψ n}(q), xₙ) → 0`, there are `q̃ₙ → q`
with, eventually, `q̃ₙ` in the chart domain and `Lc.chart_{ψ n}(q̃ₙ) = xₙ`. -/
theorem SliceConvergence.exists_tendsto_chart_eq_of_edist {Y : ℝ}
    {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (Lc : SliceConvergence X φ t g)
    (hd : d = Module.finrank ℝ E) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) (q : N)
    (x : ∀ n, (X (φ (ψ n))).M)
    (hx : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, riemannianEDistOf
      ((X (φ (ψ n))).S.base.metric ((X (φ (ψ n))).T + t)) (Lc.chart (ψ n) q) (x n) <
        ENNReal.ofReal r) :
    ∃ qt : ℕ → N, Tendsto qt atTop (𝓝 q) ∧
      ∀ᶠ n in atTop, qt n ∈ Lc.domain (ψ n) ∧ Lc.chart (ψ n) (qt n) = x n := by
  set c' := chartAt (EuclideanSpace ℝ (Fin d)) q with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N := chart_mem_atlas _ q
  have hsrc : q ∈ c'.source := mem_chart_source _ q
  set z := c' q with hzdef
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.mp c'.open_target z (c'.map_source hsrc)
  have hK3t : closedBall z (3 * ε / 4) ⊆ c'.target :=
    (closedBall_subset_ball (by linarith)).trans hεt
  have hKt : closedBall z (ε / 2) ⊆ c'.target :=
    (closedBall_subset_closedBall (by linarith)).trans hK3t
  have hKU : closedBall z (ε / 2) ⊆ ball z (3 * ε / 4) := closedBall_subset_ball (by linarith)
  have hKc : IsCompact (closedBall z (ε / 2)) := isCompact_closedBall _ _
  -- eventually the coordinate ball lies in the chart domains
  have hK3c : IsCompact (c'.symm '' closedBall z (3 * ε / 4)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (c'.continuousOn_symm.mono hK3t)
  have hexh := hψ.eventually (Lc.exhausts _ hK3c)
  -- the limit coordinate metric is uniformly positive on the closed coordinate ball
  have hcont : ContinuousOn (pullbackMetricCoefficients g c'.symm) (closedBall z (ε / 2)) :=
    (g.contDiffOn_pullback_inner (r := ∞) (s := ∞) le_rfl (by simp) c'.open_target
      contMDiffOn_chart_symm).continuousOn.mono hKt
  obtain ⟨lam, hlam, hlamK⟩ := exists_pos_mul_norm_sq_le_bilinear_of_isCompact hKc _ hcont
    fun u hu v hv => pullbackMetricCoefficients_chartAt_symm_pos g q (hKt hu) hv
  -- the `C⁰` convergence of the coordinate metrics
  obtain ⟨k1, hk1⟩ := Lc.metric_converges c' hc' _ hKt hKc 0 (lam / 2) (half_pos hlam)
  have hlow : ∀ j, k1 ≤ j → ∀ u ∈ closedBall z (ε / 2), ∀ v : EuclideanSpace ℝ (Fin d),
      lam / 2 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients
        ((X (φ j)).S.base.metric ((X (φ j)).T + t)) (Lc.chart j ∘ c'.symm) u v v := by
    intro j hj u hu v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hs : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set v₁ := ‖v‖⁻¹ • v with hv₁def
    have hv₁ : ‖v₁‖ = 1 := by
      rw [hv₁def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs.ne']
    have hvv : v = ‖v‖ • v₁ := by
      rw [hv₁def, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have hmem : (u, v₁, v₁) ∈ closedBall z (ε / 2) ×ˢ
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
          closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ⟨hu, mem_closedBall_zero_iff.mpr hv₁.le, mem_closedBall_zero_iff.mpr hv₁.le⟩
    have h1 := hk1 j hj 0 le_rfl _ hmem
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    have h1' : |pullbackMetricCoefficients ((X (φ j)).S.base.metric ((X (φ j)).T + t))
          (Lc.chart j ∘ c'.symm) u v₁ v₁ - pullbackMetricCoefficients g c'.symm u v₁ v₁| ≤
        lam / 2 := h1
    have h2 := hlamK u hu v₁
    rw [hv₁, one_pow, mul_one] at h2
    have h3 := (abs_le.mp h1').1
    have hB : lam / 2 ≤ pullbackMetricCoefficients
        ((X (φ j)).S.base.metric ((X (φ j)).T + t)) (Lc.chart j ∘ c'.symm) u v₁ v₁ := by
      linarith
    conv_rhs => rw [hvv]
    simp only [map_smul, smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hB (mul_self_nonneg ‖v‖)]
  -- the distances and the capture radii
  set sl := Real.sqrt (lam / 2) with hsl
  have hslp : 0 < sl := Real.sqrt_pos.mpr (half_pos hlam)
  set dd : ℕ → ℝ := fun n => (riemannianEDistOf
    ((X (φ (ψ n))).S.base.metric ((X (φ (ψ n))).T + t)) (Lc.chart (ψ n) q) (x n)).toReal
    with hdd
  have hdd0 : Tendsto dd atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hx r hr)
    refine ⟨n0, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_lt_of_lt_ofReal (hn0 n hn)
  set rr : ℕ → ℝ := fun n => 2 * dd n / sl + 1 / ((n : ℝ) + 1) with hrr
  have hrr0 : ∀ n, 0 ≤ rr n := fun n => by
    have : 0 ≤ dd n := ENNReal.toReal_nonneg
    exact add_nonneg (div_nonneg (by linarith) hslp.le) (by positivity)
  have hrrt : Tendsto rr atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 2 * dd n / sl) atTop (𝓝 (2 * 0 / sl)) :=
      (hdd0.const_mul 2).div_const sl
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := h1.add h2
    rwa [mul_zero, zero_div, zero_add] at this
  -- the chosen preimages
  classical
  let yy : ℕ → EuclideanSpace ℝ (Fin d) := fun n =>
    if hex : ∃ y ∈ closedBall z (rr n), (Lc.chart (ψ n) ∘ c'.symm) y = x n then hex.choose
    else z
  have hyy : ∀ n, dist (yy n) z ≤ rr n := by
    intro n
    by_cases hex : ∃ y ∈ closedBall z (rr n), (Lc.chart (ψ n) ∘ c'.symm) y = x n
    · have hy : yy n = hex.choose := dite_eq_left hex
      rw [hy]
      exact hex.choose_spec.1
    · have hy : yy n = z := dite_eq_right hex
      rw [hy, dist_self]
      exact hrr0 n
  have hyt : Tendsto yy atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) hyy hrrt
  refine ⟨fun n => c'.symm (yy n), ?_, ?_⟩
  · have hc := (c'.continuousOn_symm.continuousAt
      (c'.open_target.mem_nhds (c'.map_source hsrc))).tendsto.comp hyt
    rwa [c'.left_inv hsrc] at hc
  · have hsmall := hrrt.eventually (ge_mem_nhds (half_pos hε))
    filter_upwards [hexh, hψ.eventually (eventually_ge_atTop k1), hsmall, hx 1 one_pos]
      with n hn hk hrn hfin
    have hsm : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (Lc.chart (ψ n) ∘ c'.symm) (ball z (3 * ε / 4)) :=
      (Lc.chart_smooth (ψ n)).comp (contMDiffOn_chart_symm.mono
        (ball_subset_closedBall.trans hK3t)) fun u hu => hn ⟨u, ball_subset_closedBall hu, rfl⟩
    have hcen : (Lc.chart (ψ n) ∘ c'.symm) z = Lc.chart (ψ n) q := by
      rw [Function.comp_apply, hzdef, c'.left_inv hsrc]
    have hne : riemannianEDistOf ((X (φ (ψ n))).S.base.metric ((X (φ (ψ n))).T + t))
        (Lc.chart (ψ n) q) (x n) ≠ ⊤ := ne_top_of_lt (hfin.trans ENNReal.ofReal_lt_top)
    have hlt : riemannianEDistOf ((X (φ (ψ n))).S.base.metric ((X (φ (ψ n))).T + t))
        ((Lc.chart (ψ n) ∘ c'.symm) z) (x n) < ENNReal.ofReal (sl * rr n) := by
      rw [hcen, ← ENNReal.ofReal_toReal hne]
      have hd0 : 0 ≤ dd n := ENNReal.toReal_nonneg
      have hsl0 : sl ≠ 0 := hslp.ne'
      have h' : sl * (2 * dd n / sl) = 2 * dd n := by field_simp
      have hrw : sl * rr n = 2 * dd n + sl / ((n : ℝ) + 1) := by
        change sl * (2 * dd n / sl + 1 / ((n : ℝ) + 1)) = _
        rw [mul_add, h', mul_one_div]
      have hpos : 0 < sl / ((n : ℝ) + 1) := by positivity
      rw [ENNReal.ofReal_lt_ofReal_iff (by rw [hrw]; linarith), hrw]
      change dd n < _
      linarith
    obtain ⟨y0, hy0, hy0x⟩ := RicciFlow.Geometry.chartBallCapture'.{u} E d (X (φ (ψ n))).M
      ((X (φ (ψ n))).S.base.metric ((X (φ (ψ n))).T + t)) (Lc.chart (ψ n) ∘ c'.symm)
      (ball z (3 * ε / 4)) z (rr n) (lam / 2) hd isOpen_ball hsm (half_pos hlam)
      ((closedBall_subset_closedBall hrn).trans hKU)
      (fun u hu v => hlow _ hk u (closedBall_subset_closedBall hrn hu) v) (x n) hlt
    have hex : ∃ y ∈ closedBall z (rr n), (Lc.chart (ψ n) ∘ c'.symm) y = x n :=
      ⟨y0, hy0, hy0x⟩
    have hyn : yy n = hex.choose := dite_eq_left hex
    refine ⟨?_, ?_⟩
    · rw [hyn]
      exact hn ⟨_, closedBall_subset_closedBall (by linarith) hex.choose_spec.1, rfl⟩
    · rw [hyn]
      exact hex.choose_spec.2

/-! ## The centre capture -/

/-- **Child (c-i) of 7a-4(i), proved** (`CentredLimitCentreCaptureStatement`; see the module
docstring). -/
theorem centredLimitCentreCapture : CentredLimitCentreCaptureStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' c hc hint hcd q hx Lc₀ hreach
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hκκ : StrictMono (κ ∘ κ') := hκ.comp hκ'
  have hreg : c.toSpaceTime (q, ⟨-1 / 2, hc⟩) ∈ R.flow.regularPart :=
    ⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hint), ⟨(q, ⟨-1 / 2, hc⟩), rfl⟩⟩
  -- the centres converge along `κ ∘ κ'` to `c(q, -1/2)`
  have hpc : LimitRowAlongPointsConverge C (κ ∘ κ') (fun _ => -(1 / 2))
      (fun n => p (φ ((κ ∘ κ') n))) (c.toSpaceTime (q, ⟨-1 / 2, hc⟩)) := by
    rw [hx]
    obtain ⟨xs, hxs, hcw⟩ := hconv
    refine ⟨fun k => xs (κ' k), fun k => ⟨(hxs (κ' k)).1.trans (by norm_num), (hxs (κ' k)).2⟩,
      ?_⟩
    exact MetricFlow.SmoothConvergence.pointConvergesWithin_reindex_comp hκ' hcw
  -- the floor at the centres (Theorem 9.31(c))
  obtain ⟨ρ, hρ, hfl⟩ := limitRowConvergentPointFloor (E := E) Y (h.limitRow Y hent) htol φ R
    C hlim (1 / 2) (by norm_num) (κ ∘ κ') hκκ _ _ hreg (by norm_num) hpc
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfl
  have hσ : StrictMono fun k : ℕ => k + N := fun a b hab => Nat.add_lt_add_right hab N
  -- the chart points of `q` and the centres are close
  have hclose := limitRowFloorPointsClose' (E := E) Y (h.limitRow Y hent) htol φ R C hlim
    (1 / 2) (by norm_num) ρ hρ (κ ∘ κ') hκκ (fun k => k + N) hσ (fun _ => -1 / 2)
    (fun n => Lc₀.chart ((κ ∘ κ') n) q) (fun k => p (φ ((κ ∘ κ') (k + N))))
    (c.toSpaceTime (q, ⟨-1 / 2, hc⟩)) (Eventually.of_forall fun _ => by norm_num)
    (fun k => hN _ (Nat.le_add_left N k)) hreach (hpc.comp' hσ)
  refine Lc₀.exists_tendsto_chart_eq_of_edist (hcd.trans hdim.symm) hκκ.tendsto_atTop q
    (fun n => p (φ ((κ ∘ κ') n))) fun r hr => ?_
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hclose r hr)
  refine eventually_atTop.2 ⟨K + N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + N := ⟨n - N, by omega⟩
  have e : ((h.limitRow Y hent) (φ ((κ ∘ κ') (k + N)))).T + -1 / 2 =
      ((h.limitRow Y hent) (φ ((κ ∘ κ') (k + N)))).T - 1 / 2 := by ring
  rw [e]
  exact hK k (by omega)

end RicciFlow.Bamler.Structure
