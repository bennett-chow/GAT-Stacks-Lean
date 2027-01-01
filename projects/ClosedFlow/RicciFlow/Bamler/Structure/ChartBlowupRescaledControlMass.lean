/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartBlowupRescaledControl
import RicciFlow.Bamler.Structure.SmallBallGaussianVolumeGeometry
import RicciFlow.Analysis.Heat.ChartBlowupRescaledVolume

/-! # Mass and concentration of the rescaled densities

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325, step A1. We prove two of the four conjuncts of
`ChartBlowupRescaledControlStatement`:

* `chartBlowupRescaledMass : ChartBlowupRescaledMassStatement` (M);
* `chartBlowupRescaledConcentration : ChartBlowupRescaledConcentrationStatement` (C).

Write `s_n = t - τ_n T`, `Φ_n = blowupChart p L τ_n` and `K_n = Φ_n(B̄(0, R))`. By
`setLIntegral_blowup_image`,
`∫_{K_n} v_{s_n} dg_{s_n} = ∫_{B̄(0, R)} (ρ_{s_n}(Φ_n y) / ρ_t(p)) u_n(T, y) dy`, and the density
ratio tends to `1` uniformly on the ball (`eventually_blowup_density_near`, continuity of the
chart density in space and time). For (M) the left side is `≤ 1`. For (C), the
`g_{s_n}`-ball of radius `D √(τ_n T)` about `p` lies in `Φ_n(B̄(0, (D + 1) √T))`
(`chartBlowupDistance` at scale `τ_n T`), and the concentration hypothesis bounds its mass
below.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.ChartBlowupRescaled
open scoped Topology ENNReal NNReal Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

section Density

variable {m : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]

/-- **Joint continuity of the chart density at `(t, e(p))`.** -/
theorem exists_chartDensity_near
    {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {c d : ℝ} (hcd : c ≤ d)
    (hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {t : ℝ}
    (hct : c < t) (htd : t < d) (p : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : ℝ) (z : EuclideanSpace ℝ (Fin m)), |s - t| < δ →
      ‖z - extChartAt (𝓡 m) p p‖ < δ →
      |chartDensity (g s) p ((extChartAt (𝓡 m) p).symm z) - chartDensity (g t) p p| < ε := by
  set e := extChartAt (𝓡 m) p with he
  have hb : (trivializationAt (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m)) p).baseSet ∈ 𝓝 p :=
    (trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) p).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' p)
  have hslab : Icc c d ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m)) p).baseSet ∈ 𝓝 (t, p) :=
    prod_mem_nhds (Icc_mem_nhds hct htd) hb
  have hcont : Tendsto (fun q : ℝ × M => chartDensity (g q.1) p q.2) (𝓝 (t, p))
      (𝓝 (chartDensity (g t) p p)) :=
    ((chartDensity_family_continuousOn g p
      (hsm.chartGramMatrix_continuousOn_carrier p)).continuousAt hslab).tendsto
  have hsymm : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin m) => e.symm q.2)
      (𝓝 (t, e p)) (𝓝 p) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓡 m) p).tendsto.comp
      (continuous_snd.tendsto (t, e p))
    rwa [Function.comp_def, extChartAt_to_inv] at h
  have hmap : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin m) => (q.1, e.symm q.2))
      (𝓝 (t, e p)) (𝓝 (t, p)) :=
    (continuous_fst.tendsto (t, e p)).prodMk_nhds hsymm
  have hev := (hcont.comp hmap).eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ, hδ, fun s z hs hz => ?_⟩
  have hmem : (s, z) ∈ Metric.ball (t, e p) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
    exact ⟨hs, hz⟩
  have h := hδb hmem
  simp only [Function.comp_apply, Real.dist_eq] at h
  exact h

/-- **The blow-up chart is eventually good on a ball.** For `τ_n → 0`, `T > 0`, `R` and
`ε > 0`: eventually, for `‖y‖ ≤ R`, the point `e(p) + √τ_n L⁻¹ y` lies in the chart target
and the chart density of `g(t - τ_n T)` there is within `ε` of `ρ_t(p)`. -/
theorem eventually_blowup_density_near
    {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {c d : ℝ} (hcd : c ≤ d)
    (hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {t : ℝ}
    (hct : c < t) (htd : t < d) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {τs : ℕ → ℝ}
    (hτs0 : ∀ n, 0 < τs n) (hτs : Tendsto τs atTop (𝓝 0)) {T : ℝ} (hT : 0 < T) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
      extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y ∈ (extChartAt (𝓡 m) p).target ∧
      |chartDensity (g (t - τs n * T)) p ((extChartAt (𝓡 m) p).symm
          (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y)) - chartDensity (g t) p p| < ε := by
  set e := extChartAt (𝓡 m) p with he
  obtain ⟨δ, hδ, hnear⟩ := exists_chartDensity_near hcd hsm hct htd p hε
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := 𝓡 m) p) (e p)
    (mem_extChartAt_target p)
  set δ' := min δ r with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ hr
  set CL := ‖(L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖ with hCL
  set B := (CL + 1) * (|R| + 1) with hB
  have hB0 : 0 < B := by positivity
  have hsq : Tendsto (fun n => Real.sqrt (τs n) * B) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).comp hτs).mul_const B
    simpa using h
  have hτT : Tendsto (fun n => τs n * T) atTop (𝓝 0) := by
    simpa using hτs.mul_const T
  filter_upwards [hsq.eventually (gt_mem_nhds hδ'0), hτT.eventually (gt_mem_nhds hδ'0)]
    with n hn1 hn2 y hy
  have hy' : ‖y‖ ≤ |R| + 1 := by
    rw [mem_closedBall_zero_iff] at hy
    linarith [le_abs_self R]
  have hnorm : ‖e p + Real.sqrt (τs n) • L.symm y - e p‖ < δ' := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : ‖L.symm y‖ ≤ CL * ‖y‖ := by
      have := (L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).le_opNorm y
      simpa using this
    have h2 : CL * ‖y‖ ≤ B :=
      mul_le_mul (by linarith) hy' (norm_nonneg _) (by positivity)
    calc Real.sqrt (τs n) * ‖L.symm y‖ ≤ Real.sqrt (τs n) * B :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Real.sqrt_nonneg _)
      _ < δ' := hn1
  refine ⟨hrt ?_, hnear _ _ ?_ (hnorm.trans_le (min_le_left _ _))⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    exact hnorm.trans_le (min_le_right _ _)
  · rw [show t - τs n * T - t = -(τs n * T) by ring, abs_neg,
      abs_of_pos (mul_pos (hτs0 n) hT)]
    exact hn2.trans_le (min_le_left _ _)

end Density

section Assembly

variable {m : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]

/-- A closed time window `[c, d] ⊆ J` around `t` on which `g` is smooth. -/
theorem exists_smooth_window [T2Space M] {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {J : Set ℝ}
    (hRF : RicciFlow.Geometry.IsRicciFlowOn g J) {t : ℝ} (ht : J ∈ 𝓝 t) :
    ∃ c d : ℝ, ∃ hcd : c ≤ d, c < t ∧ t < d ∧
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g := by
  obtain ⟨ε, hε, hεJ⟩ := Metric.mem_nhds_iff.mp ht
  set c := t - ε / 2 with hc
  set d := t + ε / 2 with hd
  have hct : c < t := by rw [hc]; linarith
  have htd : t < d := by rw [hd]; linarith
  have hcd : c ≤ d := (hct.trans htd).le
  have hIJ : Icc c d ⊆ J := fun x hx => hεJ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hc, hd])
  exact ⟨c, d, hcd, hct, htd,
    (hRF.locallySmooth c (hIJ ⟨le_rfl, hcd⟩) d (hIJ ⟨hcd, le_rfl⟩) hcd).metricFamilySmoothOn hcd⟩

omit [IsManifold (𝓡 m) ∞ M] in
/-- The image of a closed ball under the blow-up chart is compact when the ball maps into the
chart target. -/
theorem isCompact_blowup_image (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {τ R : ℝ}
    (hT : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
      extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y ∈ (extChartAt (𝓡 m) p).target) :
    IsCompact ((fun y => (extChartAt (𝓡 m) p).symm
      (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)) '' closedBall 0 R) := by
  have hzc : Continuous fun y : EuclideanSpace ℝ (Fin m) =>
      extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y := by fun_prop
  exact (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).comp hzc.continuousOn hT)

/-- The slice `v_s` of a conjugate heat solution is measurable. -/
theorem measurable_slice_of_conjugate {g : ℝ → SmoothRiemannianMetric (𝓡 m) M}
    {v : ℝ → M → ℝ} {s : ℝ} (hv : IsConjugateHeatOn g s s v) :
    Measurable fun q => ENNReal.ofReal (v s q) := by
  have _ : BorelSpace M := ⟨rfl⟩
  exact ENNReal.measurable_ofReal.comp
    (hv.sliceSmooth s ⟨le_rfl, le_rfl⟩).continuous.measurable

/-- Arithmetic for the concentration bound. -/
theorem one_sub_le_of_mul {ε : ℝ} (hε : 0 < ε) {X : ℝ≥0∞}
    (h : 1 - ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal (1 + ε / 2) * X) :
    1 - ENNReal.ofReal ε ≤ X := by
  rcases le_or_gt 1 ε with h1 | h1
  · rw [tsub_eq_zero_of_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1)]
    exact bot_le
  by_cases hX : X = ⊤
  · rw [hX]; exact le_top
  have hX' : X = ENNReal.ofReal X.toReal := (ENNReal.ofReal_toReal hX).symm
  rw [hX', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by positivity)] at h
  rw [hX', ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hε.le]
  have hx0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith

end Assembly

/-- **(M) Eventual ball masses of the rescaled densities.** -/
theorem chartBlowupRescaledMass : ChartBlowupRescaledMassStatement.{u} := by
  intro m hm M _ _ _ _ _ g J hJc hRF t ht p v hv hv0 hmass hconc L hL τs hτs0 hτs T hT R δ hδ
  obtain ⟨c, d, hcd, hct, htd, hsm⟩ := exists_smooth_window hRF ht
  set ρ₀ := chartDensity (g t) p p with hρ₀
  have hρ0 : 0 < ρ₀ := chartDensity_pos (g t) p (FiberBundle.mem_baseSet_trivializationAt' p)
  have hε : 0 < ρ₀ * δ / (1 + δ) := by positivity
  have hlim : Tendsto (fun n => t - τs n * T) atTop (𝓝 t) := by
    have := (tendsto_const_nhds (x := t)).sub (hτs.mul_const T)
    simpa using this
  filter_upwards [eventually_blowup_density_near hcd hsm hct htd p L hτs0 hτs hT R hε,
    hlim.eventually ht] with n hgood hsJ
  set s := t - τs n * T with hs
  have hst : s < t := by rw [hs]; linarith [mul_pos (hτs0 n) hT]
  have hvs : IsConjugateHeatOn g s s v := hv s hsJ s le_rfl hst
  have hfm := measurable_slice_of_conjugate hvs
  have hid := setLIntegral_blowup_image (g s) (g t) p L hL (hτs0 n) (fun y hy => (hgood y hy).1)
    hfm
  set K := (fun y => (extChartAt (𝓡 m) p).symm
    (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y)) '' closedBall 0 R with hK
  have hKle : ∫⁻ q in K, ENNReal.ofReal (v s q) ∂riemannianVolumeMeasure (𝓡 m) M (g s) ≤ 1 :=
    calc _ ≤ densityMeasure g v s K := withDensity_apply_le _ _
      _ ≤ densityMeasure g v s univ := measure_mono (subset_univ _)
      _ ≤ 1 := hmass s hsJ hst
  set a := τs n ^ ((m : ℝ) / 2) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg (hτs0 n).le _
  have hpt : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
      ENNReal.ofReal (1 / (1 + δ)) * ENNReal.ofReal (blowupRescaled p L v t τs n T y) ≤
        ENNReal.ofReal (a / ρ₀) *
          (ENNReal.ofReal (chartDensity (g s) p ((extChartAt (𝓡 m) p).symm
            (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y))) *
          ENNReal.ofReal (v s ((extChartAt (𝓡 m) p).symm
            (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y)))) := by
    intro y hy
    set ρ' := chartDensity (g s) p ((extChartAt (𝓡 m) p).symm
      (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y)) with hρ'
    set w := v s ((extChartAt (𝓡 m) p).symm
      (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y)) with hw
    have hw0 : 0 ≤ w := hv0 s hsJ hst _
    have hρ'0 : 0 ≤ ρ' := Real.sqrt_nonneg _
    have hclose := (abs_lt.mp (hgood y hy).2).1
    have hρlow : ρ₀ / (1 + δ) ≤ ρ' := by
      have : ρ₀ / (1 + δ) = ρ₀ - ρ₀ * δ / (1 + δ) := by field_simp; ring
      linarith
    have hu : blowupRescaled p L v t τs n T y = a * w := rfl
    rw [hu, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hρ'0,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrat : 1 / (1 + δ) ≤ ρ' / ρ₀ := by
      rw [div_le_div_iff₀ (by positivity) hρ0]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + δ)).mp hρlow
      linarith
    calc 1 / (1 + δ) * (a * w) ≤ ρ' / ρ₀ * (a * w) :=
          mul_le_mul_of_nonneg_right hrat (by positivity)
      _ = a / ρ₀ * (ρ' * w) := by ring
  have hmain : ENNReal.ofReal (1 / (1 + δ)) *
      ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
        ENNReal.ofReal (blowupRescaled p L v t τs n T x) ≤ 1 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ∫⁻ y in closedBall (0 : EuclideanSpace ℝ (Fin m)) R, ENNReal.ofReal (a / ρ₀) *
          (ENNReal.ofReal (chartDensity (g s) p ((extChartAt (𝓡 m) p).symm
            (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y))) *
          ENNReal.ofReal (v s ((extChartAt (𝓡 m) p).symm
            (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y)))) :=
          setLIntegral_mono' measurableSet_closedBall hpt
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hid]
      _ ≤ 1 := hKle
  calc ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
        ENNReal.ofReal (blowupRescaled p L v t τs n T x)
      = (ENNReal.ofReal (1 + δ) * ENNReal.ofReal (1 / (1 + δ))) *
          ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
            ENNReal.ofReal (blowupRescaled p L v t τs n T x) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity),
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (1 + δ) * (ENNReal.ofReal (1 / (1 + δ)) *
          ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
            ENNReal.ofReal (blowupRescaled p L v t τs n T x)) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal (1 + δ) * 1 := by gcongr
    _ = ENNReal.ofReal (1 + δ) := mul_one _

/-- **(C) Parabolic concentration of the rescaled densities.** -/
theorem chartBlowupRescaledConcentration : ChartBlowupRescaledConcentrationStatement.{u} := by
  intro m hm M _ _ _ _ _ g J hJc hRF t ht p v hv hv0 hmass hconc L hL τs hτs0 hτs ε hε
  have _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨D₀, hD₀, τ₀, hτ₀, hc⟩ := hconc (ε / 2) (half_pos hε)
  refine ⟨D₀ + 1, by positivity, fun T hT => ?_⟩
  obtain ⟨c, d, hcd, hct, htd, hsm⟩ := exists_smooth_window hRF ht
  set ρ₀ := chartDensity (g t) p p with hρ₀
  have hρ0 : 0 < ρ₀ := chartDensity_pos (g t) p (FiberBundle.mem_baseSet_trivializationAt' p)
  have hε' : 0 < ρ₀ * (ε / 2) := by positivity
  obtain ⟨τ₁, hτ₁, hcov⟩ := chartBlowupDistance m hm g J hRF t ht p L hL D₀ 1 one_pos
  have hlim : Tendsto (fun n => t - τs n * T) atTop (𝓝 t) := by
    have := (tendsto_const_nhds (x := t)).sub (hτs.mul_const T)
    simpa using this
  have hτT : Tendsto (fun n => τs n * T) atTop (𝓝 0) := by
    simpa using hτs.mul_const T
  filter_upwards [eventually_blowup_density_near hcd hsm hct htd p L hτs0 hτs hT
      ((D₀ + 1) * Real.sqrt T) hε', hlim.eventually ht, hτT.eventually (gt_mem_nhds hτ₁),
      hτT.eventually (gt_mem_nhds hτ₀)] with n hgood hsJ hn1 hn0
  set s := t - τs n * T with hs
  have hτn : 0 < τs n * T := mul_pos (hτs0 n) hT
  have hst : s < t := by rw [hs]; linarith
  have hvs : IsConjugateHeatOn g s s v := hv s hsJ s le_rfl hst
  have hfm := measurable_slice_of_conjugate hvs
  have hid := setLIntegral_blowup_image (g s) (g t) p L hL (hτs0 n) (fun y hy => (hgood y hy).1)
    hfm
  set K := (fun y => (extChartAt (𝓡 m) p).symm
    (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y)) ''
      closedBall 0 ((D₀ + 1) * Real.sqrt T) with hK
  have hKc : IsCompact K := isCompact_blowup_image p L (fun y hy => (hgood y hy).1)
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hts : t - s = τs n * T := by rw [hs]; ring
  have hsub : riemannianBallOf (g s) p (D₀ * Real.sqrt (t - s)) ⊆ K := by
    intro q hq
    rw [hts] at hq
    obtain ⟨y', hy', hyq, -⟩ := hcov (τs n * T) hτn hn1 q hq
    refine ⟨Real.sqrt T • y', ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right hy' (Real.sqrt_nonneg _)
    · rw [← hyq]
      simp only [blowupChart]
      rw [map_smul, smul_smul, Real.sqrt_mul (hτs0 n).le T]
  have hlow := hc s hsJ (by rw [hs]; linarith) hst
  set a := τs n ^ ((m : ℝ) / 2) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg (hτs0 n).le _
  have hpt : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) ((D₀ + 1) * Real.sqrt T),
      ENNReal.ofReal (a / ρ₀) *
          (ENNReal.ofReal (chartDensity (g s) p ((extChartAt (𝓡 m) p).symm
            (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y))) *
          ENNReal.ofReal (v s ((extChartAt (𝓡 m) p).symm
            (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y)))) ≤
        ENNReal.ofReal (1 + ε / 2) * ENNReal.ofReal (blowupRescaled p L v t τs n T y) := by
    intro y hy
    set ρ' := chartDensity (g s) p ((extChartAt (𝓡 m) p).symm
      (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y)) with hρ'
    set w := v s ((extChartAt (𝓡 m) p).symm
      (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y)) with hw
    have hw0 : 0 ≤ w := hv0 s hsJ hst _
    have hρ'0 : 0 ≤ ρ' := Real.sqrt_nonneg _
    have hclose := (abs_lt.mp (hgood y hy).2).2
    have hu : blowupRescaled p L v t τs n T y = a * w := rfl
    rw [hu, ← ENNReal.ofReal_mul hρ'0, ← ENNReal.ofReal_mul (div_nonneg ha0 hρ0.le),
      ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 1 + ε / 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrat : ρ' / ρ₀ ≤ 1 + ε / 2 := by
      rw [div_le_iff₀ hρ0]
      linarith
    calc a / ρ₀ * (ρ' * w) = ρ' / ρ₀ * (a * w) := by ring
      _ ≤ (1 + ε / 2) * (a * w) := mul_le_mul_of_nonneg_right hrat (by positivity)
  refine one_sub_le_of_mul hε ?_
  calc 1 - ENNReal.ofReal (ε / 2)
      ≤ densityMeasure g v s (riemannianBallOf (g s) p (D₀ * Real.sqrt (t - s))) := hlow
    _ ≤ densityMeasure g v s K := measure_mono hsub
    _ = ∫⁻ q in K, ENNReal.ofReal (v s q) ∂riemannianVolumeMeasure (𝓡 m) M (g s) :=
        withDensity_apply _ hKm
    _ = ∫⁻ y in closedBall (0 : EuclideanSpace ℝ (Fin m)) ((D₀ + 1) * Real.sqrt T),
          ENNReal.ofReal (a / ρ₀) *
          (ENNReal.ofReal (chartDensity (g s) p ((extChartAt (𝓡 m) p).symm
            (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y))) *
          ENNReal.ofReal (v s ((extChartAt (𝓡 m) p).symm
            (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y)))) := by
        rw [hid, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ y in closedBall (0 : EuclideanSpace ℝ (Fin m)) ((D₀ + 1) * Real.sqrt T),
          ENNReal.ofReal (1 + ε / 2) * ENNReal.ofReal (blowupRescaled p L v t τs n T y) :=
        setLIntegral_mono' measurableSet_closedBall hpt
    _ = ENNReal.ofReal (1 + ε / 2) *
          ∫⁻ y in closedBall (0 : EuclideanSpace ℝ (Fin m)) ((D₀ + 1) * Real.sqrt T),
            ENNReal.ofReal (blowupRescaled p L v t τs n T y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end RicciFlow.Bamler.Structure
