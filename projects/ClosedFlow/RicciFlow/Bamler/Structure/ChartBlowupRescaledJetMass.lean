/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartBlowupRescaledControlSmooth

/-! # Ball masses of the rescaled densities, uniformly on time intervals

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325, step A1. The proved conjunct (M) (`chartBlowupRescaledMass`) bounds the ball
masses `∫_{B̄(0, R)} u_n(T)` eventually for each fixed `T`. The parabolic interior estimate needs
the bound uniformly for `T` in a compact interval `[T₁, T₂]`, `T₁ > 0`
(`eventually_blowupRescaled_mass_Icc`). The proof is that of (M): the single-time argument
(`blowupRescaled_mass_le_of_good`) only uses that the blow-up chart is good on the ball and that
`t - τ_n T ∈ J`, and both hold eventually uniformly in `T ∈ [T₁, T₂]`
(`eventually_blowup_density_near_Icc`).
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

variable {m : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]

/-- **The blow-up chart is eventually good on a ball, uniformly for `T ∈ [T₁, T₂]`.** -/
theorem eventually_blowup_density_near_Icc
    {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {c d : ℝ} (hcd : c ≤ d)
    (hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {t : ℝ}
    (hct : c < t) (htd : t < d) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {τs : ℕ → ℝ}
    (hτs0 : ∀ n, 0 < τs n) (hτs : Tendsto τs atTop (𝓝 0)) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ T ∈ Icc T₁ T₂, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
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
  have hτT : Tendsto (fun n => τs n * T₂) atTop (𝓝 0) := by
    simpa using hτs.mul_const T₂
  filter_upwards [hsq.eventually (gt_mem_nhds hδ'0), hτT.eventually (gt_mem_nhds hδ'0)]
    with n hn1 hn2 T hT y hy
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
  have hT0 : 0 < T := hT₁.trans_le hT.1
  have hτT' : τs n * T ≤ τs n * T₂ := mul_le_mul_of_nonneg_left hT.2 (hτs0 n).le
  refine ⟨hrt ?_, hnear _ _ ?_ (hnorm.trans_le (min_le_left _ _))⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    exact hnorm.trans_le (min_le_right _ _)
  · rw [show t - τs n * T - t = -(τs n * T) by ring, abs_neg,
      abs_of_pos (mul_pos (hτs0 n) hT0)]
    exact (hτT'.trans_lt hn2).trans_le (min_le_left _ _)

variable [T2Space M] [SigmaCompactSpace M]

/-- **The single-time mass bound**, from a good blow-up chart on the ball. -/
theorem blowupRescaled_mass_le_of_good {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {t : ℝ}
    (p : M) {v : ℝ → M → ℝ} (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hL : ∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = (g t).inner p w w) {τs : ℕ → ℝ}
    (hτs0 : ∀ n, 0 < τs n) {n : ℕ} {T R δ : ℝ} (hδ : 0 < δ)
    (hvs : IsConjugateHeatOn g (t - τs n * T) (t - τs n * T) v)
    (hv0 : ∀ y, 0 ≤ v (t - τs n * T) y)
    (hmass : densityMeasure g v (t - τs n * T) univ ≤ 1)
    (hgood : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
      extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y ∈ (extChartAt (𝓡 m) p).target ∧
      |chartDensity (g (t - τs n * T)) p ((extChartAt (𝓡 m) p).symm
          (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y)) - chartDensity (g t) p p| <
        chartDensity (g t) p p * δ / (1 + δ)) :
    ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
      ENNReal.ofReal (blowupRescaled p L v t τs n T x) ≤ ENNReal.ofReal (1 + δ) := by
  set ρ₀ := chartDensity (g t) p p with hρ₀
  have hρ0 : 0 < ρ₀ := chartDensity_pos (g t) p (FiberBundle.mem_baseSet_trivializationAt' p)
  set s := t - τs n * T with hs
  have hfm := measurable_slice_of_conjugate hvs
  have hid := setLIntegral_blowup_image (g s) (g t) p L hL (hτs0 n) (fun y hy => (hgood y hy).1)
    hfm
  set K := (fun y => (extChartAt (𝓡 m) p).symm
    (extChartAt (𝓡 m) p p + Real.sqrt (τs n) • L.symm y)) '' closedBall 0 R with hK
  have hKle : ∫⁻ q in K, ENNReal.ofReal (v s q) ∂riemannianVolumeMeasure (𝓡 m) M (g s) ≤ 1 :=
    calc _ ≤ densityMeasure g v s K := withDensity_apply_le _ _
      _ ≤ densityMeasure g v s univ := measure_mono (subset_univ _)
      _ ≤ 1 := hmass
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
    have hw0 : 0 ≤ w := hv0 _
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

/-- **Eventual ball masses, uniformly on `[T₁, T₂]`.** -/
theorem eventually_blowupRescaled_mass_Icc {g : ℝ → SmoothRiemannianMetric (𝓡 m) M}
    {J : Set ℝ} (hRF : RicciFlow.Geometry.IsRicciFlowOn g J) {t : ℝ} (ht : J ∈ 𝓝 t)
    (p : M) {v : ℝ → M → ℝ}
    (hv : ∀ c ∈ J, ∀ d, c ≤ d → d < t → IsConjugateHeatOn g c d v)
    (hv0 : ∀ s ∈ J, s < t → ∀ y, 0 ≤ v s y)
    (hmass : ∀ s ∈ J, s < t → densityMeasure g v s univ ≤ 1)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hL : ∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = (g t).inner p w w) {τs : ℕ → ℝ}
    (hτs0 : ∀ n, 0 < τs n) (hτs : Tendsto τs atTop (𝓝 0)) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁)
    (R : ℝ) :
    ∀ᶠ n in atTop, ∀ T ∈ Icc T₁ T₂, ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
      ENNReal.ofReal (blowupRescaled p L v t τs n T x) ≤ ENNReal.ofReal 2 := by
  obtain ⟨c, d, hcd, hct, htd, hsm⟩ := exists_smooth_window hRF ht
  have hρ0 : 0 < chartDensity (g t) p p :=
    chartDensity_pos (g t) p (FiberBundle.mem_baseSet_trivializationAt' p)
  have hε : 0 < chartDensity (g t) p p * 1 / (1 + 1) := by positivity
  obtain ⟨ε₀, hε₀, hε₀J⟩ := Metric.mem_nhds_iff.mp ht
  have hτT : Tendsto (fun n => τs n * T₂) atTop (𝓝 0) := by
    simpa using hτs.mul_const T₂
  filter_upwards [eventually_blowup_density_near_Icc hcd hsm hct htd p L hτs0 hτs hT₁ R hε,
    hτT.eventually (gt_mem_nhds hε₀)] with n hgood hn T hT
  have hT0 : 0 < T := hT₁.trans_le hT.1
  have hpos : 0 < τs n * T := mul_pos (hτs0 n) hT0
  have hle : τs n * T ≤ τs n * T₂ := mul_le_mul_of_nonneg_left hT.2 (hτs0 n).le
  have hsJ : t - τs n * T ∈ J := hε₀J (by
    rw [Metric.mem_ball, Real.dist_eq, show t - τs n * T - t = -(τs n * T) by ring, abs_neg,
      abs_of_pos hpos]
    linarith)
  have hst : t - τs n * T < t := by linarith
  have h := blowupRescaled_mass_le_of_good p L hL hτs0 (n := n) (T := T) (R := R) one_pos
    (hv _ hsJ _ le_rfl hst) (hv0 _ hsJ hst) (hmass _ hsJ hst) (hgood T hT)
  calc _ ≤ ENNReal.ofReal (1 + 1) := h
    _ = ENNReal.ofReal 2 := by norm_num

end RicciFlow.Bamler.Structure
