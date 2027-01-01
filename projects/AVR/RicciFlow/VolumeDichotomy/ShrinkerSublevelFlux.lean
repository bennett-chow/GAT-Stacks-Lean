/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Sublevel
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Normalized
import DifferentialGeometry.Geometry.Metric.RicciSoliton.SublevelFlux

/-! A ramp form of Green's identity on every compact sublevel, including critical values.
The cutoff vanishes at and above the endpoint; no regular-value assumption enters.
This supplies the critical-value extension needed for GSM 235, `GRS-Chap-4.tex`,
`n over 2 V minus R Formula` and `Thm AVR Exists`.
-/

noncomputable section
open Bundle Filter Manifold Set MeasureTheory
open DifferentialGeometry Geometry Geometry.Operator Integral.Measure Integral.DivergenceTheorem
open DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Green's identity with the ramp `(t-f)₊`, without any regularity assumption on `t`. -/
theorem integral_normGradSq_lt_sublevel_eq_integral_ramp_laplacian
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hcompact : IsCompact {x : M | f x ≤ t}) :
    (∫ x in {x : M | f x < t}, normGradSqFun g f x
      ∂(riemannianVolumeMeasure I M g)) =
    ∫ x in {x : M | f x < t}, (t - f x) * ΔG g f x
      ∂(riemannianVolumeMeasure I M g) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let K : Set M := {x | f x ≤ t}
  let U : Set M := {x | f x < t}
  let a : ℕ → ℝ := fun n => n + 1
  let u : ℕ → M → ℝ := fun n x => 2 + a n * (f x - t)
  let χ : ℕ → M → ℝ := fun n x => CutoffProfile.value (u n x)
  let φ : ℕ → M → ℝ := fun n x => (t - f x) * χ n x
  let d : ℕ → M → ℝ := fun n x =>
    -χ n x + (t - f x) * a n * deriv CutoffProfile.value (u n x)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hχ (n : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (χ n) :=
    CutoffProfile.contDiff.comp_contMDiff
      (contMDiff_const.add (contMDiff_const.mul (f.contMDiff.sub contMDiff_const)))
  have hφ (n : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (φ n) :=
    (contMDiff_const.sub f.contMDiff).mul (hχ n)
  have hzero (n : ℕ) {x : M} (hx : t ≤ f x) : χ n x = 0 := by
    apply CutoffProfile.zero_of_two_le
    dsimp [u]
    nlinarith [ha n]
  have hd_zero (n : ℕ) {x : M} (hx : t ≤ f x) : d n x = 0 := by
    have hu : 2 ≤ u n x := by dsimp [u]; nlinarith [ha n]
    simp [d, hzero n hx, CutoffProfile.deriv_zero_of_ge hu]
  have hφcs (n : ℕ) : HasCompactSupport (φ n) := by
    apply HasCompactSupport.of_support_subset_isCompact hcompact
    intro x hx
    by_contra hxt
    have hle : t ≤ f x := (lt_of_not_ge hxt).le
    exact hx (by simp [φ, hzero n hle])
  have hgrad (n : ℕ) (x : M) :
      gradFun g (φ n) x = d n x • gradFun g f x := by
    let p : ℝ → ℝ := fun s => (t - s) * CutoffProfile.value (2 + a n * (s - t))
    have hlin : HasDerivAt (fun s : ℝ => 2 + a n * (s - t)) (a n) (f x) := by
      have h := (hasDerivAt_const (f x) (2 : ℝ)).add
        ((hasDerivAt_const (f x) (a n)).mul ((hasDerivAt_id (f x)).sub_const t))
      exact (h.congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    have hp : HasDerivAt p (d n x) (f x) := by
      have hraw := ((hasDerivAt_const (f x) t).sub (hasDerivAt_id (f x))).mul
        (((CutoffProfile.contDiff.differentiable (by simp) _).hasDerivAt).comp (f x) hlin)
      exact (hraw.congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)).congr_deriv (by dsimp [d, χ, u]; ring)
    have h := gradFun_comp g hp.differentiableAt
      (f.contMDiff.mdifferentiable (by simp) x)
    simpa only [hp.deriv] using h
  have hact (n : ℕ) (x : M) :
      tangentSectionAction (I := I) (gradG g f) (φ n) x = d n x * normGradSqFun g f x := by
    rw [tangentSectionAction_def, grad_g_apply,
      ← inner_gradFun_right g (φ n) x (gradFun g f x), hgrad]
    simp only [map_smul, smul_eq_mul, normGradSqFun_def]
  have hzero_int (n : ℕ) :
      (∫ x, φ n x * ΔG g f x + d n x * normGradSqFun g f x ∂μ) = 0 := by
    let X := smoothSmul (I := I) (φ n) (hφ n) (gradG g f)
    have hXcs : HasCompactSupport X := by
      apply HasCompactSupport.of_support_subset_isCompact (hφcs n)
      intro x hx
      apply subset_tsupport
      intro hz
      apply hx
      change φ n x • gradFun g f x = 0
      rw [hz, zero_smul]
    have hz := integral_divergence_eq_zero_of_hasCompactSupport g X hXcs
    convert hz using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      rw [divergence_g_smoothSmul, hact]
      rfl
  have hd_bound (n : ℕ) (x : M) : |d n x| ≤ 1 + CutoffProfile.derivBound := by
    have hr := CutoffProfile.mem_Icc (u n x)
    have hb := CutoffProfile.abs_deriv_le_derivBound (u n x)
    by_cases hl : u n x ≤ 1
    · simp only [d, CutoffProfile.deriv_zero_of_le hl, mul_zero, add_zero, abs_neg]
      exact (abs_of_nonneg hr.1 ▸ hr.2).trans (by linarith [CutoffProfile.derivBound_nonneg])
    · by_cases hh : 2 ≤ u n x
      · simp only [d, χ, CutoffProfile.zero_of_two_le hh, CutoffProfile.deriv_zero_of_ge hh,
          neg_zero, mul_zero, add_zero, abs_zero]
        linarith [CutoffProfile.derivBound_nonneg]
      · have hc : 0 ≤ (t - f x) * a n ∧ (t - f x) * a n ≤ 1 := by
          dsimp [u] at hl hh
          constructor <;> nlinarith
        have hm : |(t - f x) * a n * deriv CutoffProfile.value (u n x)| ≤
            CutoffProfile.derivBound := by
          rw [abs_mul, abs_of_nonneg hc.1]
          exact (mul_le_mul_of_nonneg_left hb hc.1).trans
            (mul_le_of_le_one_left CutoffProfile.derivBound_nonneg hc.2)
        exact (abs_add_le _ _).trans (by
          rw [abs_neg, abs_of_nonneg hr.1]
          exact add_le_add hr.2 hm)
  let lap := ΔG g f
  let N := normGradSqFun g f
  have hNc : Continuous N := normGradSqFun_continuous g f.contMDiff
  have hLc : Continuous lap := (Δ_g_contMDiff g f).continuous
  let B : M → ℝ := fun x => |t - f x| * |lap x| +
    (1 + CutoffProfile.derivBound) * |N x|
  let bound := K.indicator B
  let : IsFiniteMeasureOnCompacts μ :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hBint : Integrable bound μ :=
    (show IntegrableOn B K μ from
      (((continuous_const.sub f.contMDiff.continuous).abs.mul hLc.abs).add
        (continuous_const.mul hNc.abs)).continuousOn.integrableOn_compact
          hcompact).integrable_indicator
      hcompact.measurableSet
  have hlimcoeff (x : M) : Tendsto (fun n => φ n x * lap x + d n x * N x)
      atTop (𝓝 (U.indicator (fun x => (t - f x) * lap x - N x) x)) := by
    by_cases hx : x ∈ U
    · have harg : Tendsto (fun n => u n x) atTop atBot := by
        have hcoeff : Tendsto a atTop atTop := by
          simpa only [a, Nat.cast_add, Nat.cast_one] using
            tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
        exact tendsto_atBot_add_const_left atTop 2
          (hcoeff.atTop_mul_const_of_neg (sub_neg.mpr hx))
      have he : ∀ᶠ n in atTop, u n x ≤ 1 := tendsto_atBot.1 harg 1
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      simp [φ, χ, d, CutoffProfile.one_of_le_one hn,
        CutoffProfile.deriv_zero_of_le hn, hx, sub_eq_add_neg]
    · have hxt : t ≤ f x := le_of_not_gt hx
      have he : ∀ n, φ n x * lap x + d n x * N x = 0 := by
        intro n
        simp [φ, hzero n hxt, hd_zero n hxt]
      simp only [indicator_of_notMem hx]
      simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hbound (n : ℕ) (x : M) : ‖φ n x * lap x + d n x * N x‖ ≤ bound x := by
    by_cases hx : x ∈ K
    · rw [show bound x = B x from indicator_of_mem hx _]
      rw [Real.norm_eq_abs]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · rw [abs_mul, show |φ n x| = |t - f x| * χ n x by
          change |(t - f x) * χ n x| = _
          rw [abs_mul, abs_of_nonneg (CutoffProfile.mem_Icc _).1]]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg _) (CutoffProfile.mem_Icc _).2) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hd_bound n x) (abs_nonneg _)
    · have hxt : t ≤ f x := (lt_of_not_ge hx).le
      simp [φ, hzero n hxt, hd_zero n hxt, bound, hx]
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun x => φ n x * lap x + d n x * N x) μ := by
    have hdc : Continuous (d n) := by
      exact (hχ n).continuous.neg.add
        (((continuous_const.sub f.contMDiff.continuous).mul continuous_const).mul
          ((CutoffProfile.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv_one.comp
            (continuous_const.add
              (continuous_const.mul (f.contMDiff.continuous.sub continuous_const)))))
    exact (((hφ n).continuous.mul hLc).add (hdc.mul hNc)).aestronglyMeasurable
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := μ) (F := fun n x => φ n x * lap x + d n x * N x)
    (f := U.indicator (fun x => (t - f x) * lap x - N x)) (bound := bound)
    (Eventually.of_forall hmeas) (Eventually.of_forall fun n => Eventually.of_forall (hbound n))
    hBint (Eventually.of_forall hlimcoeff)
  have hUmeas : MeasurableSet U :=
    (isOpen_lt f.contMDiff.continuous continuous_const).measurableSet
  have hlimzero : (∫ x in U, (t - f x) * lap x - N x ∂μ) = 0 := by
    have heq := tendsto_nhds_unique hlim
      (show Tendsto (fun n => ∫ x, φ n x * lap x + d n x * N x ∂μ) atTop (𝓝 0) from
        by
          have hz : ∀ n, (∫ x, φ n x * lap x + d n x * N x ∂μ) = 0 := hzero_int
          simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    simpa only [integral_indicator hUmeas] using heq
  have hUK : U ⊆ K := fun x hx => (show f x ≤ t from le_of_lt hx)
  have hNint : IntegrableOn N U μ :=
    (hNc.continuousOn.integrableOn_compact hcompact).mono_set hUK
  have hLint : IntegrableOn (fun x => (t - f x) * lap x) U μ :=
    (((continuous_const.sub f.contMDiff.continuous).mul hLc).continuousOn.integrableOn_compact
      hcompact).mono_set hUK
  rw [integral_sub hLint hNint] at hlimzero
  exact (sub_eq_zero.mp hlimzero).symm

/-- The all-level ramp identity in the normalized shrinker convention. -/
theorem normalizedGradientRicciSoliton_integral_normGradSq_eq_ramp_scalar
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (t : ℝ)
    (hcompact : IsCompact {x : M | f x ≤ t}) :
    (∫ x in {x : M | f x < t}, normGradSqFun g f x
      ∂(riemannianVolumeMeasure I M g)) =
    ∫ x in {x : M | f x < t}, (t - f x) *
      ((Module.finrank ℝ E : ℝ) / 2 - Curvature.metricScalarAt g x)
      ∂(riemannianVolumeMeasure I M g) := by
  rw [integral_normGradSq_lt_sublevel_eq_integral_ramp_laplacian g f t hcompact]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have ht := gradientRicciSoliton_trace h.2.1 x
    have ht' : ΔG g f x = (Module.finrank ℝ E : ℝ) / 2 - Curvature.metricScalarAt g x := by
      simpa only [mul_one] using (eq_sub_of_add_eq' ht)
    exact congrArg (fun z : ℝ => (t - f x) * z) ht'

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy

open DifferentialGeometry.Topology.Morse

section RegularLevel
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

/-- At a regular level, the all-level derivative expression is volume plus the
canonical hypersurface flux. The Type 0 restriction belongs only to this
specialization of the pinned regular-level theorem. -/
theorem normalizedGradientRicciSoliton_three_volume_sub_scalar_eq_volume_add_flux
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (hproper : IsProperMap (f : M → ℝ))
    (hdim : Module.finrank ℝ E = 4) (t : ℝ)
    (hreg : ∀ x : M, f x = t → ¬ IsCriticalPointAt I f x) :
    let m := Module.finrank ℝ E - 1
    let hd : Module.finrank ℝ E = m + 1 :=
      (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E)))).symm
    let e : E ≃L[ℝ] MorseModel (m + 1) :=
      ContinuousLinearEquiv.ofFinrankEq (hd.trans (Module.finrank_fin_fun ℝ).symm)
    let J := I.transContinuousLinearEquiv e
    let hfJ : ContMDiff J 𝓘(ℝ, ℝ) ∞ (f : M → ℝ) :=
      (e.contMDiff_transContinuousLinearEquiv_left).mpr f.contMDiff
    let hregJ : ∀ x : M, f x = t → ¬ IsCriticalPointAt J f x := fun x hx hc =>
      hreg x hx ((isCriticalPointAt_transContinuousLinearEquiv_iff I e (f : M → ℝ) x).mp hc)
    letI := manifoldLevelSetChartedSpace J f t hfJ hregJ
    letI := manifoldLevelSetIsManifold J f t hfJ hregJ
    letI : SigmaCompactSpace (LevelSetSpace f t) :=
      (isClosed_eq f.contMDiff.continuous continuous_const).sigmaCompactSpace
    3 * (riemannianVolumeMeasure I M g).real {x | f x < t} -
      (∫ x in {x | f x < t}, Curvature.metricScalarAt g x
        ∂(riemannianVolumeMeasure I M g)) =
    (riemannianVolumeMeasure I M g).real {x | f x < t} +
      ∫ y : LevelSetSpace f t, Real.sqrt (normGradSqFun g f y.1)
        ∂(riemannianVolumeMeasure (𝓘(ℝ, MorseModel m)) (LevelSetSpace f t)
          (levelSetMetric J (g.transContinuousLinearEquiv e) f t hfJ hregJ)) := by
  have hf := normalizedGradientRicciSoliton_integral_scalar_eq_volume_sub_levelSet_flux
    h hproper t hreg
  dsimp only at hf ⊢
  have hc : (Module.finrank ℝ E : ℝ) / 2 = 2 := by rw [hdim]; norm_num
  rw [hc] at hf
  linarith

end RegularLevel
end RicciFlow.VolumeDichotomy
