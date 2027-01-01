import IndexTheory.Analysis.APSModeDeltaLimit

/-!
# The delta limit of the adjoint half-line APS heat kernels

The `DD*` (adjoint) half-line APS heat kernel tends to the delta function at the second point as
time goes to zero, against continuous compactly supported functions (vanishing at the boundary
in the Dirichlet case `λ < 0`), with a bound uniform in the eigenvalue and the time.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace IndexTheory

namespace SpectralEta

/-- **The δ-limit of one adjoint APS mode kernel**: for `f` continuous, vanishing for `|u| > A`,
and `v ≥ 0` (with `f(0) = 0` when `λ < 0` and `v = 0`, the Dirichlet case),
`∫₀^∞ k^adj_λ(r, u, v) f(u) du → f(v)` as `r → 0⁺`. -/
theorem tendsto_integral_apsKernelAdj_mul (lam : ℝ) {f : ℝ → ℝ} (hf : Continuous f) {A : ℝ}
    (hfA : ∀ u, A < |u| → f u = 0) {v : ℝ} (hv : 0 ≤ v) (hD : lam < 0 → v = 0 → f 0 = 0) :
    Tendsto (fun r => ∫ u in Ioi (0 : ℝ), apsHeatKernelAdj lam r u v * f u) (𝓝[>] 0) (𝓝 (f v)) := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_abs_gt hfA
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hcs
  have hexp : Tendsto (fun r : ℝ => Real.exp (-(lam ^ 2) * r)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun r : ℝ => Real.exp (-(lam ^ 2) * r)) (𝓝 0) (𝓝 (Real.exp (-(lam ^ 2) * 0))) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0)
    rw [mul_zero, Real.exp_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  by_cases hl : 0 ≤ lam
  · -- Robin
    have hcsa : HasCompactSupport fun u => f |u| :=
      hasCompactSupport_of_abs_gt (A := A) fun u hu => hfA |u| (by rwa [abs_abs])
    have hfa : Integrable fun u => f |u| :=
      (hf.comp continuous_abs).integrable_of_hasCompactSupport hcsa
    have T1 := tendsto_integral_freeHeatKernel_mul hfa (hf.comp continuous_abs).continuousAt (a := v)
    simp only [abs_of_nonneg hv] at T1
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hcs
    -- the Robin correction tends to zero
    obtain ⟨h, hdef⟩ : ∃ h, h = |lam| := ⟨_, rfl⟩
    have hh : 0 ≤ h := hdef ▸ abs_nonneg lam
    have hB : Tendsto (fun r : ℝ => C * (Real.exp (-(h ^ 2) * r) - erfc (h * Real.sqrt r)))
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun r : ℝ => C * (Real.exp (-(h ^ 2) * r) - erfc (h * Real.sqrt r)) :=
        continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
          (continuous_erfc.comp (continuous_const.mul Real.continuous_sqrt)))
      have := hc.tendsto 0
      simp only [mul_zero, Real.exp_zero, Real.sqrt_zero, erfc_zero, sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    have T3 : Tendsto (fun r => ∫ u in Ioi (0 : ℝ), robinCorr h r (u + v) * f u) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hB
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : (0 : ℝ) < r := hr
      have hint : IntegrableOn (fun u => robinCorr h r (u + v)) (Ioi 0) := by
        refine (((integrable_exp_neg_mul_sq (b := 1 / (4 * r)) (by positivity)).const_mul
          (2 * h * Real.exp (-(h ^ 2) * r))).integrableOn).mono'
          ((continuous_robinCorr h r).comp (continuous_id.add continuous_const)).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_))
        have hu' : (0 : ℝ) ≤ u := le_of_lt hu
        rw [Real.norm_eq_abs, abs_of_nonneg (robinCorr_nonneg hh r _)]
        refine (robinCorr_le hh hr' (by linarith)).trans ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have h1 : u ^ 2 ≤ (u + v) ^ 2 := by nlinarith
        have hb : 0 < 1 / (4 * r) := by positivity
        nlinarith
      calc ‖∫ u in Ioi (0 : ℝ), robinCorr h r (u + v) * f u‖
          ≤ ∫ u in Ioi (0 : ℝ), C * robinCorr h r (u + v) :=
            norm_integral_le_of_norm_le (hint.const_mul C)
              (Eventually.of_forall fun u => by
                rw [norm_mul, Real.norm_eq_abs (robinCorr _ _ _),
                  abs_of_nonneg (robinCorr_nonneg hh r _), mul_comm C]
                exact mul_le_mul_of_nonneg_left (hC u) (robinCorr_nonneg hh r _))
        _ = C * ∫ u in Ioi (0 : ℝ), robinCorr h r (u + v) := integral_const_mul _ _
        _ ≤ C * (Real.exp (-(h ^ 2) * r) - erfc (h * Real.sqrt r)) :=
            mul_le_mul_of_nonneg_left (integral_robinCorr_shift_le hh hr' hv)
              ((norm_nonneg _).trans (hC 0))
    have T := (hexp.mul T1).sub T3
    rw [one_mul, sub_zero] at T
    refine T.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (0 : ℝ) < r := hr
    rw [← integral_Ioi_freeHeatKernel_add_mul (t := r) hf hfA v, ← integral_const_mul]
    have hG := continuous_freeHeatKernel_apply r
    have hi1 : IntegrableOn (fun u => Real.exp (-(lam ^ 2) * r) *
        ((freeHeatKernel r (u - v) + freeHeatKernel r (u + v)) * f u)) (Ioi 0) :=
      ((((hG.comp (continuous_id.sub continuous_const)).add
        (hG.comp (continuous_id.add continuous_const))).mul hf).integrable_of_hasCompactSupport
          hcs.mul_left).integrableOn.const_mul _
    have hi2 : IntegrableOn (fun u => robinCorr h r (u + v) * f u) (Ioi 0) :=
      (((continuous_robinCorr h r).comp (continuous_id.add continuous_const)).mul
        hf).integrable_of_hasCompactSupport hcs.mul_left |>.integrableOn
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [apsHeatKernelAdj, hl, ↓reduceIte, robinHeatKernel_eq]
    rw [← hdef]
    ring
  · -- Dirichlet
    rcases hv.lt_or_eq with hv0 | hv0
    · have hfp : Integrable (Set.indicator (Ioi 0) f) := hfi.indicator measurableSet_Ioi
      have hc1 : ContinuousAt (Set.indicator (Ioi 0) f) v := by
        refine hf.continuousAt.congr ?_
        filter_upwards [Ioi_mem_nhds hv0] with u hu
        rw [indicator_of_mem hu]
      have hc2 : ContinuousAt (Set.indicator (Ioi 0) f) (-v) := by
        refine (continuous_const (y := (0 : ℝ))).continuousAt.congr ?_
        filter_upwards [Iio_mem_nhds (show -v < 0 by linarith)] with u hu
        rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) by
          simp only [mem_Ioi, not_lt]; exact (mem_Iio.mp hu).le)]
      have T1 := tendsto_integral_freeHeatKernel_mul hfp hc1
      have T2 := tendsto_integral_freeHeatKernel_mul hfp hc2
      rw [indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv0)] at T1
      rw [indicator_of_notMem (show -v ∉ Ioi (0 : ℝ) by
        simp only [mem_Ioi, not_lt]; linarith)] at T2
      have T := hexp.mul (T1.sub T2)
      rw [one_mul, sub_zero] at T
      refine T.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : (0 : ℝ) < r := hr
      rw [← integral_Ioi_freeHeatKernel_sub_mul (t := r) hf hfA v, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp only [apsHeatKernelAdj, hl, ↓reduceIte, dirichletHeatKernel]
      ring
    · subst hv0
      rw [hD (lt_of_not_ge hl) rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards with r
      symm
      refine (setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_).trans (integral_zero _ _)
      simp only [apsHeatKernelAdj, hl, ↓reduceIte, dirichletHeatKernel, sub_zero, add_zero, sub_self,
        mul_zero, zero_mul]

/-- Pointwise domination of the adjoint APS mode kernel by the two Gaussian images and the Robin
correction. -/
theorem abs_apsHeatKernelAdj_le_images (lam : ℝ) {r : ℝ} (hr : 0 < r) (u v : ℝ) :
    |apsHeatKernelAdj lam r u v| ≤
      freeHeatKernel r (u - v) + freeHeatKernel r (u + v) + robinCorr |lam| r (u + v) := by
  have he0 : 0 ≤ Real.exp (-(lam ^ 2) * r) := (Real.exp_pos _).le
  have he1 : Real.exp (-(lam ^ 2) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam])
  have g1 := freeHeatKernel_nonneg_apply r (u - v)
  have g2 := freeHeatKernel_nonneg_apply r (u + v)
  have c0 := robinCorr_nonneg (abs_nonneg lam) r (u + v)
  have hs : Real.exp (-(lam ^ 2) * r) * (freeHeatKernel r (u - v) + freeHeatKernel r (u + v)) ≤
      freeHeatKernel r (u - v) + freeHeatKernel r (u + v) := by
    have := mul_le_mul_of_nonneg_right he1 (add_nonneg g1 g2)
    linarith
  have hs0 : 0 ≤ Real.exp (-(lam ^ 2) * r) * (freeHeatKernel r (u - v) + freeHeatKernel r (u + v)) :=
    mul_nonneg he0 (add_nonneg g1 g2)
  unfold apsHeatKernelAdj
  split_ifs
  · rw [robinHeatKernel_eq, abs_le]
    constructor <;> linarith
  · unfold dirichletHeatKernel
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg he0 g1, mul_nonneg he0 g2]

/-- **Uniform bound for one adjoint mode**: `|∫₀^∞ k^adj_λ(r, u, v) f(u) du| ≤ 3 sup |f|`, uniformly in `λ` and
`r > 0`. -/
theorem abs_integral_apsKernelAdj_mul_le (lam : ℝ) {f : ℝ → ℝ} {C : ℝ} (hC : ∀ u, |f u| ≤ C) {v : ℝ} (hv : 0 ≤ v) {r : ℝ}
    (hr : 0 < r) : |∫ u in Ioi (0 : ℝ), apsHeatKernelAdj lam r u v * f u| ≤ 3 * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have i1 := (integrable_freeHeatKernel_sub hr v).integrableOn (s := Ioi 0)
  have i2 := (integrable_freeHeatKernel_sub hr (-v)).integrableOn (s := Ioi 0)
  have i3 := integrableOn_robinCorr_shift (abs_nonneg lam) hr hv
  have e2 : (fun u => freeHeatKernel r (u - -v)) = fun u => freeHeatKernel r (u + v) := by
    funext u; rw [sub_neg_eq_add]
  rw [e2] at i2
  have hb : IntegrableOn (fun u => C * (freeHeatKernel r (u - v) + freeHeatKernel r (u + v) +
      robinCorr |lam| r (u + v))) (Ioi 0) := ((i1.add i2).add i3).const_mul C
  calc |∫ u in Ioi (0 : ℝ), apsHeatKernelAdj lam r u v * f u|
      ≤ ∫ u in Ioi (0 : ℝ), C * (freeHeatKernel r (u - v) + freeHeatKernel r (u + v) +
          robinCorr |lam| r (u + v)) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hb (Eventually.of_forall fun u => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm C]
        exact mul_le_mul (abs_apsHeatKernelAdj_le_images lam hr u v) (hC u) (abs_nonneg _)
          (by have := freeHeatKernel_nonneg_apply r (u - v)
              have := freeHeatKernel_nonneg_apply r (u + v)
              have := robinCorr_nonneg (abs_nonneg lam) r (u + v)
              linarith)
    _ = C * ((∫ u in Ioi (0 : ℝ), freeHeatKernel r (u - v)) +
          (∫ u in Ioi (0 : ℝ), freeHeatKernel r (u + v)) +
          ∫ u in Ioi (0 : ℝ), robinCorr |lam| r (u + v)) := by
        rw [integral_const_mul, integral_add (f := fun u => freeHeatKernel r (u - v) +
          freeHeatKernel r (u + v)) (i1.add i2) i3, integral_add i1 i2]
    _ ≤ C * (1 + 1 + 1) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        have a1 := setIntegral_freeHeatKernel_sub_le hr v
        have a2 := setIntegral_freeHeatKernel_sub_le hr (-v)
        simp only [sub_neg_eq_add] at a2
        have a3 := integral_robinCorr_shift_le (abs_nonneg lam) hr hv
        have a4 := erfc_nonneg (|lam| * Real.sqrt r)
        have a5 : Real.exp (-(|lam| ^ 2) * r) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg |lam|])
        linarith
    _ = 3 * C := by ring

end SpectralEta

end IndexTheory
