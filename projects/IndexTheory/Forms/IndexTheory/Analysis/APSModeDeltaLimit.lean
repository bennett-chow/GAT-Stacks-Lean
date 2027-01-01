import IndexTheory.Analysis.APSKernelIntertwine
import DifferentialGeometry.Analysis.Heat.Kernel.GaussianApproximation

/-!
# The delta limit of the half-line APS heat kernels

The half-line APS heat kernel tends to the delta function at the second point as time goes to
zero, against continuous compactly supported functions (vanishing at the boundary in the
Dirichlet case), with a bound uniform in the eigenvalue and the time.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace IndexTheory

namespace SpectralEta

/-! ### The one-dimensional δ-limit of the APS mode heat kernels -/

/-- The closed-form free heat kernel is the Euclidean heat kernel of the library on `ℝ`. -/
theorem freeHeatKernel_eq_heatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    freeHeatKernel t x = DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel t x := by
  unfold DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel
    DifferentialGeometry.Analysis.Parabolic.Euclidean.heatScale
    DifferentialGeometry.Analysis.Parabolic.Euclidean.baseHeat
    DifferentialGeometry.Analysis.Parabolic.Euclidean.baseHeatMass freeHeatKernel
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have hpi : Real.pi / (4 : ℝ)⁻¹ = 4 * Real.pi := by ring
  have hs : (4 * Real.pi) ^ ((1 : ℕ) / 2 : ℝ) = Real.sqrt (4 * Real.pi) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have h4 : Real.sqrt (4 * Real.pi * t) = Real.sqrt (4 * Real.pi) * Real.sqrt t :=
    Real.sqrt_mul (by positivity) t
  have hn : ‖(Real.sqrt t)⁻¹ • x‖ ^ 2 = x ^ 2 / t := by
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, inv_pow,
      Real.sq_sqrt ht.le]
    ring
  rw [h1, hpi, hs, hn, h4, pow_one]
  have hπ : 0 < Real.sqrt (4 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have he : -(4 : ℝ)⁻¹ * (x ^ 2 / t) = -x ^ 2 / (4 * t) := by ring
  rw [he]
  field_simp

/-- **Gaussian approximate identity on `ℝ`**: `∫ G_r(u - a) g(u) du → g(a)` as `r → 0⁺`. -/
theorem tendsto_integral_freeHeatKernel_mul {g : ℝ → ℝ} (hg : Integrable g) {a : ℝ}
    (hga : ContinuousAt g a) :
    Tendsto (fun r => ∫ u, freeHeatKernel r (u - a) * g u) (𝓝[>] 0) (𝓝 (g a)) := by
  have H := DifferentialGeometry.Analysis.Parabolic.Euclidean.tendsto_integral_heatKernel_smul
    (V := ℝ) (F := ℝ) hg hga
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel r (a - u) • g u =
    freeHeatKernel r (u - a) * g u
  rw [smul_eq_mul, ← freeHeatKernel_eq_heatKernel hr, freeHeatKernel_sub_comm]

/-- The cut-off Robin correction `h e^{h w} erfc(w / (2√t) + h √t)`. -/
def robinCorr (h t w : ℝ) : ℝ := h * Real.exp (h * w) * erfc (w / (2 * Real.sqrt t) + h * Real.sqrt t)

theorem robinHeatKernel_eq (lam t u v : ℝ) :
    robinHeatKernel lam t u v = Real.exp (-(lam ^ 2) * t) *
      (freeHeatKernel t (u - v) + freeHeatKernel t (u + v)) - robinCorr |lam| t (u + v) := rfl

theorem robinCorr_nonneg {h : ℝ} (hh : 0 ≤ h) (t w : ℝ) : 0 ≤ robinCorr h t w := by
  unfold robinCorr
  have := erfc_nonneg (w / (2 * Real.sqrt t) + h * Real.sqrt t)
  positivity

theorem continuous_robinCorr (h t : ℝ) : Continuous (robinCorr h t) := by
  unfold robinCorr
  exact (continuous_const.mul (by fun_prop)).mul (continuous_erfc.comp (by fun_prop))

/-- Gaussian domination of the Robin correction. -/
theorem robinCorr_le {h t w : ℝ} (hh : 0 ≤ h) (ht : 0 < t) (hw : 0 ≤ w) :
    robinCorr h t w ≤ 2 * h * Real.exp (-(h ^ 2) * t) * Real.exp (-(1 / (4 * t)) * w ^ 2) := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hg0 : 0 ≤ w / (2 * Real.sqrt t) + h * Real.sqrt t := by positivity
  have hid : Real.exp (h * w) * Real.exp (-(w / (2 * Real.sqrt t) + h * Real.sqrt t) ^ 2) =
      Real.exp (-(h ^ 2) * t) * Real.exp (-(1 / (4 * t)) * w ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    rw [hsq]
    ring
  unfold robinCorr
  calc h * Real.exp (h * w) * erfc (w / (2 * Real.sqrt t) + h * Real.sqrt t)
      ≤ h * Real.exp (h * w) * (2 * Real.exp (-(w / (2 * Real.sqrt t) + h * Real.sqrt t) ^ 2)) :=
        mul_le_mul_of_nonneg_left (erfc_le _ hg0) (by positivity)
    _ = 2 * h * (Real.exp (h * w) *
          Real.exp (-(w / (2 * Real.sqrt t) + h * Real.sqrt t) ^ 2)) := by ring
    _ = _ := by rw [hid]; ring

theorem integrableOn_robinCorr {h t : ℝ} (hh : 0 ≤ h) (ht : 0 < t) :
    IntegrableOn (robinCorr h t) (Ioi 0) := by
  refine (((integrable_exp_neg_mul_sq (b := 1 / (4 * t)) (by positivity)).const_mul
    (2 * h * Real.exp (-(h ^ 2) * t))).integrableOn).mono'
    (continuous_robinCorr h t).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_))
  have hw' : (0 : ℝ) ≤ w := le_of_lt hw
  rw [Real.norm_eq_abs, abs_of_nonneg (robinCorr_nonneg hh t w)]
  exact robinCorr_le hh ht hw'

/-- `∫₀^∞ robinCorr h t = e^{-h²t} - erfc(h√t)`. -/
theorem integral_robinCorr {h t : ℝ} (hh : 0 ≤ h) (ht : 0 < t) :
    ∫ w in Ioi (0 : ℝ), robinCorr h t w = Real.exp (-(h ^ 2) * t) - erfc (h * Real.sqrt t) := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have e := integral_comp_mul_left_Ioi (robinCorr h t) 0 (show (0 : ℝ) < 2 by norm_num)
  rw [mul_zero] at e
  have e2 : (fun x => robinCorr h t (2 * x)) = fun u =>
      h * Real.exp (2 * h * u) * erfc (u / Real.sqrt t + h * Real.sqrt t) := by
    funext u
    unfold robinCorr
    congr 3
    · ring
    · field_simp
  rw [e2, integral_robin_correction hh ht, smul_eq_mul] at e
  linarith

/-- Shifted Robin corrections have at most the full mass. -/
theorem integral_robinCorr_shift_le {h t v : ℝ} (hh : 0 ≤ h) (ht : 0 < t) (hv : 0 ≤ v) :
    ∫ u in Ioi (0 : ℝ), robinCorr h t (u + v) ≤ Real.exp (-(h ^ 2) * t) - erfc (h * Real.sqrt t) := by
  have hI := integrableOn_robinCorr hh ht
  have e1 : ∫ u in Ioi (0 : ℝ), robinCorr h t (u + v) =
      ∫ u, (Set.indicator (Ioi v) (robinCorr h t)) (u + v) := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1
    funext u
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hu, indicator_of_mem (show u + v ∈ Ioi v by
        simp only [mem_Ioi] at hu ⊢; linarith)]
    · rw [indicator_of_notMem hu, indicator_of_notMem (show u + v ∉ Ioi v by
        simp only [mem_Ioi, not_lt] at hu ⊢; linarith)]
  rw [e1, integral_add_right_eq_self (fun x => Set.indicator (Ioi v) (robinCorr h t) x) v,
    integral_indicator measurableSet_Ioi, ← integral_robinCorr hh ht]
  exact setIntegral_mono_set hI (Eventually.of_forall fun w => robinCorr_nonneg hh t w)
    (Ioi_subset_Ioi hv).eventuallyLE

end SpectralEta

namespace SpectralEta

theorem continuous_freeHeatKernel_apply (t : ℝ) : Continuous (freeHeatKernel t) := by
  unfold freeHeatKernel
  fun_prop

theorem freeHeatKernel_nonneg_apply (t x : ℝ) : 0 ≤ freeHeatKernel t x := by
  unfold freeHeatKernel
  positivity

theorem integrable_freeHeatKernel_sub {t : ℝ} (ht : 0 < t) (a : ℝ) :
    Integrable fun u => freeHeatKernel t (u - a) := by
  have hg : Integrable fun u : ℝ => Real.exp (-(1 / (4 * t)) * u ^ 2) / Real.sqrt (4 * Real.pi * t) :=
    (integrable_exp_neg_mul_sq (by positivity)).div_const _
  have e : (fun u => freeHeatKernel t (u - a)) =
      fun u => (fun w : ℝ => Real.exp (-(1 / (4 * t)) * w ^ 2) / Real.sqrt (4 * Real.pi * t)) (u - a) := by
    funext u
    unfold freeHeatKernel
    congr 2
    ring
  rw [e]
  exact hg.comp_sub_right a

theorem integral_freeHeatKernel_sub {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∫ u, freeHeatKernel t (u - a) = 1 := by
  rw [integral_sub_right_eq_self (fun u => freeHeatKernel t u) a]
  unfold freeHeatKernel
  have e : (fun x : ℝ => Real.exp (-x ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t)) =
      fun x => Real.exp (-(1 / (4 * t)) * x ^ 2) / Real.sqrt (4 * Real.pi * t) := by
    funext x
    congr 2
    ring
  rw [e, integral_div, integral_gaussian]
  have h4 : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp
  rw [h4]
  exact div_self (Real.sqrt_pos.mpr (by positivity)).ne'

theorem setIntegral_freeHeatKernel_sub_le {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∫ u in Ioi (0 : ℝ), freeHeatKernel t (u - a) ≤ 1 := by
  rw [← integral_freeHeatKernel_sub ht a]
  exact setIntegral_le_integral (integrable_freeHeatKernel_sub ht a)
    (Eventually.of_forall fun u => freeHeatKernel_nonneg_apply t _)

theorem hasCompactSupport_of_abs_gt {f : ℝ → ℝ} {A : ℝ} (hfA : ∀ u, A < |u| → f u = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_Icc (a := -A) (b := A)) fun u hu => hfA u (by
    simp only [mem_Icc, not_and_or, not_le] at hu
    rcases hu with hu | hu
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs u)
    · exact lt_of_lt_of_le hu (le_abs_self u))

/-- **Folding the Robin images**: `∫₀^∞ (G(u - v) + G(u + v)) f(u) du = ∫_ℝ G(u - v) f(|u|) du`. -/
theorem integral_Ioi_freeHeatKernel_add_mul {t : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {A : ℝ} (hfA : ∀ u, A < |u| → f u = 0) (v : ℝ) :
    ∫ u in Ioi (0 : ℝ), (freeHeatKernel t (u - v) + freeHeatKernel t (u + v)) * f u =
      ∫ u, freeHeatKernel t (u - v) * f |u| := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_abs_gt hfA
  have hcsa : HasCompactSupport fun u => f |u| :=
    hasCompactSupport_of_abs_gt (A := A) fun u hu => hfA |u| (by rwa [abs_abs])
  have hG := continuous_freeHeatKernel_apply t
  have hI : ∀ (g : ℝ → ℝ), Continuous g → HasCompactSupport g → ∀ a : ℝ,
      Integrable fun u => freeHeatKernel t (u - a) * g u := fun g hg hgc a =>
    (((hG.comp (continuous_id.sub continuous_const)).mul hg)).integrable_of_hasCompactSupport
      hgc.mul_left
  have hI' : ∀ a : ℝ, Integrable fun u => freeHeatKernel t (u + a) * f u := fun a => by
    have := hI f hf hcs (-a)
    simp only [sub_neg_eq_add] at this
    exact this
  have hIa : Integrable fun u => freeHeatKernel t (u - v) * f |u| :=
    hI (fun u => f |u|) (hf.comp continuous_abs) hcsa v
  rw [← integral_add_compl measurableSet_Ioi hIa, compl_Ioi]
  have h1 : ∫ u in Ioi (0 : ℝ), freeHeatKernel t (u - v) * f |u| =
      ∫ u in Ioi (0 : ℝ), freeHeatKernel t (u - v) * f u :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu => by
      rw [abs_of_pos (show (0 : ℝ) < u from hu)]
  have h2 : ∫ u in Iic (0 : ℝ), freeHeatKernel t (u - v) * f |u| =
      ∫ u in Ioi (0 : ℝ), freeHeatKernel t (u + v) * f u := by
    have e := integral_comp_neg_Iic 0 (fun w => freeHeatKernel t (w + v) * f w)
    rw [neg_zero] at e
    rw [← e]
    refine setIntegral_congr_fun measurableSet_Iic fun u hu => ?_
    have hu' : u ≤ 0 := hu
    rw [abs_of_nonpos hu', show -u + v = -(u - v) by ring, freeHeatKernel_neg]
  rw [h1, h2, ← integral_add (hI f hf hcs v).integrableOn (hI' v).integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  ring

/-- **Dirichlet images as two whole-line integrals** against `f₊ = 1_{u > 0} f`. -/
theorem integral_Ioi_freeHeatKernel_sub_mul {t : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {A : ℝ} (hfA : ∀ u, A < |u| → f u = 0) (v : ℝ) :
    ∫ u in Ioi (0 : ℝ), (freeHeatKernel t (u - v) - freeHeatKernel t (u + v)) * f u =
      (∫ u, freeHeatKernel t (u - v) * Set.indicator (Ioi 0) f u) -
        ∫ u, freeHeatKernel t (u - -v) * Set.indicator (Ioi 0) f u := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_abs_gt hfA
  have hG := continuous_freeHeatKernel_apply t
  have hI : ∀ a : ℝ, Integrable fun u => freeHeatKernel t (u - a) * f u := fun a =>
    (((hG.comp (continuous_id.sub continuous_const)).mul hf)).integrable_of_hasCompactSupport
      hcs.mul_left
  have hind : ∀ a : ℝ, ∫ u, freeHeatKernel t (u - a) * Set.indicator (Ioi 0) f u =
      ∫ u in Ioi (0 : ℝ), freeHeatKernel t (u - a) * f u := fun a => by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1
    funext u
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hu, indicator_of_mem hu]
    · rw [indicator_of_notMem hu, indicator_of_notMem hu, mul_zero]
  rw [hind v, hind (-v), ← integral_sub (hI v).integrableOn (hI (-v)).integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [sub_neg_eq_add, sub_mul]

/-- **The δ-limit of one APS mode kernel**: for `f` continuous, vanishing for `|u| > A`, and
`v ≥ 0` (with `f(0) = 0` when `λ ≥ 0` and `v = 0`, the Dirichlet case),
`∫₀^∞ k_λ(r, u, v) f(u) du → f(v)` as `r → 0⁺`. -/
theorem tendsto_integral_apsHeatKernel_mul (lam : ℝ) {f : ℝ → ℝ} (hf : Continuous f) {A : ℝ}
    (hfA : ∀ u, A < |u| → f u = 0) {v : ℝ} (hv : 0 ≤ v) (hD : 0 ≤ lam → v = 0 → f 0 = 0) :
    Tendsto (fun r => ∫ u in Ioi (0 : ℝ), apsHeatKernel lam r u v * f u) (𝓝[>] 0) (𝓝 (f v)) := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_abs_gt hfA
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hcs
  have hexp : Tendsto (fun r : ℝ => Real.exp (-(lam ^ 2) * r)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun r : ℝ => Real.exp (-(lam ^ 2) * r)) (𝓝 0) (𝓝 (Real.exp (-(lam ^ 2) * 0))) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0)
    rw [mul_zero, Real.exp_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  by_cases hl : 0 ≤ lam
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
      simp only [apsHeatKernel, hl, ↓reduceIte, dirichletHeatKernel]
      ring
    · subst hv0
      rw [hD hl rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards with r
      symm
      refine (setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_).trans (integral_zero _ _)
      simp only [apsHeatKernel, hl, ↓reduceIte, dirichletHeatKernel, sub_zero, add_zero, sub_self,
        mul_zero, zero_mul]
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
    simp only [apsHeatKernel, hl, ↓reduceIte, robinHeatKernel_eq]
    rw [← hdef]
    ring

end SpectralEta

namespace SpectralEta

theorem integrableOn_robinCorr_shift {h r v : ℝ} (hh : 0 ≤ h) (hr : 0 < r) (hv : 0 ≤ v) :
    IntegrableOn (fun u => robinCorr h r (u + v)) (Ioi 0) := by
  refine (((integrable_exp_neg_mul_sq (b := 1 / (4 * r)) (by positivity)).const_mul
    (2 * h * Real.exp (-(h ^ 2) * r))).integrableOn).mono'
    ((continuous_robinCorr h r).comp (continuous_id.add continuous_const)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_))
  have hu' : (0 : ℝ) ≤ u := le_of_lt hu
  rw [Real.norm_eq_abs, abs_of_nonneg (robinCorr_nonneg hh r _)]
  refine (robinCorr_le hh hr (by linarith)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h1 : u ^ 2 ≤ (u + v) ^ 2 := by nlinarith
  have hb : 0 < 1 / (4 * r) := by positivity
  nlinarith

/-- Pointwise domination of the APS mode kernel by the two Gaussian images and the Robin
correction. -/
theorem abs_apsHeatKernel_le_images (lam : ℝ) {r : ℝ} (hr : 0 < r) (u v : ℝ) :
    |apsHeatKernel lam r u v| ≤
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
  unfold apsHeatKernel
  split_ifs
  · unfold dirichletHeatKernel
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg he0 g1, mul_nonneg he0 g2]
  · rw [robinHeatKernel_eq, abs_le]
    constructor <;> linarith

/-- **Uniform bound for one mode**: `|∫₀^∞ k_λ(r, u, v) f(u) du| ≤ 3 sup |f|`, uniformly in `λ` and
`r > 0`. -/
theorem abs_integral_apsHeatKernel_mul_le (lam : ℝ) {f : ℝ → ℝ} {C : ℝ} (hC : ∀ u, |f u| ≤ C) {v : ℝ} (hv : 0 ≤ v) {r : ℝ}
    (hr : 0 < r) : |∫ u in Ioi (0 : ℝ), apsHeatKernel lam r u v * f u| ≤ 3 * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have i1 := (integrable_freeHeatKernel_sub hr v).integrableOn (s := Ioi 0)
  have i2 := (integrable_freeHeatKernel_sub hr (-v)).integrableOn (s := Ioi 0)
  have i3 := integrableOn_robinCorr_shift (abs_nonneg lam) hr hv
  have e2 : (fun u => freeHeatKernel r (u - -v)) = fun u => freeHeatKernel r (u + v) := by
    funext u; rw [sub_neg_eq_add]
  rw [e2] at i2
  have hb : IntegrableOn (fun u => C * (freeHeatKernel r (u - v) + freeHeatKernel r (u + v) +
      robinCorr |lam| r (u + v))) (Ioi 0) := ((i1.add i2).add i3).const_mul C
  calc |∫ u in Ioi (0 : ℝ), apsHeatKernel lam r u v * f u|
      ≤ ∫ u in Ioi (0 : ℝ), C * (freeHeatKernel r (u - v) + freeHeatKernel r (u + v) +
          robinCorr |lam| r (u + v)) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hb (Eventually.of_forall fun u => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm C]
        exact mul_le_mul (abs_apsHeatKernel_le_images lam hr u v) (hC u) (abs_nonneg _)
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
