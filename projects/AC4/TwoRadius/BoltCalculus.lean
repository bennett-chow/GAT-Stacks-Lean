import TwoRadius.End
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set Filter Topology
namespace TwoRadius

/-- A negative second derivative at a stationary point forces the function below
its value there somewhere immediately to the right. -/
theorem right_drop {y : ℝ → ℝ} {k : ℝ} (hc : ContinuousAt y k)
    (hd : deriv y k = 0) (hdd : deriv (deriv y) k < 0) :
    ∀ᶠ t in 𝓝[>] k, y t < y k := by
  have hh := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (differentiableAt_of_deriv_ne_zero hdd.ne).hasDerivAt).2
  have hn : ∀ᶠ t in 𝓝[>] k, deriv y t < 0 := by
    filter_upwards [hh.eventually (gt_mem_nhds hdd),self_mem_nhdsWithin] with t ht hkt
    rw [slope_def_field,hd,sub_zero] at ht
    exact lt_of_not_ge (fun h => ht.not_ge (div_nonneg h (sub_nonneg.mpr (le_of_lt hkt))))
  obtain ⟨r,hr,hint⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have dec : StrictAntiOn y (Icc k t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
    · intro j hj
      rcases hj.1.eq_or_lt with he | he
      · simpa [← he] using hc.continuousWithinAt (s := Icc k t)
      · exact (differentiableAt_of_deriv_ne_zero (hint ⟨he,hj.2.trans_lt ht.2⟩).ne).continuousAt.continuousWithinAt
    · rw [interior_Icc]; exact fun _ hj => hint ⟨hj.1,hj.2.trans ht.2⟩
  exact dec (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1

/-- A continuous function with positive tail and no negative interior local
minimum is bounded below by the smaller of zero and its initial value. -/
theorem lower_from_bolt {y : ℝ → ℝ} (hc : Continuous y) (htail : ∀ᶠ s in atTop, 0 < y s)
    (hmin : ∀ s, 0 < s → y s < 0 → ¬ IsLocalMin y s) {t : ℝ} (ht : 0 ≤ t) :
    min 0 (y 0) ≤ y t := by
  by_contra! hn
  obtain ⟨r,hr,hyr⟩ := ((eventually_gt_atTop t).and htail).exists
  obtain ⟨k,hk,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (ht.trans hr.le)) hc.continuousOn
  have hkt : y k ≤ y t := hm (show t ∈ Icc 0 r from ⟨ht,hr.le⟩)
  have hk0 : 0 < k := lt_of_le_of_ne hk.1 (by rintro rfl; linarith [min_le_right (0:ℝ) (y 0)])
  have hkr : k < r := lt_of_le_of_ne hk.2 (by rintro rfl; linarith [min_le_left (0:ℝ) (y 0)])
  exact hmin k hk0 (by linarith [min_le_left (0:ℝ) (y 0)]) (hm.isLocalMin (Icc_mem_nhds hk0 hkr))

/-- The positive-part test in divergence form. A bounded smooth cutoff keeps
the endpoint conditions on the original flux. -/
theorem upper_from_flux {y J : ℝ → ℝ} (hc : Continuous y) (hJ : ContinuousOn J (Ici 0))
    (hy : ∀ s, 0 < s → DifferentiableAt ℝ y s) (hj : ∀ s, 0 < s → DifferentiableAt ℝ J s)
    (h0 : Real.smoothTransition (y 0) * J 0 = 0)
    (hend : Tendsto J atTop (𝓝 0))
    (hsign : ∀ s, 0 < s → 0 ≤ deriv y s * J s)
    (hpos : ∀ s, 0 < s → 0 < y s → 0 < deriv J s) {t : ℝ} (ht : 0 < t) : y t ≤ 0 := by
  let K := fun s => -(Real.smoothTransition (y s)*J s)
  have hd {s : ℝ} (hs : 0 < s) : HasDerivAt K
      (-(deriv Real.smoothTransition (y s)*(deriv y s*J s)+Real.smoothTransition (y s)*deriv J s)) s := by
    have hχ := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) (y s)).hasDerivAt
    convert ((hχ.comp s (hy s hs).hasDerivAt).mul (hj s hs).hasDerivAt).neg using 1 <;> first | rfl | (simp only [Function.comp_apply]; ring)
  have zero {s : ℝ} (hs : 0 ≤ s) : K s = 0 := by
    apply zero_of_flux (F := K) ((Real.smoothTransition.continuous.comp hc).continuousOn.mul hJ).neg
      (neg_eq_zero.mpr h0) _ (fun _ ht => (hd ht).differentiableAt) _ hs
    · apply squeeze_zero_norm' _ (hend.norm.trans (by simp))
      filter_upwards with r
      simp only [K,norm_neg,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
    · intro r hr
      rw [(hd hr).deriv,neg_nonpos]
      apply add_nonneg (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (hsign r hr))
      by_cases hh : 0 < y r
      · exact mul_nonneg (Real.smoothTransition.nonneg _) (hpos r hr hh).le
      · rw [Real.smoothTransition.zero_of_nonpos (le_of_not_gt hh),zero_mul]
  by_contra! h
  have eqv : K =ᶠ[𝓝 t] fun _ => (0:ℝ) := by filter_upwards [lt_mem_nhds ht] with r hr using zero hr.le
  have hh := (hd ht).deriv
  rw [eqv.deriv_eq,deriv_const] at hh
  exact (add_pos_of_nonneg_of_pos (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (hsign t ht))
    (mul_pos (Real.smoothTransition.pos_of_pos h) (hpos t ht h))).ne' (by linarith only [hh])

end TwoRadius
