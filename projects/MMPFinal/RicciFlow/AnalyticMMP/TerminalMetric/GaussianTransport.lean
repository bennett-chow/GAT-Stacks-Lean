/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianCancellation

/-!
# Uniform Gaussian profiles and exact transport

Compact sets of translation parameters admit common bounds for the actual
profile and its first derivatives. These constants depend only on the plane
profiles and translation set. No properness of later source coordinates is
needed. The exact time-transport identity retains the Gaussian drift.
-/

noncomputable section
open scoped ContDiff
namespace AnalyticMMP.TerminalMetric
/-- Continuous weights times the profile are uniformly bounded on compact time sets. -/
theorem exists_uniform_bound_weighted_gaussianPlaneProfile
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    {K : Set ℝ} (hK : IsCompact K)
    {q : ℝ × (ℝ × ℝ) → ℝ} (hq : Continuous q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, ∀ z : ℝ × ℝ,
      |q (s,z) * gaussianPlaneProfile a b s z| ≤ C := by
  let F : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    |q (p.1, (p.2.1 + p.1, p.2.2)) *
      gaussianPlaneProfile a b p.1 (p.2.1 + p.1, p.2.2)|
  have hF : Continuous F := by
    apply Continuous.abs
    exact (hq.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).add continuous_fst |>.prodMk
        (continuous_snd.comp continuous_snd)))).mul
      ((contDiff_gaussianPlaneProfile ha hb).continuous.comp
        (continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).add continuous_fst |>.prodMk
            (continuous_snd.comp continuous_snd))))
  obtain ⟨C, hC⟩ := (hK.prod (hca.prod hcb)).bddAbove_image hF.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro s hs z
  by_cases hz : a (z.1 - s) = 0 ∨ b z.2 = 0
  · rcases hz with hx | hy
    · simp only [gaussianPlaneProfile, hx, mul_zero, zero_mul, abs_zero]
      exact le_max_right _ _
    · simp only [gaussianPlaneProfile, hy, mul_zero, zero_mul, abs_zero]
      exact le_max_right _ _
  · push Not at hz
    have hmem : (s, (z.1 - s, z.2)) ∈ K ×ˢ (tsupport a ×ˢ tsupport b) :=
      ⟨hs, subset_tsupport a hz.1, subset_tsupport b hz.2⟩
    have hc := hC (Set.mem_image_of_mem F hmem)
    have hval : F (s, (z.1 - s, z.2)) =
        |q (s,z) * gaussianPlaneProfile a b s z| := by
      simp only [F, sub_add_cancel, Prod.eta]
    exact (hval ▸ hc).trans (le_max_left _ _)

/-- The actual profile has a uniform bound over any compact set of translations. -/
theorem exists_uniform_bound_gaussianPlaneProfile
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, ∀ z : ℝ × ℝ,
      |gaussianPlaneProfile a b s z| ≤ C := by
  simpa only [one_mul] using exists_uniform_bound_weighted_gaussianPlaneProfile
    ha hb hca hcb hK (continuous_const (y := (1 : ℝ)))
end AnalyticMMP.TerminalMetric

noncomputable section
open scoped ContDiff
namespace AnalyticMMP.TerminalMetric
open GaussianCalculus

/-- The time derivative differentiates the translated longitudinal profile with a minus sign. -/
theorem deriv_time_gaussianPlaneProfile
    {a b : ℝ → ℝ} (ha : Differentiable ℝ a) (s : ℝ) (z : ℝ × ℝ) :
    deriv (fun t => gaussianPlaneProfile a b t z) s =
      -gaussianPlaneProfile (deriv a) b s z := by
  have hd := ((ha (z.1 - s)).hasDerivAt.comp s
    (HasDerivAt.const_sub z.1 (hasDerivAt_id s)))
  have h := (((HasDerivAt.const_mul (4 * Real.pi) hd).mul_const (b z.2)).mul_const
    (Real.exp ((z.1 ^ 2 + z.2 ^ 2) / 4))).deriv
  simpa only [gaussianPlaneProfile, Function.comp_apply, mul_neg_one,
    mul_neg, neg_mul, mul_one] using h

/-- The actual longitudinal derivative includes its Gaussian score. -/
theorem deriv_x_gaussianPlaneProfile
    {a b : ℝ → ℝ} (ha : Differentiable ℝ a) (s : ℝ) (z : ℝ × ℝ) :
    deriv (fun x => gaussianPlaneProfile a b s (x, z.2)) z.1 =
      gaussianPlaneProfile (deriv a) b s z + z.1 / 2 * gaussianPlaneProfile a b s z := by
  have h := driftDerivative_x_gaussianPlaneProfile (b := b) ha s z.1 z.2
  unfold driftDerivative at h
  linarith

/-- The actual transverse derivative includes its Gaussian score. -/
theorem deriv_y_gaussianPlaneProfile
    {a b : ℝ → ℝ} (hb : Differentiable ℝ b) (s : ℝ) (z : ℝ × ℝ) :
    deriv (fun y => gaussianPlaneProfile a b s (z.1, y)) z.2 =
      gaussianPlaneProfile a (deriv b) s z + z.2 / 2 * gaussianPlaneProfile a b s z := by
  have h := driftDerivative_y_gaussianPlaneProfile (a := a) hb s z.1 z.2
  unfold driftDerivative at h
  linarith

/-- The explicit profile solves the exact Gaussian transport identity. -/
theorem time_transport_gaussianPlaneProfile
    {a b : ℝ → ℝ} (ha : Differentiable ℝ a) (s : ℝ) (z : ℝ × ℝ) :
    deriv (fun t => gaussianPlaneProfile a b t z) s +
      deriv (fun x => gaussianPlaneProfile a b s (x, z.2)) z.1 -
        z.1 / 2 * gaussianPlaneProfile a b s z = 0 := by
  rw [deriv_time_gaussianPlaneProfile ha, deriv_x_gaussianPlaneProfile ha]
  ring
end AnalyticMMP.TerminalMetric

noncomputable section
open scoped ContDiff
namespace AnalyticMMP.TerminalMetric

/-- A common uniform bound controls the profile and all three first derivatives. -/
theorem exists_uniform_bound_gaussianPlaneProfile_firstDerivatives
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, ∀ z : ℝ × ℝ,
      |gaussianPlaneProfile a b s z| ≤ C ∧
      |deriv (fun u => gaussianPlaneProfile a b s (u,z.2)) z.1| ≤ C ∧
      |deriv (fun u => gaussianPlaneProfile a b s (z.1,u)) z.2| ≤ C ∧
      |deriv (fun t => gaussianPlaneProfile a b t z) s| ≤ C := by
  obtain ⟨W, hW, hw⟩ := exists_uniform_bound_gaussianPlaneProfile ha hb hca hcb hK
  obtain ⟨A, hA, hwa⟩ := exists_uniform_bound_gaussianPlaneProfile
    (contDiff_infty_iff_deriv.mp ha).2 hb hca.deriv hcb hK
  obtain ⟨B, hB, hwb⟩ := exists_uniform_bound_gaussianPlaneProfile
    ha (contDiff_infty_iff_deriv.mp hb).2 hca hcb.deriv hK
  obtain ⟨U, hU, hwu⟩ := exists_uniform_bound_weighted_gaussianPlaneProfile
    ha hb hca hcb hK
    (show Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.1 / 2) by fun_prop)
  obtain ⟨V, hV, hwv⟩ := exists_uniform_bound_weighted_gaussianPlaneProfile
    ha hb hca hcb hK
    (show Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.2 / 2) by fun_prop)
  refine ⟨W+A+B+U+V, by positivity, ?_⟩
  intro s hs z
  refine ⟨by linarith [hw s hs z], ?_, ?_, ?_⟩
  · rw [deriv_x_gaussianPlaneProfile (ha.differentiable (by simp))]
    have h := abs_add_le (gaussianPlaneProfile (deriv a) b s z)
      (z.1 / 2 * gaussianPlaneProfile a b s z)
    linarith [hwa s hs z, hwu s hs z]
  · rw [deriv_y_gaussianPlaneProfile (hb.differentiable (by simp))]
    have h := abs_add_le (gaussianPlaneProfile a (deriv b) s z)
      (z.2 / 2 * gaussianPlaneProfile a b s z)
    linarith [hwb s hs z, hwv s hs z]
  · rw [deriv_time_gaussianPlaneProfile (ha.differentiable (by simp)), abs_neg]
    linarith [hwa s hs z]
end AnalyticMMP.TerminalMetric

noncomputable section
open scoped ContDiff
namespace AnalyticMMP.TerminalMetric
/-- The actual longitudinal derivative is jointly smooth. -/
theorem contDiff_gaussianPlaneProfile_dx
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
      deriv (fun u => gaussianPlaneProfile a b p.1 (u,p.2.2)) p.2.1) := by
  simp_rw [deriv_x_gaussianPlaneProfile (ha.differentiable (by simp))]
  exact (contDiff_gaussianPlaneProfile (contDiff_infty_iff_deriv.mp ha).2 hb).add
    ((contDiff_fst.comp contDiff_snd |>.div_const 2).mul (contDiff_gaussianPlaneProfile ha hb))
/-- The actual transverse derivative is jointly smooth. -/
theorem contDiff_gaussianPlaneProfile_dy
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
      deriv (fun u => gaussianPlaneProfile a b p.1 (p.2.1,u)) p.2.2) := by
  simp_rw [deriv_y_gaussianPlaneProfile (hb.differentiable (by simp))]
  exact (contDiff_gaussianPlaneProfile ha (contDiff_infty_iff_deriv.mp hb).2).add
    ((contDiff_snd.comp contDiff_snd |>.div_const 2).mul (contDiff_gaussianPlaneProfile ha hb))
end AnalyticMMP.TerminalMetric

