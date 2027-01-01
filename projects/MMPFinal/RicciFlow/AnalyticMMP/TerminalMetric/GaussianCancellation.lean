/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.GaussianScore
import RicciFlow.Analysis.Integration.TranslatedProfile
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianProfile
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Longitudinal cancellation and the sharp Gaussian profile budget

The actual Gaussian drift derivatives are computed, then integrated in the
longitudinal parameter before absolute values are taken. The resulting bound
has a fixed longitudinal boundary cost and an L/R^2 transverse cost.
The final theorem includes integrability, excluding a totalized-integral loophole.
It does not transfer the bound to a singular-flow terminal tensor.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace AnalyticMMP.TerminalMetric
open GaussianCalculus

/-- The longitudinal drift differentiates only the longitudinal unweighted profile. -/
theorem driftDerivative_x_gaussianPlaneProfile
    {a b : ℝ → ℝ} (ha : Differentiable ℝ a) (s x y : ℝ) :
    driftDerivative (fun u => gaussianPlaneProfile a b s (u, y)) x =
      gaussianPlaneProfile (deriv a) b s (x, y) := by
  let c := (4 * Real.pi) * b y * Real.exp (y ^ 2 / 4)
  have heq : (fun u => gaussianPlaneProfile a b s (u, y)) =
      (fun u => Real.exp (u ^ 2 / 4) * (c * a (u - s))) := by
    funext u
    simp only [gaussianPlaneProfile, c, add_div, Real.exp_add]
    ring
  have hd : DifferentiableAt ℝ (fun u => a (u - s)) x := by fun_prop
  rw [heq, driftDerivative_exp_mul (hd.const_mul c), deriv_const_mul c hd,
    deriv_comp_sub_const]
  simp only [gaussianPlaneProfile, c, add_div, Real.exp_add]
  ring

/-- The transverse drift differentiates only the transverse unweighted profile. -/
theorem driftDerivative_y_gaussianPlaneProfile
    {a b : ℝ → ℝ} (hb : Differentiable ℝ b) (s x y : ℝ) :
    driftDerivative (fun u => gaussianPlaneProfile a b s (x, u)) y =
      gaussianPlaneProfile a (deriv b) s (x, y) := by
  let c := (4 * Real.pi) * a (x - s) * Real.exp (x ^ 2 / 4)
  have heq : (fun u => gaussianPlaneProfile a b s (x, u)) =
      (fun u => Real.exp (u ^ 2 / 4) * (c * b u)) := by
    funext u
    simp only [gaussianPlaneProfile, c, add_div, Real.exp_add]
    ring
  rw [heq, driftDerivative_exp_mul ((hb y).const_mul c), deriv_const_mul c (hb y)]
  simp only [gaussianPlaneProfile, c, add_div, Real.exp_add]
  ring

/-- The squared longitudinal drift corresponds to the second unweighted derivative. -/
theorem driftDerivative_x_twice_gaussianPlaneProfile
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (s x y : ℝ) :
    driftDerivative (driftDerivative (fun u => gaussianPlaneProfile a b s (u, y))) x =
      gaussianPlaneProfile (deriv (deriv a)) b s (x, y) := by
  have heq : driftDerivative (fun u => gaussianPlaneProfile a b s (u, y)) =
      fun u => gaussianPlaneProfile (deriv a) b s (u, y) := by
    funext u
    exact driftDerivative_x_gaussianPlaneProfile (ha.differentiable (by simp)) s u y
  rw [heq]
  exact driftDerivative_x_gaussianPlaneProfile
    ((contDiff_infty_iff_deriv.mp ha).2.differentiable (by simp)) s x y

/-- The squared transverse drift corresponds to the second unweighted derivative. -/
theorem driftDerivative_y_twice_gaussianPlaneProfile
    {a b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (s x y : ℝ) :
    driftDerivative (driftDerivative (fun u => gaussianPlaneProfile a b s (x, u))) y =
      gaussianPlaneProfile a (deriv (deriv b)) s (x, y) := by
  have heq : driftDerivative (fun u => gaussianPlaneProfile a b s (x, u)) =
      fun u => gaussianPlaneProfile a (deriv b) s (x, u) := by
    funext u
    exact driftDerivative_y_gaussianPlaneProfile (hb.differentiable (by simp)) s x u
  rw [heq]
  exact driftDerivative_y_gaussianPlaneProfile
    ((contDiff_infty_iff_deriv.mp hb).2.differentiable (by simp)) s x y

end AnalyticMMP.TerminalMetric

noncomputable section
namespace AnalyticMMP.TerminalMetric
open GaussianCalculus

/-- The actual squared drift sum becomes the ordinary product second derivatives. -/
theorem planeSecondSum_gaussianPlaneProfile_mul_density
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (s : ℝ) (z : ℝ × ℝ) :
    planeSecondSum (gaussianPlaneProfile a b s) z * gaussianPlaneDensity z =
      deriv (deriv a) (z.1 - s) * b z.2 + a (z.1 - s) * deriv (deriv b) z.2 := by
  rw [planeSecondSum, driftDerivative_x_twice_gaussianPlaneProfile ha,
    driftDerivative_y_twice_gaussianPlaneProfile hb, add_mul,
    gaussianPlaneProfile_mul_density, gaussianPlaneProfile_mul_density]

/-- Integrating first exposes longitudinal boundary terms and the transverse remainder. -/
theorem integrated_planeSecondSum_mul_density
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (L : ℝ) (z : ℝ × ℝ) :
    (∫ s in (0 : ℝ)..L, planeSecondSum (gaussianPlaneProfile a b s) z) *
        gaussianPlaneDensity z =
      (deriv a z.1 - deriv a (z.1 - L)) * b z.2 +
        (∫ s in (0 : ℝ)..L, a (z.1 - s)) * deriv (deriv b) z.2 := by
  rw [← intervalIntegral.integral_mul_const]
  simp_rw [planeSecondSum_gaussianPlaneProfile_mul_density ha hb]
  have ha'' : Continuous (deriv (deriv a)) :=
    (contDiff_infty_iff_deriv.mp ha).2.continuous_deriv (by simp)
  have hi : IntervalIntegrable (fun s => deriv (deriv a) (z.1 - s) * b z.2)
      volume 0 L :=
    ((ha''.comp (continuous_const.sub continuous_id)).mul continuous_const).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun s => a (z.1 - s) * deriv (deriv b) z.2)
      volume 0 L :=
    ((ha.continuous.comp (continuous_const.sub continuous_id)).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_translated_secondDerivative ha]
end AnalyticMMP.TerminalMetric
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace AnalyticMMP.TerminalMetric
open GaussianCalculus

/-- The integrated Gaussian drift defect has the boundary-plus-transverse
nonnegative integral bound. -/
theorem lintegral_abs_integrated_planeSecondSum_le
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ y, 0 ≤ b y)
    (ha1 : (∫⁻ x, ENNReal.ofReal (a x)) = 1)
    (hb1 : (∫⁻ y, ENNReal.ofReal (b y)) = 1) {L : ℝ} (hL : 0 ≤ L) :
    (∫⁻ z, ENNReal.ofReal |∫ s in (0 : ℝ)..L,
        planeSecondSum (gaussianPlaneProfile a b s) z|
      ∂volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z))) ≤
      2 * (∫⁻ x, ENNReal.ofReal |deriv a x|) +
        ENNReal.ofReal L * ∫⁻ y, ENNReal.ofReal |deriv (deriv b) y| := by
  let H : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..L, a (x - s)
  have hHn (x : ℝ) : 0 ≤ H x :=
    intervalIntegral.integral_nonneg hL (fun s _ => han (x - s))
  have hHc : Continuous H :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x s => a (x - s)) (ha.continuous.comp (continuous_fst.sub continuous_snd))
      (continuous_const (y := L))
  have hHm : (∫⁻ x, ENNReal.ofReal (H x)) = ENNReal.ofReal L := by
    rw [lintegral_integrated_translate ha.continuous han hL, ha1, mul_one]
  have hfa : Measurable (fun x => ENNReal.ofReal |deriv a x|) := by
    simpa only [Real.norm_eq_abs] using
      (ha.continuous_deriv (by simp)).measurable.norm.ennreal_ofReal
  have hfb : Measurable (fun y => ENNReal.ofReal |deriv (deriv b) y|) := by
    simpa only [Real.norm_eq_abs] using
      ((contDiff_infty_iff_deriv.mp hb).2.continuous_deriv (by simp)).measurable.norm.ennreal_ofReal
  have hfshift : Measurable (fun x => ENNReal.ofReal |deriv a (x - L)|) :=
    hfa.comp (measurable_id.sub measurable_const)
  have hg : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z)) := by
    unfold gaussianPlaneDensity
    fun_prop
  let U : ℝ × ℝ → ENNReal := fun z =>
    (ENNReal.ofReal |deriv a z.1| + ENNReal.ofReal |deriv a (z.1 - L)|) *
      ENNReal.ofReal (b z.2) + ENNReal.ofReal (H z.1) *
        ENNReal.ofReal |deriv (deriv b) z.2|
  have hpoint (z : ℝ × ℝ) :
      ENNReal.ofReal (gaussianPlaneDensity z) *
        ENNReal.ofReal |∫ s in (0 : ℝ)..L,
          planeSecondSum (gaussianPlaneProfile a b s) z| ≤ U z := by
    rw [← ENNReal.ofReal_mul (gaussianPlaneDensity_pos z).le]
    have hfactor : gaussianPlaneDensity z *
        |∫ s in (0 : ℝ)..L, planeSecondSum (gaussianPlaneProfile a b s) z| =
        |(deriv a z.1 - deriv a (z.1 - L)) * b z.2 + H z.1 * deriv (deriv b) z.2| := by
      rw [← integrated_planeSecondSum_mul_density ha hb L z, abs_mul,
        abs_of_pos (gaussianPlaneDensity_pos z), mul_comm]
    rw [hfactor]
    have hd : |deriv a z.1 - deriv a (z.1 - L)| ≤
        |deriv a z.1| + |deriv a (z.1 - L)| := by
      simpa using abs_sub_le (deriv a z.1) 0 (deriv a (z.1 - L))
    have hp : |(deriv a z.1 - deriv a (z.1 - L)) * b z.2 +
        H z.1 * deriv (deriv b) z.2| ≤
        (|deriv a z.1| + |deriv a (z.1 - L)|) * b z.2 +
          H z.1 * |deriv (deriv b) z.2| := by
      calc
        _ ≤ |(deriv a z.1 - deriv a (z.1 - L)) * b z.2| +
            |H z.1 * deriv (deriv b) z.2| := abs_add_le _ _
        _ = |deriv a z.1 - deriv a (z.1 - L)| * b z.2 +
            H z.1 * |deriv (deriv b) z.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hbn _), abs_of_nonneg (hHn _)]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hd (hbn _)) le_rfl
    have h := ENNReal.ofReal_le_ofReal hp
    simpa only [U, ENNReal.ofReal_add
      (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hbn _))
      (mul_nonneg (hHn _) (abs_nonneg _)),
      ENNReal.ofReal_mul (add_nonneg (abs_nonneg _) (abs_nonneg _)),
      ENNReal.ofReal_mul (hHn _),
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] using h
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (gaussianPlaneDensity z) *
        ENNReal.ofReal |∫ s in (0 : ℝ)..L,
          planeSecondSum (gaussianPlaneProfile a b s) z| :=
      lintegral_withDensity_le_lintegral_mul _ hg _
    _ ≤ ∫⁻ z, U z := lintegral_mono hpoint
    _ = _ := by
      have hfirst : Measurable (fun z : ℝ × ℝ =>
          (ENNReal.ofReal |deriv a z.1| + ENNReal.ofReal |deriv a (z.1 - L)|) *
            ENNReal.ofReal (b z.2)) :=
        ((hfa.add hfshift).comp measurable_fst).mul
          (hb.continuous.measurable.ennreal_ofReal.comp measurable_snd)
      have hsum : Measurable (fun x =>
          ENNReal.ofReal |deriv a x| + ENNReal.ofReal |deriv a (x - L)|) :=
        hfa.add hfshift
      dsimp only [U]
      rw [lintegral_add_left hfirst, Measure.volume_eq_prod,
        lintegral_prod_mul hsum.aemeasurable
          hb.continuous.measurable.ennreal_ofReal.aemeasurable,
        lintegral_prod_mul hHc.measurable.ennreal_ofReal.aemeasurable hfb.aemeasurable,
        hb1, mul_one, hHm, lintegral_add_left hfa,
        lintegral_sub_right_eq_self (fun x => ENNReal.ofReal |deriv a x|) L]
      rw [two_mul]
end AnalyticMMP.TerminalMetric
noncomputable section
namespace AnalyticMMP.TerminalMetric
open GaussianCalculus

/-- The integrated drift defect is continuous in the plane coordinates. -/
theorem continuous_integrated_planeSecondSum
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (L : ℝ) :
    Continuous (fun z : ℝ × ℝ =>
      ∫ s in (0 : ℝ)..L, planeSecondSum (gaussianPlaneProfile a b s) z) := by
  have ha' := (contDiff_infty_iff_deriv.mp ha).2
  have ha'' := (contDiff_infty_iff_deriv.mp ha').2
  have hb' := (contDiff_infty_iff_deriv.mp hb).2
  have hb'' := (contDiff_infty_iff_deriv.mp hb').2
  have hj : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      planeSecondSum (gaussianPlaneProfile a b p.2) p.1) := by
    have heq : (fun p : (ℝ × ℝ) × ℝ =>
        planeSecondSum (gaussianPlaneProfile a b p.2) p.1) =
        fun p => gaussianPlaneProfile (deriv (deriv a)) b p.2 p.1 +
          gaussianPlaneProfile a (deriv (deriv b)) p.2 p.1 := by
      funext p
      rw [planeSecondSum, driftDerivative_x_twice_gaussianPlaneProfile ha,
        driftDerivative_y_twice_gaussianPlaneProfile hb]
    rw [heq]
    exact ((contDiff_gaussianPlaneProfile ha'' hb).continuous.comp continuous_swap).add
      ((contDiff_gaussianPlaneProfile ha hb'').continuous.comp continuous_swap)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z s => planeSecondSum (gaussianPlaneProfile a b s) z) hj
    (continuous_const (y := L))
end AnalyticMMP.TerminalMetric
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace AnalyticMMP.TerminalMetric
open GaussianCalculus

/-- The actual Gaussian profile defect is integrable with the sharp
longitudinal/transverse bound. -/
theorem gaussian_profile_cancellation
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ y, 0 ≤ b y)
    (ha1 : (∫ x, a x) = 1) (hb1 : (∫ y, b y) = 1)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R) :
    let μ := volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z))
    let F := fun z => ∫ s in (0 : ℝ)..L,
      planeSecondSum (gaussianPlaneProfile a (rescaledDensity b R) s) z
    Integrable F μ ∧
      (∫ z, |F z| ∂μ) ≤
        2 * (∫ x, |deriv a x|) + L / R ^ 2 * ∫ y, |deriv (deriv b) y| := by
  let μ := volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z))
  let bR := rescaledDensity b R
  let F := fun z => ∫ s in (0 : ℝ)..L, planeSecondSum (gaussianPlaneProfile a bR s) z
  have hbR : ContDiff ℝ ∞ bR := contDiff_rescaledDensity hb R
  have hcbR : HasCompactSupport bR := hasCompactSupport_rescaledDensity hcb hR
  have hbRn : ∀ y, 0 ≤ bR y := rescaledDensity_nonneg hbn hR.le
  have hbR1 : (∫ y, bR y) = 1 := (integral_rescaledDensity b hR).trans hb1
  have hai : Integrable a := ha.continuous.integrable_of_hasCompactSupport hca
  have hbRi : Integrable bR := hbR.continuous.integrable_of_hasCompactSupport hcbR
  have ha1' : (∫⁻ x, ENNReal.ofReal (a x)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hai (Filter.Eventually.of_forall han),
      ha1, ENNReal.ofReal_one]
  have hbR1' : (∫⁻ y, ENNReal.ofReal (bR y)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hbRi (Filter.Eventually.of_forall hbRn),
      hbR1, ENNReal.ofReal_one]
  have hia : Integrable (fun x => |deriv a x|) := by
    simpa only [Real.norm_eq_abs] using
      ((ha.continuous_deriv (by simp)).integrable_of_hasCompactSupport hca.deriv).norm
  have hib : Integrable (fun y => |deriv (deriv bR) y|) := by
    simpa only [Real.norm_eq_abs] using
      (((contDiff_infty_iff_deriv.mp hbR).2.continuous_deriv
        (by simp)).integrable_of_hasCompactSupport
        hcbR.deriv.deriv).norm
  let B := 2 * (∫ x, |deriv a x|) + L * ∫ y, |deriv (deriv bR) y|
  have hBn : 0 ≤ B :=
    add_nonneg (mul_nonneg (by norm_num) (integral_nonneg (fun x => abs_nonneg _)))
      (mul_nonneg hL (integral_nonneg (fun y => abs_nonneg _)))
  have hbound := lintegral_abs_integrated_planeSecondSum_le ha hbR han hbRn ha1' hbR1' hL
  have hbound' : (∫⁻ z, ENNReal.ofReal |F z| ∂μ) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal hia
        (Filter.Eventually.of_forall (fun x => abs_nonneg _)),
      ← ofReal_integral_eq_lintegral_ofReal hib
        (Filter.Eventually.of_forall (fun y => abs_nonneg _))] at hbound
    have hna : 0 ≤ ∫ x, |deriv a x| := integral_nonneg (fun x => abs_nonneg _)
    have hnb : 0 ≤ ∫ y, |deriv (deriv bR) y| := integral_nonneg (fun y => abs_nonneg _)
    dsimp only [B]
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hna)
      (mul_nonneg hL hnb), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul hL, ENNReal.ofReal_ofNat]
    exact hbound
  have hFc : Continuous F := continuous_integrated_planeSecondSum ha hbR L
  have hFi : Integrable F μ := by
    refine ⟨hFc.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs] using hbound'.trans_lt ENNReal.ofReal_lt_top
  have hreal : (∫ z, |F z| ∂μ) ≤ B := by
    have hm : AEStronglyMeasurable (fun z => |F z|) μ := by
      simpa only [Real.norm_eq_abs] using hFc.norm.measurable.aestronglyMeasurable
    have heq := integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun z => abs_nonneg (F z))) hm
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound'
    rw [← heq, ENNReal.toReal_ofReal hBn] at h
    exact h
  refine ⟨hFi, hreal.trans_eq ?_⟩
  dsimp only [B, bR]
  rw [integral_abs_secondDerivative_rescaledDensity hb hR]
  ring
end AnalyticMMP.TerminalMetric

