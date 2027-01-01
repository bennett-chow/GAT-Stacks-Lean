/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.HomogeneousMeasure
import HarmonicMaps.MeasureTheory.RadialBallApproximation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial scaling from a local directional virial identity

The total measure satisfies a local Euler identity; the
separate directional measure satisfies a radial-test virial identity. These
identities force centered radial-test and open-ball scaling, without asserting
homogeneity on arbitrary directional tests. The open-ball endpoint at the
source radius is included; its boundary sphere remains uncontrolled.
-/

open MeasureTheory Filter Set Metric
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MeasureTheory

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasureOnCompacts μ]
  {α R : ℝ} {v : EuclideanSpace ℝ (Fin d)}

/-- A local Euler identity for the total measure and the directional virial
identity imply dilation scaling of centered radial tests for the directional
measure. The entire test dilation path remains in the source ball. -/
theorem integral_radial_profile_comp_smul_eq_of_local_virial
    (hR : 0 < R)
    (hgen : ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball 0 R →
      (∫ x, α * ψ x + fderiv ℝ ψ x x ∂μ) = 0)
    (hvir : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport (fun x : E => φ (‖x‖ ^ 2)) →
      tsupport (fun x : E => φ (‖x‖ ^ 2)) ⊆ ball 0 R →
      2 * (∫ x, φ (‖x‖ ^ 2) ∂ν) =
        ∫ x, φ (‖x‖ ^ 2) * ‖v‖ ^ 2 + inner ℝ x v *
          fderiv ℝ (fun y : E => φ (‖y‖ ^ 2)) x v ∂μ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport (fun x : E => φ (‖x‖ ^ 2)))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hφs : tsupport (fun x : E => φ (‖x‖ ^ 2)) ⊆ ball 0 (r * R)) :
    (∫ x, φ (‖r • x‖ ^ 2) ∂ν) =
      r ^ (-α) * ∫ x, φ (‖x‖ ^ 2) ∂ν := by
  let η (x : E) := φ (‖x‖ ^ 2)
  let φr (t : ℝ) := φ (r ^ 2 * t)
  let ηr (x : E) := φr (‖x‖ ^ 2)
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := hφ.comp (contDiff_norm_sq ℝ)
  have hφr : ContDiff ℝ (⊤ : ℕ∞) φr := by dsimp only [φr]; fun_prop
  have hηr_eq : ηr = fun x => η (r • x) := by
    funext x
    simp only [ηr, φr, η, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hηrc : HasCompactSupport ηr := by
    rw [hηr_eq]
    exact hφc.comp_homeomorph (Homeomorph.smulOfNeZero r hr.ne')
  have hηrs : tsupport ηr ⊆ ball 0 R := by
    have hpre : tsupport ηr ⊆ (fun x : E => r • x) ⁻¹' tsupport η := by
      apply closure_minimal _ ((isClosed_tsupport η).preimage (by fun_prop))
      intro x hx
      apply subset_closure
      change η (r • x) ≠ 0
      change ηr x ≠ 0 at hx
      simpa only [hηr_eq] using hx
    intro x hx
    have hh := hφs (hpre hx)
    have hn : r * ‖x‖ < r * R := by
      simpa only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr] using hh
    simpa only [mem_ball, dist_zero_right] using
      (mul_lt_mul_iff_right₀ hr).mp hn
  have hηs : tsupport η ⊆ ball 0 R :=
    hφs.trans (ball_subset_ball (by nlinarith))
  let χ (x : E) := η x * ‖v‖ ^ 2 + inner ℝ x v * fderiv ℝ η x v
  have hχ : Continuous χ :=
    (hη.continuous.mul continuous_const).add
      ((continuous_id.inner continuous_const).mul
        ((hη.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hχs : tsupport χ ⊆ tsupport η := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    exact hx (by simp only [χ, image_eq_zero_of_notMem_tsupport hn,
      fderiv_of_notMem_tsupport ℝ hn, zero_apply, zero_mul, mul_zero, add_zero])
  have hχc : HasCompactSupport χ :=
    hφc.of_isClosed_subset isClosed_closure hχs
  have hscale := integral_comp_smul_eq_of_local_dilation_generator_eq_zero
    hR hgen hχ hχc hr hr1 (hχs.trans hφs)
  have hD (x : E) : fderiv ℝ ηr x v = r * fderiv ℝ η (r • x) v := by
    rw [hηr_eq]
    simp only [fderiv_comp_smul, smul_apply, smul_eq_mul]
  have hbr : 2 * (∫ x, ηr x ∂ν) = ∫ x, χ (r • x) ∂μ := by
    calc
      _ = ∫ x, ηr x * ‖v‖ ^ 2 + inner ℝ x v * fderiv ℝ ηr x v ∂μ :=
        hvir φr hφr hηrc hηrs
      _ = _ := by
        congr 1
        funext x
        rw [hD]
        simp only [hηr_eq, χ, real_inner_smul_left]
        ring
  have hb : 2 * (∫ x, η x ∂ν) = ∫ x, χ x ∂μ := hvir φ hφ hφc hηs
  have heq : 2 * (∫ x, ηr x ∂ν) = r ^ (-α) * (2 * ∫ x, η x ∂ν) := by
    rw [hbr, hscale, hb]
  have hc : (∫ x, ηr x ∂ν) = r ^ (-α) * ∫ x, η x ∂ν := by
    linarith only [heq]
  simpa only [hηr_eq, η] using hc

private theorem tendsto_integral_scaled_radial_approximation
    [IsFiniteMeasureOnCompacts ν] {s t r : ℝ} (hr : 0 < r) (hrt : r * t = s)
    {φ : ℕ → ℝ → ℝ}
    (hc : ∀ j, Continuous (fun x : E => φ j (‖x‖ ^ 2)))
    (hcs : ∀ j, tsupport (fun x : E => φ j (‖x‖ ^ 2)) ⊆ ball 0 s)
    (hb : ∀ j (x : E), 0 ≤ φ j (‖x‖ ^ 2) ∧ φ j (‖x‖ ^ 2) ≤ 1)
    (hlim : ∀ x : E, Tendsto (fun j => φ j (‖x‖ ^ 2)) atTop
      (𝓝 ((ball (0 : E) s).indicator (fun _ => (1 : ℝ)) x))) :
    Tendsto (fun j => ∫ x, φ j (‖r • x‖ ^ 2) ∂ν) atTop
      (𝓝 (ν.real (ball 0 t))) := by
  have hmem (x : E) : r • x ∈ ball (0 : E) s ↔ x ∈ ball (0 : E) t := by
    simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [← hrt, mul_lt_mul_iff_right₀ hr]
  have hind (x : E) :
      (ball (0 : E) s).indicator (fun _ => (1 : ℝ)) (r • x) =
        (ball (0 : E) t).indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ ball (0 : E) t
    · rw [indicator_of_mem hx, indicator_of_mem ((hmem x).mpr hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun hh => hx ((hmem x).mp hh))]
  have hbound : Integrable ((closedBall (0 : E) t).indicator (fun _ => (1 : ℝ))) ν := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (isCompact_closedBall (0 : E) t).measure_ne_top
  have hsmul : Continuous (fun x : E => r • x) := continuous_const_smul r
  have hscaled (j : ℕ) : Continuous (fun x : E => φ j (‖r • x‖ ^ 2)) :=
    (hc j).comp hsmul
  have hbig := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun j (x : E) => φ j (‖r • x‖ ^ 2))
    (f := (ball (0 : E) t).indicator (fun _ => (1 : ℝ)))
    ((closedBall (0 : E) t).indicator (fun _ => (1 : ℝ)))
    (fun j => (hscaled j).aestronglyMeasurable)
    hbound
    (fun j => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb j (r • x)).1]
      by_cases hx : x ∈ closedBall (0 : E) t
      · rw [indicator_of_mem hx]
        exact (hb j (r • x)).2
      · rw [indicator_of_notMem hx]
        have hn : r • x ∉ tsupport (fun y : E => φ j (‖y‖ ^ 2)) := by
          intro hh
          exact hx (ball_subset_closedBall ((hmem x).mp (hcs j hh)))
        exact le_of_eq (image_eq_zero_of_notMem_tsupport
          (f := fun y : E => φ j (‖y‖ ^ 2)) hn))
    (Eventually.of_forall fun x => by simpa only [hind x] using hlim (r • x))
  have hbig' : Tendsto (fun j => ∫ x, φ j (‖r • x‖ ^ 2) ∂ν) atTop
      (𝓝 (ν.real (ball 0 t))) := by
    simpa only [integral_indicator measurableSet_ball, integral_const, smul_eq_mul,
      mul_one, measureReal_restrict_apply_univ] using hbig
  exact hbig'

/-- Local radial virial and total Euler identities give the exact power law for
centered open-ball masses, including the source-radius open ball. This does not
assert nullity of the source-radius sphere or control exterior mass. -/
theorem measureReal_ball_eq_mul_rpow_of_local_virial
    [IsFiniteMeasureOnCompacts ν]
    (hgen : ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball 0 R →
      (∫ x, α * ψ x + fderiv ℝ ψ x x ∂μ) = 0)
    (hvir : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport (fun x : E => φ (‖x‖ ^ 2)) →
      tsupport (fun x : E => φ (‖x‖ ^ 2)) ⊆ ball 0 R →
      2 * (∫ x, φ (‖x‖ ^ 2) ∂ν) =
        ∫ x, φ (‖x‖ ^ 2) * ‖v‖ ^ 2 + inner ℝ x v *
          fderiv ℝ (fun y : E => φ (‖y‖ ^ 2)) x v ∂μ)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htR : t ≤ R) :
    ν.real (ball 0 s) = (s / t) ^ α * ν.real (ball 0 t) := by
  have ht : 0 < t := hs.trans_le hst
  have hR : 0 < R := ht.trans_le htR
  let r := s / t
  have hr : 0 < r := div_pos hs ht
  have hr1 : r ≤ 1 := (div_le_one ht).mpr hst
  have hrt : r * t = s := div_mul_cancel₀ s ht.ne'
  have hsR : s ≤ r * R := by
    rw [← hrt]
    exact mul_le_mul_of_nonneg_left htR hr.le
  obtain ⟨φ, hφ, hlim, hint⟩ := exists_smooth_radial_ball_approximation (d := d) hs
  have heq (j : ℕ) : (∫ x, φ j (‖r • x‖ ^ 2) ∂ν) =
      r ^ (-α) * ∫ x, φ j (‖x‖ ^ 2) ∂ν :=
    integral_radial_profile_comp_smul_eq_of_local_virial hR hgen hvir
      (hφ j).1 (hφ j).2.1 hr hr1
      ((hφ j).2.2.1.trans (ball_subset_ball hsR))
  have hbig' := tendsto_integral_scaled_radial_approximation (ν := ν) hr hrt
    (fun j => (hφ j).1.continuous.comp (continuous_norm.pow 2))
    (fun j => (hφ j).2.2.1) (fun j => (hφ j).2.2.2) hlim
  have hmass : ν.real (ball 0 t) = r ^ (-α) * ν.real (ball 0 s) :=
    tendsto_nhds_unique hbig' (((hint ν).const_mul (r ^ (-α))).congr fun j => (heq j).symm)
  have hcancel : r ^ α * r ^ (-α) = 1 := by rw [← Real.rpow_add hr]; simp
  calc
    ν.real (ball 0 s) = r ^ α * (r ^ (-α) * ν.real (ball 0 s)) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ = _ := by rw [← hmass]

end MeasureTheory
