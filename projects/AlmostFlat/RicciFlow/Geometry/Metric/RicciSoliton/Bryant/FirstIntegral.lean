/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.OriginalPhase
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The correctly normalized actual Bryant first integral

The conserved ratio is constant at positive radius. A genuine filled divided
difference determines its continuous value at the singular tip; zero-defect
uniqueness at a finite phase-time origin is never used.
-/
noncomputable section
open Set Filter
open scoped ContDiff Topology
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
namespace BryantProfile

/-- The numerator of the actual conserved ratio. -/
def firstIntegralNumerator (A B : ℝ → ℝ) (s : ℝ) : ℝ :=
  phaseY A B s ^ 2 - 2 * radialProfileSlope A s ^ 2 - 2

/-- Its filled ratio uses the genuine numerator derivative at the tip. -/
def filledFirstIntegral (A B : ℝ → ℝ) (s : ℝ) : ℝ :=
  dslope (firstIntegralNumerator A B) 0 s / A s ^ 2

/-- The numerator vanishes at the smooth normalized tip. -/
theorem firstIntegralNumerator_zero {A B : ℝ → ℝ} (h0 : A 0 = 1) :
    firstIntegralNumerator A B 0 = 0 := by
  norm_num [firstIntegralNumerator, phaseY_zero h0, radialProfileSlope, h0]

/-- The actual origin derivative fixes the conserved constant, including scale. -/
theorem hasDerivAt_firstIntegralNumerator_zero {A B : ℝ → ℝ} {d k : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1) (hk : deriv A 0 = k)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d, radialSteadyRadialResidual A B s = 0) :
    HasDerivAt (firstIntegralNumerator A B) (-36 * k) 0 := by
  obtain ⟨hx, hy⟩ := phase_origin_derivatives hd hA hB h0 hk heq
  have h := ((hy.pow 2).sub ((hx.pow 2).const_mul 2)).sub_const 2
  change HasDerivAt (firstIntegralNumerator A B) _ 0 at h
  convert h using 1
  simp [phaseY_zero h0, radialProfileSlope, h0]
  ring

/-- Local original smoothness gives actual numerator smoothness. -/
theorem contDiffOn_firstIntegralNumerator {A B : ℝ → ℝ} {d : ℝ}
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d)) :
    ContDiffOn ℝ ∞ (firstIntegralNumerator A B) (Ioo (-d) d) := by
  have hx : ContDiffOn ℝ ∞ (radialProfileSlope A) (Ioo (-d) d) :=
    hA.add ((contDiffOn_const.mul contDiffOn_id).mul
      (hA.deriv_of_isOpen isOpen_Ioo (by simp)))
  exact (((contDiffOn_phaseY hA hB).pow 2).sub
    (contDiffOn_const.mul (hx.pow 2))).sub contDiffOn_const

/-- Genuine differentiation of the squared warping function. -/
theorem hasDerivAt_squaredWarping {A : ℝ → ℝ} {s : ℝ}
    (hA : DifferentiableAt ℝ A s) :
    HasDerivAt (fun t => t * A t ^ 2) (A s * radialProfileSlope A s) s := by
  have h := (hasDerivAt_id s).mul (hA.hasDerivAt.pow 2)
  change HasDerivAt (fun t => t * A t ^ 2) _ s at h
  convert h using 1
  dsimp [radialProfileSlope]
  ring

/-- The actual original equations differentiate the numerator at positive or
negative nonzero squared-radius points with a nonzero radial profile. -/
theorem hasDerivAt_firstIntegralNumerator {A B : ℝ → ℝ} {s : ℝ}
    (hA : ContDiffAt ℝ 2 A s) (hB : ContDiffAt ℝ 2 B s)
    (hs : s ≠ 0) (ha : A s ≠ 0)
    (heq : radialSteadyRadialResidual A B s = 0 ∧
      radialSteadyTangentialResidual A B s = 0) :
    HasDerivAt (firstIntegralNumerator A B)
      (radialProfileSlope A s * firstIntegralNumerator A B s / (s * A s)) s := by
  obtain ⟨hx, hy⟩ := hasDerivAt_phase_of_residuals hA hB hs ha heq
  have h := ((hy.pow 2).sub ((hx.pow 2).const_mul 2)).sub_const 2
  change HasDerivAt (firstIntegralNumerator A B) _ s at h
  convert h using 1
  dsimp [firstIntegralNumerator]
  field_simp [hs, ha]
  ring

private theorem filledFirstIntegral_eventuallyEq_ratio {A B : ℝ → ℝ} {s : ℝ}
    (h0 : A 0 = 1) (hs : s ≠ 0) :
    filledFirstIntegral A B =ᶠ[𝓝 s] fun t => firstIntegralNumerator A B t / (t * A t ^ 2) := by
  filter_upwards [dslope_eventuallyEq_slope_of_ne (firstIntegralNumerator A B) hs]
    with t ht
  simp only [filledFirstIntegral, ht, slope, firstIntegralNumerator_zero h0, sub_zero,
    vsub_eq_sub, smul_eq_mul]
  rw [mul_comm, ← div_eq_mul_inv, div_div]

/-- The filled ratio has actual derivative zero at every regular nonzero point. -/
theorem hasDerivAt_filledFirstIntegral {A B : ℝ → ℝ} {s : ℝ}
    (hA : ContDiffAt ℝ 2 A s) (hB : ContDiffAt ℝ 2 B s)
    (h0 : A 0 = 1) (hs : s ≠ 0) (ha : A s ≠ 0)
    (heq : radialSteadyRadialResidual A B s = 0 ∧
      radialSteadyTangentialResidual A B s = 0) :
    HasDerivAt (filledFirstIntegral A B) 0 s := by
  have hn := hasDerivAt_firstIntegralNumerator hA hB hs ha heq
  have hw := hasDerivAt_squaredWarping (hA.differentiableAt (by norm_num))
  have h : HasDerivAt (fun t => firstIntegralNumerator A B t / (t * A t ^ 2)) 0 s := by
    convert hn.div hw (mul_ne_zero hs (pow_ne_zero _ ha)) using 1
    field_simp [hs, ha]
    ring
  exact h.congr_of_eventuallyEq (filledFirstIntegral_eventuallyEq_ratio h0 hs)

/-- The continuous filled value at the actual tip is the normalized constant. -/
theorem filledFirstIntegral_zero {A B : ℝ → ℝ} {d k : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1) (hk : deriv A 0 = k)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d, radialSteadyRadialResidual A B s = 0) :
    filledFirstIntegral A B 0 = -36 * k := by
  simp [filledFirstIntegral, dslope_same, h0,
    (hasDerivAt_firstIntegralNumerator_zero hd hA hB h0 hk heq).deriv]

/-- On any protected closed positive interval, actual residual equations and
the true origin derivative fix the first integral throughout that interval. -/
theorem first_integral_eq_on_Icc {A B : ℝ → ℝ} {d r k : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1) (hk : deriv A 0 = k) (hr : 0 ≤ r) (hrd : r < d)
    (ha : ∀ s ∈ Icc (0 : ℝ) r, A s ≠ 0)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d,
      radialSteadyRadialResidual A B s = 0 ∧ radialSteadyTangentialResidual A B s = 0) :
    ∀ s ∈ Icc (0 : ℝ) r,
      firstIntegralNumerator A B s = (-36 * k) * s * A s ^ 2 := by
  have hn : Ioo (-d) d ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hd
  have hN := contDiffOn_firstIntegralNumerator hA hB
  have hslope : ContinuousOn (dslope (firstIntegralNumerator A B) 0) (Ioo (-d) d) :=
    (continuousOn_dslope hn).mpr ⟨hN.continuousOn,
      (hN.contDiffAt hn).differentiableAt (by simp)⟩
  have hsub : Icc (0 : ℝ) r ⊆ Ioo (-d) d := fun s hs =>
    ⟨by linarith [hs.1], hs.2.trans_lt hrd⟩
  have hc : ContinuousOn (filledFirstIntegral A B) (Icc (0 : ℝ) r) :=
    (hslope.mono hsub).div ((hA.continuousOn.mono hsub).pow 2)
      (fun s hs => pow_ne_zero _ (ha s hs))
  have hz : ∀ s ∈ interior (Icc (0 : ℝ) r),
      HasDerivWithinAt (filledFirstIntegral A B) 0 (interior (Icc (0 : ℝ) r)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hi := hsub ⟨hs.1.le, hs.2.le⟩
    exact (hasDerivAt_filledFirstIntegral
      ((hA.contDiffAt (isOpen_Ioo.mem_nhds hi)).of_le (by simp))
      ((hB.contDiffAt (isOpen_Ioo.mem_nhds hi)).of_le (by simp))
      h0 hs.1.ne' (ha s ⟨hs.1.le, hs.2.le⟩) (heq s ⟨hs.1, hi.2⟩)).hasDerivWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r) hc hz (by simp)
  have ha' := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r) hc hz (by simp)
  have hval := filledFirstIntegral_zero hd hA hB h0 hk (fun s hs => (heq s hs).1)
  intro s hs
  have hj : filledFirstIntegral A B s = -36 * k := by
    rw [← hval]
    exact le_antisymm (ha' ⟨le_rfl, hr⟩ hs hs.1) (hm ⟨le_rfl, hr⟩ hs hs.1)
  have hid := sub_smul_dslope (firstIntegralNumerator A B) 0 s
  simp only [sub_zero, smul_eq_mul, firstIntegralNumerator_zero h0] at hid
  have hdv : dslope (firstIntegralNumerator A B) 0 s = (-36 * k) * A s ^ 2 :=
    (div_eq_iff (pow_ne_zero _ (ha s hs))).mp hj
  rw [hdv] at hid
  linear_combination -hid

/-- Original local data construct their own protected interval and carry the
correct first integral there; neither a conserved constant nor bounds are inputs. -/
theorem exists_first_integral_interval {A B : ℝ → ℝ} {d k : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1) (hk : deriv A 0 = k)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d,
      radialSteadyRadialResidual A B s = 0 ∧ radialSteadyTangentialResidual A B s = 0) :
    ∃ r : ℝ, 0 < r ∧ r < d ∧
      (∀ s ∈ Icc (0 : ℝ) r, 1 / 2 < A s) ∧
      ∀ s ∈ Icc (0 : ℝ) r,
        firstIntegralNumerator A B s = (-36 * k) * s * A s ^ 2 := by
  have hc := hA.continuousOn.continuousAt (Ioo_mem_nhds (by linarith) hd)
  have hpos := hc.eventually_const_lt (show (1 / 2 : ℝ) < A 0 by rw [h0]; norm_num)
  have hh : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < d ∧ 1 / 2 < A s :=
    (Filter.Eventually.and (Iio_mem_nhds hd) hpos).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  have hrd := (hb ⟨hr, le_rfl⟩).1
  have hp : ∀ s ∈ Icc (0 : ℝ) r, 1 / 2 < A s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst s
      rw [h0]
      norm_num
    · exact (hb ⟨h, hs.2⟩).2
  exact ⟨r, hr, hrd, hp, first_integral_eq_on_Icc hd hA hB h0 hk hr.le hrd
    (fun s hs => ne_of_gt (by linarith [hp s hs])) heq⟩

end BryantProfile
