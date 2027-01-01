/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # The lost reduced mass of a flat circle

The distance in the actual quotient circle selects one Gaussian lift. Integration
over a fundamental interval, its time derivative, and the jump in spatial flux
describe the measure left at the cut. Summing the Gaussian over all lifted
fundamental intervals instead accounts for one full unit of heat mass. -/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.FlatCircleReducedVolume

open Set MeasureTheory
open scoped Interval Real

def bell (z : ℝ) : ℝ := Real.exp (-(z ^ 2))

def primitive (b : ℝ) : ℝ := ∫ x in 0..b, bell x

def halfWindow (L τ : ℝ) : ℝ := L / (4 * Real.sqrt τ)

def kernel (τ x : ℝ) : ℝ :=
  (2 * Real.sqrt τ * Real.sqrt Real.pi)⁻¹ * bell (x / (2 * Real.sqrt τ))

private theorem bell_continuous : Continuous bell := by unfold bell; fun_prop

private theorem primitive_derivative (b : ℝ) : HasDerivAt primitive (bell b) b := by
  exact intervalIntegral.integral_hasDerivAt_right (bell_continuous.intervalIntegrable 0 b)
    bell_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter bell_continuous.continuousAt

private theorem bell_even (x : ℝ) : bell (-x) = bell x := by simp [bell]

private theorem kernel_even (τ x : ℝ) : kernel τ (-x) = kernel τ x := by
  simp only [kernel, neg_div, bell_even]

private theorem kernel_integral (τ : ℝ) (hτ : 0 < τ) : ∫ x : ℝ, kernel τ x = 1 := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hb : ∫ x : ℝ, bell x = Real.sqrt Real.pi := by
    simpa [bell] using integral_gaussian (1 : ℝ)
  unfold kernel
  rw [MeasureTheory.integral_const_mul, Measure.integral_comp_div, hb,
    smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * Real.sqrt τ)]
  field_simp [Real.sqrt_pos.mpr Real.pi_pos |>.ne', hs.ne']

private theorem kernel_integrable (τ : ℝ) (hτ : 0 < τ) : Integrable (kernel τ) := by
  by_contra h
  have hzero := integral_undef h
  rw [kernel_integral τ hτ] at hzero
  norm_num at hzero

/-- Integral of the nearest-lift Gaussian against the circle's actual Haar volume. -/
def reducedMass (L : ℝ) [Fact (0 < L)] (τ : ℝ) : ℝ :=
  ∫ x : AddCircle L, kernel τ ‖x‖

/-- The intrinsic circle distance and volume give the central part of one
Gaussian, with the two terminal cut directions included only up to measure zero. -/
theorem nearest_lift_gaussian_mass (L : ℝ) [hL : Fact (0 < L)] (τ : ℝ) (hτ : 0 < τ) :
    reducedMass L τ = (Real.sqrt Real.pi)⁻¹ *
      (primitive (halfWindow L τ) - primitive (-(halfWindow L τ))) := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hc : 0 < 2 * Real.sqrt τ := by positivity
  have he : -L / 2 + L = L / 2 := by ring
  have hd : (-L / 2) / (2 * Real.sqrt τ) = -halfWindow L τ := by unfold halfWindow; ring
  have ht : (L / 2) / (2 * Real.sqrt τ) = halfWindow L τ := by unfold halfWindow; ring
  rw [reducedMass, ← AddCircle.intervalIntegral_preimage L (-L / 2), he]
  calc
    (∫ x in (-L / 2)..L / 2, kernel τ ‖(x : AddCircle L)‖) =
        ∫ x in (-L / 2)..L / 2, kernel τ x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith [hL.out] : -L / 2 ≤ L / 2)] at hx
      have habs : |x| ≤ |L| / 2 := by
        rw [abs_of_pos hL.out, abs_le]; constructor <;> linarith [hx.1, hx.2]
      change kernel τ ‖(x : AddCircle L)‖ = kernel τ x
      rw [(AddCircle.norm_coe_eq_abs_iff L hL.out.ne').mpr habs]
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
      · rw [abs_of_neg hx0, kernel_even]
    _ = _ := by
      simp only [kernel, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div bell hc.ne', smul_eq_mul, hd, ht]
      have hjoin := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (bell_continuous.intervalIntegrable 0 (-halfWindow L τ))
        (bell_continuous.intervalIntegrable (-halfWindow L τ) (halfWindow L τ))
      unfold primitive
      have hdiff : (∫ x in -halfWindow L τ..halfWindow L τ, bell x) =
          (∫ x in 0..halfWindow L τ, bell x) - ∫ x in 0..-halfWindow L τ, bell x := by
        linarith
      rw [hdiff]
      field_simp [hs.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
-- End of nearest_lift_gaussian_mass

private theorem window_derivative (L τ : ℝ) (hτ : 0 < τ) :
    HasDerivAt (halfWindow L) (-L / (8 * (Real.sqrt τ) ^ 3)) τ := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  refine ((hasDerivAt_const τ L).div ((Real.hasDerivAt_sqrt hτ.ne').const_mul 4)
    (by positivity : 4 * Real.sqrt τ ≠ 0)).congr_deriv ?_
  field_simp [hs.ne']
  ring

/-- Differentiate the actual circle reduced-mass integral at every positive
backward time. Its derivative has precisely the negative cut flux. -/
theorem circle_mass_derivative (L : ℝ) [hL : Fact (0 < L)] (τ : ℝ) (hτ : 0 < τ) :
    HasDerivAt (reducedMass L) (-(L / (2 * τ)) * kernel τ (L / 2)) τ := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsq := Real.sq_sqrt hτ.le
  have hw := window_derivative L τ hτ
  have hcalc := (((primitive_derivative _).comp τ hw).sub
    ((primitive_derivative _).comp τ hw.neg)).const_mul (Real.sqrt Real.pi)⁻¹
  have heq : reducedMass L =ᶠ[nhds τ] fun t => (Real.sqrt Real.pi)⁻¹ *
      (primitive (halfWindow L t) - primitive (-(halfWindow L t))) := by
    filter_upwards [lt_mem_nhds hτ] with t ht using nearest_lift_gaussian_mass L t ht
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  refine hcalc.congr_deriv ?_
  simp only [Pi.neg_apply, bell_even, kernel, halfWindow]
  generalize hr : Real.sqrt τ = r at *
  rw [show (L / 2) / (2 * r) = L / (4 * r) by ring, ← hsq]
  field_simp [hs.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  ring
-- End of circle_mass_derivative

private theorem kernel_dx (τ x : ℝ) (hτ : 0 < τ) :
    HasDerivAt (kernel τ) (-(x / (2 * τ)) * kernel τ x) x := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsq := Real.sq_sqrt hτ.le
  have hf := (((((hasDerivAt_id x).div_const (2 * Real.sqrt τ)).pow 2).neg).exp).const_mul
    (2 * Real.sqrt τ * Real.sqrt Real.pi)⁻¹
  refine hf.congr_deriv ?_
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq, kernel, bell]
  generalize hr : Real.sqrt τ = r at *
  rw [← hsq]
  field_simp [hs.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  ring_nf
  field_simp [hs.ne']

/-- At the antipodal point the two smooth lifts agree in value, while their
spatial derivatives differ by the positive jump in the distributional Laplacian. -/
theorem antipodal_flux_jump (L τ : ℝ) (hτ : 0 < τ) :
    kernel τ (-(L / 2)) = kernel τ (L / 2) ∧
    deriv (kernel τ) (-(L / 2)) - deriv (kernel τ) (L / 2) =
      (L / (2 * τ)) * kernel τ (L / 2) := by
  refine ⟨kernel_even τ _, ?_⟩
  rw [(kernel_dx τ _ hτ).deriv, (kernel_dx τ _ hτ).deriv, kernel_even]
  ring
-- End of antipodal_flux_jump

private def flux (τ x : ℝ) : ℝ := -(x / (2 * τ)) * kernel τ x

private def kernelLaplacian (τ x : ℝ) : ℝ :=
  ((x / (2 * τ)) ^ 2 - 1 / (2 * τ)) * kernel τ x

private theorem flux_dx (τ x : ℝ) (hτ : 0 < τ) :
    HasDerivAt (flux τ) (kernelLaplacian τ x) x := by
  refine ((((hasDerivAt_id x).div_const (2 * τ)).neg).mul (kernel_dx τ x hτ)).congr_deriv ?_
  simp only [Pi.neg_apply, id_eq, kernelLaplacian]
  ring

/-- Testing with a periodic two-jet gives the exact singular part of the
distributional Laplacian at the seam. The two boundary data are those of
a smooth test on the circle written on a closed fundamental interval. -/
theorem weak_cut_flux (L τ : ℝ) (hτ : 0 < τ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hval : φ (-(L / 2)) = φ (L / 2)) (hfirst : deriv φ (-(L / 2)) = deriv φ (L / 2)) :
    (∫ x in -(L / 2)..L / 2,
      kernel τ x * deriv (deriv φ) x - deriv (deriv (kernel τ)) x * φ x) =
        L / (2 * τ) * kernel τ (L / 2) * φ (L / 2) := by
  have hK : Continuous (kernel τ) :=
    (fun x => (kernel_dx τ x hτ).continuousAt) |> continuous_iff_continuousAt.mpr
  have hphi : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hdphi : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hddphi : Continuous (deriv (deriv φ)) :=
    (contDiff_succ_iff_deriv.mp hφ).2.2.continuous_deriv_one
  have hLap : Continuous (kernelLaplacian τ) := by unfold kernelLaplacian; fun_prop
  have hder (x : ℝ) : HasDerivAt
      (fun x => kernel τ x * deriv φ x - flux τ x * φ x)
      (kernel τ x * deriv (deriv φ) x - kernelLaplacian τ x * φ x) x := by
    convert ((kernel_dx τ x hτ).mul (hdphi x).hasDerivAt).sub
      ((flux_dx τ x hτ).mul (hphi x).hasDerivAt) using 1
    unfold flux
    ring
  have hsecond : deriv (deriv (kernel τ)) = kernelLaplacian τ := by
    have hfirstK : deriv (kernel τ) = flux τ := funext fun x => (kernel_dx τ x hτ).deriv
    rw [hfirstK]
    exact funext fun x => (flux_dx τ x hτ).deriv
  rw [hsecond]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    (((hK.mul hddphi).sub (hLap.mul hphi.continuous)).intervalIntegrable _ _)]
  rw [hval, hfirst, flux, flux, kernel_even]
  ring
-- End of weak_cut_flux

/-- Unfolding the whole integral over all circle lifts preserves the full
Gaussian normalization; the index type is the actual deck translation subgroup. -/
theorem all_lifts_have_unit_mass (L τ : ℝ) (hL : 0 < L) (hτ : 0 < τ) :
    (∑' z : AddSubgroup.zmultiples L, ∫ x in Ioc (-L / 2) (L / 2),
      kernel τ (z +ᵥ x)) = 1 := by
  have h := (isAddFundamentalDomain_Ioc hL (-L / 2)).integral_eq_tsum'' (kernel τ)
    (kernel_integrable τ hτ)
  rw [show -L / 2 + L = L / 2 by ring, kernel_integral τ hτ] at h
  exact h.symm
-- End of all_lifts_have_unit_mass

end RicciFlow.FlatCircleReducedVolume
