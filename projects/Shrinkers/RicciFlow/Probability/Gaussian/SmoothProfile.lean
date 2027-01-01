/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.Profile
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! # Smooth Gaussian profile and its exact square derivatives

The actual profile and standard quantile are smooth precisely on the open
probability interval. A simultaneous finite-order bootstrap uses their
already proved derivative equations. No smoothness is asserted at 0 or 1.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ProbabilityTheory
private theorem profile_quantile_contDiffOn_nat (n : ℕ) :
    ContDiffOn ℝ n standardGaussianProfile (Ioo 0 1) ∧
    ContDiffOn ℝ n (gaussianQuantile 0 1) (Ioo 0 1) := by
  induction n with
  | zero =>
    constructor
    · exact contDiffOn_zero.mpr (fun a ha =>
        (hasDerivAt_standardGaussianProfile ha).continuousAt.continuousWithinAt)
    · exact contDiffOn_zero.mpr (fun a ha =>
        (continuousAt_gaussianQuantile 0 one_ne_zero ha).continuousWithinAt)
  | succ n ih =>
    have hdI : DifferentiableOn ℝ standardGaussianProfile (Ioo 0 1) :=
      fun a ha => (hasDerivAt_standardGaussianProfile ha).differentiableAt.differentiableWithinAt
    have hdq : DifferentiableOn ℝ (gaussianQuantile 0 1) (Ioo 0 1) :=
      fun a ha =>
        (hasDerivAt_gaussianQuantile 0 one_ne_zero ha).differentiableAt.differentiableWithinAt
    constructor
    · rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨hdI,by simp,?_⟩
      apply ih.2.neg.congr
      intro a ha
      exact (hasDerivAt_standardGaussianProfile ha).deriv
    · rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨hdq,by simp,?_⟩
      apply (ih.1.inv (fun a ha => (standardGaussianProfile_pos ha).ne')).congr
      intro a ha
      simpa only [Pi.inv_apply,standardGaussianProfile,ite_eq_left ha] using
        (hasDerivAt_gaussianQuantile 0 one_ne_zero ha).deriv

/-- The actual variance-one profile is smooth at every interior probability. -/
theorem contDiffOn_standardGaussianProfile :
    ContDiffOn ℝ ∞ standardGaussianProfile (Ioo 0 1) :=
  contDiffOn_infty.mpr (fun n => (profile_quantile_contDiffOn_nat n).1)

/-- The actual standard Gaussian quantile is smooth on its exact range. -/
theorem contDiffOn_standardGaussianQuantile :
    ContDiffOn ℝ ∞ (gaussianQuantile 0 1) (Ioo 0 1) :=
  contDiffOn_infty.mpr (fun n => (profile_quantile_contDiffOn_nat n).2)

/-- First derivative of the actual profile square on its smooth interior. -/
theorem hasDerivAt_standardGaussianProfile_sq {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u => standardGaussianProfile u ^ 2)
      (-2 * standardGaussianProfile a * gaussianQuantile 0 1 a) a := by
  convert (hasDerivAt_standardGaussianProfile ha).pow 2 using 1
  ring

/-- Second derivative of the actual profile square: the cancellation used by Bobkov. -/
theorem hasDerivAt_deriv_standardGaussianProfile_sq {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (fun u => standardGaussianProfile u ^ 2))
      (2 * (gaussianQuantile 0 1 a ^ 2 - 1)) a := by
  have hq : HasDerivAt (gaussianQuantile 0 1) (standardGaussianProfile a)⁻¹ a := by
    simpa only [standardGaussianProfile,ite_eq_left ha] using
      (hasDerivAt_gaussianQuantile 0 one_ne_zero ha)
  have h := ((hasDerivAt_standardGaussianProfile ha).const_mul (-2)).mul hq
  have hd : HasDerivAt (fun u => -2 * standardGaussianProfile u * gaussianQuantile 0 1 u)
      (2 * (gaussianQuantile 0 1 a ^ 2 - 1)) a := by
    convert h using 1
    field_simp [(standardGaussianProfile_pos ha).ne']
    ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with u hu
  exact (hasDerivAt_standardGaussianProfile_sq hu).deriv
end ProbabilityTheory
