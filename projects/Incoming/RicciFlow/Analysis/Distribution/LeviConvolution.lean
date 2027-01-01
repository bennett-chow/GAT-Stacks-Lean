/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.LeviIntegration
import DifferentialGeometry.Analysis.Integration.Convolution.Derivatives
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! # Convolving a distributional Levi inequality

The kernel is reflected about the point where we read the derivative.
There are two minus signs in each of the two second derivatives.
-/

open MeasureTheory Function
open scoped ContDiff Convolution

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem reflected {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (x y v : E) :
    fderiv ℝ (fun z => k (x - z)) y v = -(fderiv ℝ k (x - y) v) := by
  have hd := (hk.differentiable (by simp) (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  change fderiv ℝ (k ∘ (fun z : E => x - z)) y v = _
  rw [hd.fderiv]
  simp

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

private theorem two_derivatives {μ : Measure E} [μ.IsAddHaarMeasure]
    {k u : E → ℝ} (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hu : Continuous u) (x v : E) :
    fderiv ℝ (fun t => fderiv ℝ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) t v) x v =
      ∫ y, u y * fderiv ℝ (fun t => fderiv ℝ (fun z => k (x - z)) t v) y v ∂μ := by
  have hd : ContDiff ℝ ∞ (fun t => fderiv ℝ k t v) :=
    (hk.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  simp_rw [fderiv_convolution_left_apply _ hc (hk.of_le (by simp)) hu.locallyIntegrable,
    fderiv_convolution_left_apply _ (hc.fderiv_apply ℝ v) (hd.of_le (by simp))
      hu.locallyIntegrable, reflected hk]
  rw [convolution_eq_swap]
  apply integral_congr_ae
  filter_upwards with y
  change fderiv ℝ (fun t => fderiv ℝ k t v) (x - y) v * u y =
    u y * fderiv ℝ (-(fun t => fderiv ℝ k (x - t) v)) y v
  rw [fderiv_neg, neg_apply, reflected hd, neg_neg, mul_comm]

/-- Pair a continuous potential with the reflected Levi test by
differentiating the kernel twice. There is no regularity loss in the potential. -/
theorem leviTest_convolution {k u : E × ℝ × ℝ → ℝ}
    {ν : Measure (E × ℝ × ℝ)} [ν.IsAddHaarMeasure]
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hu : Continuous u)
    (J : E → E) (v : E) (a c : ℝ) (x : E × ℝ × ℝ) :
    leviTest J (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] u) v a c x.1 x.2.1 x.2.2 =
      ∫ p, u p * leviTest J (fun y => k (x - y)) v a c p.1 p.2.1 p.2.2 ∂ν := by
  let φ := fun y => k (x - y)
  have hφ : ContDiff ℝ ∞ φ := hk.comp (contDiff_const.sub contDiff_id)
  have cφ : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have int (w : E × ℝ × ℝ) :
      Integrable (fun p => u p * fderiv ℝ (fun y => fderiv ℝ φ y w) p w) ν := by
    have hd : ContDiff ℝ ∞ (fun t => fderiv ℝ φ t w) :=
      (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact (hu.mul ((hd.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
        ((cφ.fderiv_apply ℝ w).fderiv_apply ℝ w).mul_left
  have hsm : ContDiff ℝ ∞ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] u) :=
    hc.contDiff_convolution_left _ hk hu.locallyIntegrable
  change _ = ∫ p, u p * leviTest J φ v a c p.1 p.2.1 p.2.2 ∂ν
  rw [leviTest_eq_fderiv J hsm, two_derivatives hk hc hu, two_derivatives hk hc hu]
  simp_rw [leviTest_eq_fderiv J hφ, ← mul_div_assoc, mul_add]
  rw [integral_div, integral_add (int _) (int _)]

end Real
