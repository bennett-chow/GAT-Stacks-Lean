/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.RealDensity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive density overlap controls the separation of centers -/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace MeasureTheory

/-- Exchanging two real densities in a weighted expectation introduces
no scale factor. The test may be signed and the densities may vanish. -/
theorem integral_mul_density_swap {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℝ} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hu0 : 0 ≤ᵐ[μ] u) (hv0 : 0 ≤ᵐ[μ] v) (f : X → ℝ) :
    (∫ x, f x * u x ∂μ.withDensity (fun x => ENNReal.ofReal (v x))) =
      ∫ x, f x * v x ∂μ.withDensity (fun x => ENNReal.ofReal (u x)) := by
  rw [integral_withDensity_ofReal hv hv0, integral_withDensity_ofReal hu hu0]
  apply integral_congr_ae
  filter_upwards with x
  ring

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {u v : X → ℝ} {U V : ℝ}

/-- Two nonnegative bounded densities have a center-separation bound in
terms of their overlap and actual weighted second moments. Normalization,
compactness, and nonzero overlap are not needed for this integral form. -/
theorem dist_sq_mul_integral_density_overlap_le
    (z w : X) (hu0 : 0 ≤ᵐ[μ] u) (hv0 : 0 ≤ᵐ[μ] v)
    (huU : ∀ᵐ x ∂μ, u x ≤ U) (hvV : ∀ᵐ x ∂μ, v x ≤ V)
    (hi : Integrable (fun x => u x * v x) μ)
    (hzu : Integrable (fun x => dist z x ^ 2 * u x) μ)
    (hwv : Integrable (fun x => dist w x ^ 2 * v x) μ) :
    dist z w ^ 2 * (∫ x, u x * v x ∂μ) ≤
      2 * V * (∫ x, dist z x ^ 2 * u x ∂μ) +
        2 * U * (∫ x, dist w x ^ 2 * v x ∂μ) := by
  calc
    _ = ∫ x, dist z w ^ 2 * (u x * v x) ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ x, (2 * V) * (dist z x ^ 2 * u x) + (2 * U) * (dist w x ^ 2 * v x) ∂μ := by
      apply integral_mono_ae (hi.const_mul _) ((hzu.const_mul _).add (hwv.const_mul _))
      filter_upwards [hu0, hv0, huU, hvV] with x hu hv hU hV
      have htri : dist z w ≤ dist z x + dist w x := by
        simpa only [dist_comm w x] using dist_triangle z x w
      have hs : dist z w ^ 2 ≤ 2 * dist z x ^ 2 + 2 * dist w x ^ 2 := by
        nlinarith only [htri, dist_nonneg (x := z) (y := w),
          dist_nonneg (x := z) (y := x), dist_nonneg (x := w) (y := x),
          sq_nonneg (dist z x - dist w x)]
      have hmul := mul_le_mul_of_nonneg_right hs (mul_nonneg hu hv)
      have h1 := mul_le_mul_of_nonneg_left hV (mul_nonneg (sq_nonneg (dist z x)) hu)
      have h2 := mul_le_mul_of_nonneg_left hU (mul_nonneg (sq_nonneg (dist w x)) hv)
      simp only [Pi.add_apply]
      nlinarith only [hmul, h1, h2]
    _ = _ := by
      rw [integral_add (hzu.const_mul (2 * V)) (hwv.const_mul (2 * U))]
      simp only [integral_const_mul]

/-- A positive lower overlap gives a quantitative distance bound, with
no division by a possibly zero overlap. The density bounds and moments
may be different for the two centers. -/
theorem dist_le_sqrt_of_density_overlap_ge
    (z w : X) (hu0 : 0 ≤ᵐ[μ] u) (hv0 : 0 ≤ᵐ[μ] v)
    (huU : ∀ᵐ x ∂μ, u x ≤ U) (hvV : ∀ᵐ x ∂μ, v x ≤ V)
    (hi : Integrable (fun x => u x * v x) μ)
    (hzu : Integrable (fun x => dist z x ^ 2 * u x) μ)
    (hwv : Integrable (fun x => dist w x ^ 2 * v x) μ)
    {c : ℝ} (hc : 0 < c) (hoverlap : c ≤ ∫ x, u x * v x ∂μ) :
    dist z w ≤ Real.sqrt ((2 * V * (∫ x, dist z x ^ 2 * u x ∂μ) +
      2 * U * (∫ x, dist w x ^ 2 * v x ∂μ)) / c) := by
  have hh := dist_sq_mul_integral_density_overlap_le z w hu0 hv0 huU hvV hi hzu hwv
  have hs := (mul_le_mul_of_nonneg_left hoverlap (sq_nonneg (dist z w))).trans hh
  have hd := (le_div_iff₀ hc).mpr hs
  exact (Real.le_sqrt (dist_nonneg) ((sq_nonneg _).trans hd)).mpr hd

end MeasureTheory
