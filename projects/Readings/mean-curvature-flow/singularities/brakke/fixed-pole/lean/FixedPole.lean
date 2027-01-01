/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equality in Gaussian monotonicity

The file verifies parts of the transport calculation, recovery of
the unweighted measures, bounds in terms of the Gaussian drop, and the
displaced plane test. The Brakke inequality, the geometric first
variations and integration by parts enter as mathematical inputs.
-/

open Filter Set MeasureTheory Real
open scoped Topology RealInnerProductSpace ENNReal

namespace RicciFlow.MeanCurvature


/-- With τ = T − t, the rescaled coordinate x / √τ moves at the rate
y / (2τ) when x is held fixed. -/
-- BEGIN READER pole_coordinate
theorem pole_coordinate (T t x : ℝ) (ht : t < T) :
    HasDerivAt (fun s ↦ x / √(T - s)) (x / √(T - t) / (2 * (T - t))) t := by
  have h := sub_pos.mpr ht
  have hq := Real.sqrt_pos.mpr h
  have hd := ((hasDerivAt_id' t).const_sub T).sqrt h.ne'
  convert (hasDerivAt_const t x).div hd hq.ne' using 1
  field_simp
  ring_nf
  simp [Real.sq_sqrt h.le]
  ring
-- END READER pole_coordinate

/-- The first variation identity gives the integral of the Hessian trace.
After subtraction only the defect against the gradient of the test remains. -/
-- BEGIN READER pole_transport
theorem pole_transport {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (rate trace drift : Y → ℝ) (hr : Integrable rate μ) (hd : Integrable drift μ)
    (ht : Integrable trace μ)
    (variation : (∫ x, trace x ∂μ) = ∫ x, rate x - drift x ∂μ) :
    (∫ x, rate x - trace x ∂μ) = ∫ x, drift x ∂μ := by
  rw [integral_sub hr ht, variation, integral_sub hr hd, sub_sub_cancel]
-- END READER pole_transport

/-- The mixed term at a point. The vector z is the radial vector
already divided by twice the lag. -/
-- BEGIN READER pole_normal
theorem pole_normal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z tangent curvature gradient : V) :
    ⟪z, gradient⟫ - ⟪tangent - curvature, gradient⟫ =
      ⟪curvature + (z - tangent), gradient⟫ := by
  simp only [inner_sub_left, inner_add_left]
  ring
-- END READER pole_normal

/-- Recover the whole measure. A positive weight may approach zero at
infinity. No uniform lower bound on it is necessary. -/
-- BEGIN READER pole_recover
theorem pole_recover {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    (w : Y → ℝ≥0∞) (hw : Measurable w) (hp : ∀ y, w y ≠ 0) (hf : ∀ y, w y ≠ ∞)
    [IsFiniteMeasure (μ.withDensity w)] (dom : μ.withDensity w ≤ ν.withDensity w)
    (total : μ.withDensity w univ = ν.withDensity w univ) : μ = ν := by
  have h := Measure.eq_of_le_of_measure_univ_eq dom total
  have recover (m : Measure Y) :
      (m.withDensity w).withDensity (fun y ↦ (w y)⁻¹) = m :=
    withDensity_inv_same hw (Eventually.of_forall hp) (Eventually.of_forall hf)
  exact (recover μ).symm.trans ((congrArg
    (fun m : Measure Y ↦ m.withDensity (fun y ↦ (w y)⁻¹)) h).trans (recover ν))
-- END READER pole_recover

/-- Zero integrated squared defect gives zero defect almost everywhere,
including when the integration space itself is not finite. -/
-- BEGIN READER pole_zero
theorem pole_zero {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (f : Y → ℝ) (hf : Integrable (fun y ↦ f y ^ 2) μ)
    (hz : (∫ y, f y ^ 2 ∂μ) ≤ 0) : ∀ᵐ y ∂μ, f y = 0 := by
  have hn : 0 ≤ᵐ[μ] (fun y ↦ f y ^ 2) := Eventually.of_forall fun y ↦ sq_nonneg _
  have h := (integral_eq_zero_iff_of_nonneg_ae hn hf).mp
    (le_antisymm hz (integral_nonneg_of_ae hn))
  filter_upwards [h] with y hy
  exact sq_eq_zero_iff.mp hy
-- END READER pole_zero

/-- The change of logarithmic time. -/
-- BEGIN READER pole_clock
theorem pole_clock (T t : ℝ) (ht : t < T) :
    HasDerivAt (fun s ↦ -log (T - s)) (1 / (T - t)) t := by
  simpa only [neg_div, neg_neg] using!
    (((hasDerivAt_id' t).const_sub T).log (sub_pos.mpr ht).ne').neg
-- END READER pole_clock

/-- An error from the outer cutoff is allowed when passing to the
whole flow. The total drop bounds the nonnegative cost in the limit. -/
-- BEGIN READER pole_drop
theorem pole_drop (a b d : ℕ → ℝ) (A B D : ℝ)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hd : Tendsto d atTop (𝓝 D)) (ineq : ∀ n, b n + d n ≤ a n) :
    D ≤ A - B := by
  have h : B + D ≤ A :=
    le_of_tendsto_of_tendsto (hb.add hd) ha (Eventually.of_forall ineq)
  linarith
-- END READER pole_drop

/-- If the cost is known only from below on fixed bounded regions,
the same bound holds. No convergence of the entire cost is required. -/
-- BEGIN READER pole_exhaust
theorem pole_exhaust (a b : ℕ → ℝ) (d : ℕ → ℕ → ℝ) (part : ℕ → ℝ)
    (A B D : ℝ) (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hd : ∀ j, Tendsto (d j) atTop (𝓝 (part j)))
    (he : Tendsto part atTop (𝓝 D)) (ineq : ∀ j n, b n + d j n ≤ a n) :
    D ≤ A - B := by
  exact le_of_tendsto he (Eventually.of_forall fun j ↦
    pole_drop a b (d j) A B (part j) ha hb (hd j) (ineq j))
-- END READER pole_exhaust

/-- When the lower bound from later readings meets the upper bound
from entropy, the reading at every earlier time is determined. -/
-- BEGIN READER pole_saturated
theorem pole_saturated (A : ℝ → ℝ) (T b F : ℝ) (u : ℕ → ℝ)
    (mono : ∀ x y, x ≤ y → y < T → A y ≤ A x)
    (top : ∀ x, x < T → A x ≤ F)
    (past : ∀ n, u n < T) (ht : Tendsto u atTop (𝓝 T))
    (hd : Tendsto (fun n ↦ A (u n)) atTop (𝓝 b)) (high : F ≤ b) :
    ∀ x, x < T → A x = F := by
  intro x hx
  have h : b ≤ A x := le_of_tendsto hd (by
    filter_upwards [ht.eventually (lt_mem_nhds hx)] with n hn
    exact mono x (u n) hn.le (past n))
  exact le_antisymm (top x hx) (high.trans h)
-- END READER pole_saturated

/-- Young’s inequality from the norm of p times the defect minus the
gradient of the transported test. -/
-- BEGIN READER pole_young
theorem pole_young {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e g : V) (p : ℝ) :
    2 * p * ⟪e, g⟫ ≤ p ^ 2 * ‖e‖ ^ 2 + ‖g‖ ^ 2 := by
  have h := real_inner_self_nonneg (x := p • e - g)
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm e g] at h
  nlinarith only [h]
-- END READER pole_young

/-- The pointwise Young bound inside the spacetime integral. -/
-- BEGIN READER pole_integrate
theorem pole_integrate {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (defect test cross : Y → ℝ) (p D K : ℝ)
    (hd : Integrable defect μ) (ht : Integrable test μ) (hc : Integrable cross μ)
    (hy : ∀ᵐ x ∂μ, 2 * p * cross x ≤ p ^ 2 * defect x + test x)
    (hD : (∫ x, defect x ∂μ) ≤ D) (hK : (∫ x, test x ∂μ) ≤ K) :
    2 * p * (∫ x, cross x ∂μ) ≤ p ^ 2 * D + K := by
  have h := integral_mono_ae (hc.const_mul (2 * p)) ((hd.const_mul _).add ht) hy
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (hd.const_mul _) ht, integral_const_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hD (sq_nonneg _)) hK)
-- END READER pole_integrate

/-- Optimize a family of inequalities, allowing zero drop. This avoids
dividing by the drop when testing for exact rigidity. -/
-- BEGIN READER pole_optimize
theorem pole_optimize (Y D K : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (h : ∀ p : ℝ, 0 < p → 2 * p * Y ≤ p ^ 2 * D + K) :
    Y ≤ √(D * K) := by
  by_cases hy : Y ≤ 0
  · exact hy.trans (Real.sqrt_nonneg _)
  push Not at hy
  rcases eq_or_lt_of_le hD with rfl | hd
  · have hl := h ((K + 1) / Y) (by positivity)
    rw [mul_zero, zero_add, mul_assoc, div_mul_cancel₀ _ hy.ne'] at hl
    linarith
  · have hl := h (Y / D) (div_pos hy hd)
    field_simp at hl
    apply (Real.le_sqrt hy.le (mul_nonneg hd.le hK)).mpr
    nlinarith
-- END READER pole_optimize

/-- A bound for nonnegative tests controls a signed test by applying
it to B plus and minus that test. -/
-- BEGIN READER pole_signed
theorem pole_signed (A B J j D C : ℝ) (loss : A - B = D) (l : ℝ)
    (hp : l * B + j - (l * A + J) ≤ C)
    (hm : l * B - j - (l * A - J) ≤ C) :
    |j - J| ≤ l * D + C := by
  subst D
  rw [abs_le]
  constructor <;> linarith
-- END READER pole_signed

/-- A plane at signed distance d, observed with reciprocal scale k,
has mass exp (−(k d)² / 4). At zero displacement its derivative vanishes. -/
-- BEGIN READER pole_plane_mass
theorem pole_plane_mass (k : ℝ) :
    HasDerivAt (fun d : ℝ ↦ exp (-((k * d) ^ 2) / 4)) 0 0 := by
  have h := (hasDerivAt_id' (0 : ℝ)).const_mul k
  simpa using (((h.pow 2).neg.div_const 4).exp)
-- END READER pole_plane_mass

/-- The signed observation sin y₃ varies to first order with the offset. -/
-- BEGIN READER pole_plane_reading
theorem pole_plane_reading (k : ℝ) :
    HasDerivAt (fun d : ℝ ↦ exp (-((k * d) ^ 2) / 4) * sin (k * d)) k 0 := by
  simpa using! (pole_plane_mass k).mul ((hasDerivAt_id' (0 : ℝ)).const_mul k).sin
-- END READER pole_plane_reading

/-- A test that responds to first order cannot be bounded linearly
by a loss with vanishing first derivative. -/
-- BEGIN READER pole_plane_failure
theorem pole_plane_failure (C : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      C * (exp (-((1 * d) ^ 2) / 4) - exp (-((2 * d) ^ 2) / 4)) <
        exp (-((2 * d) ^ 2) / 4) * sin (2 * d) -
          exp (-((1 * d) ^ 2) / 4) * sin (1 * d) := by
  have h := ((pole_plane_reading 2).sub (pole_plane_reading 1)).sub
    (((pole_plane_mass 1).sub (pole_plane_mass 2)).const_mul C)
  have hpos : 0 < 2 - 1 - C * (0 - 0) := by simp
  have he := h.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  filter_upwards [he, self_mem_nhdsWithin] with d hd hdpos
  have dp : 0 < d := hdpos
  simp at hd
  simpa using (sub_pos.mp (pos_of_mul_pos_right hd (inv_nonneg.mpr dp.le)))
-- END READER pole_plane_failure

end RicciFlow.MeanCurvature
