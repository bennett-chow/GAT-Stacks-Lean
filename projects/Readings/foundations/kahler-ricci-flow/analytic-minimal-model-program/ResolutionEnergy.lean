/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ResolutionIteration
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The energy of a power of a positive function

The geometric data are the Laplacian D and squared gradient G of z,
Green's identity with a smooth test of z, and Sobolev applied to scalar
compositions. Both tests use the same metric and its volume.
-/

open Set Real
open scoped ContDiff

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Two integral statements for scalar compositions in a single
metric. The sign convention is Laplacian equal to divergence of
gradient. The measure is not divided by the volume. -/
structure HasScalarEnergy (μ : Measure X) (z D G : X → ℝ) (q S : ℝ) : Prop where
  continuous : Continuous z
  laplacian : Continuous D
  gradient : Continuous G
  nonneg : ∀ x, 0 ≤ G x
  lower : ∀ x, 1 ≤ z x
  green : ∀ F : ℝ → ℝ, ContDiffOn ℝ ∞ F (Ioi 0) →
    (∫ x, deriv F (z x) * G x ∂μ) = ∫ x, F (z x) * (-D x) ∂μ
  sobolev : ∀ F : ℝ → ℝ, ContDiffOn ℝ ∞ F (Ioi 0) →
    (∫ x, (F (z x) ^ 2) ^ q ∂μ) ^ (1 / q) ≤
      S * ((∫ x, (deriv F (z x)) ^ 2 * G x ∂μ) + ∫ x, F (z x) ^ 2 ∂μ)

namespace HasScalarEnergy

variable {μ : Measure X} {z D G : X → ℝ} {q S A p : ℝ}

/-- Powers with real exponents are smooth on the positive half-line. -/
theorem smooth_positive_power (p : ℝ) :
    ContDiffOn ℝ ∞ (fun r : ℝ => r ^ p) (Ioi 0) :=
  fun _ hx => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt

/-- The energy of the half power has the same weight as Green's
identity for the preceding power. -/
theorem square_power_derivative {r : ℝ} (hr : 0 ≤ r) (p : ℝ) :
    deriv (fun s : ℝ => s ^ (p / 2)) r ^ 2 = (p / 2) ^ 2 * r ^ (p - 2) := by
  rw [Real.deriv_rpow_const, mul_pow, ← Real.rpow_mul_natCast hr,
    show (p / 2 - 1) * ((2 : ℕ) : ℝ) = p - 2 by push_cast; ring]

/-- Sobolev for the half power, with the exponents evaluated. -/
theorem half_power (h : HasScalarEnergy μ z D G q S) (p : ℝ) :
    (∫ x, z x ^ (p * q) ∂μ) ^ (1 / q) ≤
      S * ((p / 2) ^ 2 * (∫ x, z x ^ (p - 2) * G x ∂μ) + ∫ x, z x ^ p ∂μ) := by
  have sq (x : X) : (z x ^ (p / 2)) ^ 2 = z x ^ p := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans (h.lower x)),
      show p / 2 * ((2 : ℕ) : ℝ) = p by push_cast; ring]
  have pow (x : X) : (z x ^ p) ^ q = z x ^ (p * q) :=
    (Real.rpow_mul (zero_le_one.trans (h.lower x)) _ _).symm
  have grad (x : X) :
      deriv (fun r : ℝ => r ^ (p / 2)) (z x) ^ 2 * G x =
        (p / 2) ^ 2 * (z x ^ (p - 2) * G x) := by
    rw [square_power_derivative (zero_le_one.trans (h.lower x)), mul_assoc]
  have bed := h.sobolev _ (smooth_positive_power (p / 2))
  simp_rw [sq, pow, grad, integral_const_mul] at bed
  exact bed

variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]

/-- Testing by z to the power p−1 costs at most A times the p-th
moment. Only the lower bound on the Laplacian is used. -/
theorem power_test (h : HasScalarEnergy μ z D G q S)
    (ha : 0 ≤ A) (lap : ∀ x, -A ≤ D x) (hp : 2 ≤ p) :
    (p - 1) * (∫ x, z x ^ (p - 2) * G x ∂μ) ≤ A * (∫ x, z x ^ p ∂μ) := by
  have green := h.green _ (smooth_positive_power (p - 1))
  simp_rw [Real.deriv_rpow_const, show p - 1 - 1 = p - 2 by ring, mul_assoc,
    integral_const_mul] at green
  rw [green, ← integral_const_mul]
  have cv (r : ℝ) (hr : 0 ≤ r) : Continuous (fun x => z x ^ r) :=
    (Real.continuous_rpow_const hr).comp h.continuous
  have ci : Continuous (fun x => z x ^ (p - 1) * -D x) :=
    (cv _ (by linarith)).mul h.laplacian.neg
  have cj : Continuous (fun x => A * z x ^ p) := continuous_const.mul (cv _ (by linarith))
  refine integral_mono (ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun x => ?_
  rw [mul_comm]
  exact mul_le_mul (by linarith [lap x])
    (Real.rpow_le_rpow_of_exponent_le (h.lower x) (by linarith))
    (Real.rpow_nonneg (zero_le_one.trans (h.lower x)) _) ha

end HasScalarEnergy

end MeasureTheory
