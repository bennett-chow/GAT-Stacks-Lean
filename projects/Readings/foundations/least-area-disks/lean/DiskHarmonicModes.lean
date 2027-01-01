/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # Energy of one real harmonic Fourier mode on a disk -/

noncomputable section
open MeasureTheory Real

namespace RicciFlow.Geometry.DiskHarmonicModes

/-- The cosine mode of positive frequency n+1, written in polar coordinates. -/
def mode (n : ℕ) (a r θ : ℝ) : ℝ :=
  a * r ^ (n + 1) * Real.cos ((n + 1 : ℝ) * θ)

-- BEGIN READER derivatives
theorem derivatives (n : ℕ) (a r θ : ℝ) :
    HasDerivAt (fun s => mode n a s θ)
      (a * (n + 1 : ℝ) * r ^ n * Real.cos ((n + 1 : ℝ) * θ)) r ∧
    HasDerivAt (fun t => mode n a r t)
      (-(a * (n + 1 : ℝ) * r ^ (n + 1) * Real.sin ((n + 1 : ℝ) * θ))) θ := by
  constructor
  · convert (((hasDerivAt_pow (n + 1) r).const_mul a).mul_const
      (Real.cos ((n + 1 : ℝ) * θ))) using 1
    · simp [mode]
    · ring_nf
      simp
      ring
  · have ht := (Real.hasDerivAt_cos ((n + 1 : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (n + 1 : ℝ))
    convert ht.const_mul (a * r ^ (n + 1)) using 1
    · simp [mode]
    · ring
-- END READER derivatives

/-- Half the squared polar gradient, including the polar area factor r. -/
def density (n : ℕ) (a r θ : ℝ) : ℝ :=
  r / 2 * ((deriv (fun s => mode n a s θ) r) ^ 2 +
    ((deriv (fun t => mode n a r t) θ) / r) ^ 2)

-- BEGIN READER polar_density
theorem polar_density (n : ℕ) (a r θ : ℝ) :
    density n a r θ = (a * (n + 1 : ℝ)) ^ 2 / 2 * r ^ (2 * n + 1) := by
  unfold density
  rw [(derivatives n a r θ).1.deriv, (derivatives n a r θ).2.deriv]
  by_cases h : r = 0
  · simp [h]
  have hv : - (a * (n + 1 : ℝ) * r ^ (n + 1) * Real.sin ((n + 1 : ℝ) * θ)) / r =
      - (a * (n + 1 : ℝ) * r ^ n * Real.sin ((n + 1 : ℝ) * θ)) := by
    rw [pow_succ]; field_simp
  have hp : r ^ (2 * n + 1) = (r ^ n)^2 * r := by
    rw [pow_succ r (2*n), two_mul n, pow_add, pow_two]
  rw [hv, hp]
  nlinarith only [congrArg (fun v : ℝ => r / 2 * (a * (n + 1 : ℝ) * r ^ n) ^ 2 * v)
    (Real.sin_sq_add_cos_sq ((n + 1 : ℝ) * θ))]
-- END READER polar_density

/-- The energy inside the concentric disk of radius R, in polar coordinates. -/
def energy (n : ℕ) (a R : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), density n a r θ

-- BEGIN READER radial_energy
theorem radial_energy (n : ℕ) (a R : ℝ) :
    energy n a R = Real.pi / 2 * (n + 1 : ℝ) * a ^ 2 * R ^ (2 * (n + 1)) := by
  unfold energy
  simp_rw [polar_density]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp_rw [← mul_assoc]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hexp : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
  have hpos : 0 < 2 * (n + 1) := by omega
  rw [hexp, zero_pow hpos.ne', sub_zero]
  push_cast
  field_simp
  ring
-- END READER radial_energy

-- BEGIN READER fixed_energy
theorem fixed_energy (n : ℕ) :
    energy n (1 / Real.sqrt (n + 1 : ℝ)) 1 = Real.pi / 2 := by
  rw [radial_energy]
  have h : 0 < (n + 1 : ℝ) := by positivity
  rw [one_pow, mul_one, div_pow, one_pow, Real.sq_sqrt h.le]
  field_simp
-- END READER fixed_energy

-- BEGIN READER energy_fraction
theorem energy_fraction (n : ℕ) (a R : ℝ) :
    energy n a R = energy n a 1 * R ^ (2 * (n + 1)) := by
  rw [radial_energy, radial_energy, one_pow, mul_one]
-- END READER energy_fraction

-- BEGIN READER boundary_amplitude
theorem boundary_amplitude (n : ℕ) (θ : ℝ) :
    |mode n (1 / Real.sqrt (n + 1 : ℝ)) 1 θ| ≤ 1 / Real.sqrt (n + 1 : ℝ) := by
  simp only [mode, one_pow, mul_one, abs_mul]
  have ha : 0 ≤ 1 / Real.sqrt (n + 1 : ℝ) := by positivity
  rw [abs_of_nonneg ha]
  exact mul_le_of_le_one_right ha (Real.abs_cos_le_one _)
-- END READER boundary_amplitude

-- BEGIN READER amplitude_tends_to_zero
theorem amplitude_tends_to_zero :
    Filter.Tendsto (fun n : ℕ => 1 / Real.sqrt (n + 1 : ℝ)) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h)
-- END READER amplitude_tends_to_zero

-- BEGIN READER poisson_kernel_floor
theorem poisson_kernel_floor {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) :
    0 < (1 - r) / (1 + r) ∧
      (1 - r) / (1 + r) ≤ (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
  have hd : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr h1),
      mul_nonneg h0 (sub_nonneg.mpr (Real.cos_le_one θ))]
  have hsum : 0 < 1 + r := by linarith
  refine ⟨div_pos (sub_pos.mpr h1) hsum, (div_le_div_iff₀ hsum hd).2 ?_⟩
  have hu : 1 - 2 * r * Real.cos θ + r ^ 2 ≤ (1 + r)^2 := by
    have hc : 0 ≤ Real.cos θ + 1 := by linarith [Real.neg_one_le_cos θ]
    nlinarith [mul_nonneg h0 hc]
  calc
    _ ≤ (1 - r) * (1 + r)^2 := mul_le_mul_of_nonneg_left hu (by linarith)
    _ = _ := by ring
-- END READER poisson_kernel_floor
end RicciFlow.Geometry.DiskHarmonicModes
