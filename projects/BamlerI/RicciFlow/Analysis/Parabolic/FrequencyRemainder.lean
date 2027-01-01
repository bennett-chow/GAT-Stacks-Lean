/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Energy.DirichletQuotient

/-!
# Frequency bounds with a Dirichlet-energy remainder

A reusable pointwise extension of the pinned integral frequency estimate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open MeasureTheory
namespace DifferentialGeometry.Analysis

/-- Frequency control allowing the actual moving-metric Dirichlet remainder. -/
theorem integral_frequency_bounds_with_remainder
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (u z V R : C(X, ℝ)) {energy dirichlet : ℝ → ℝ} {t A K C r : ℝ}
    (henergy : energy t = ∫ x, (u x) ^ 2 ∂μ) (hpositive : 0 < energy t)
    (hdirichlet : dirichlet t = ∫ x, z x * u x ∂μ) (hDnonneg : 0 ≤ dirichlet t)
    (hE : HasDerivAt energy
      (-2 * dirichlet t + ∫ x, (2 * V x - R x) * (u x) ^ 2 ∂μ) t)
    (hD : HasDerivAt dirichlet
      (-2 * (∫ x, (z x) ^ 2 ∂μ) + 2 * (∫ x, z x * (V x * u x) ∂μ) + r) t)
    (hr : r ≤ C * dirichlet t)
    (hA : 0 ≤ A) (hV : ∀ x, |V x| ≤ A) (hR : ∀ x, R x ≤ K) :
    (deriv dirichlet t * energy t - dirichlet t * deriv energy t) / (energy t) ^ 2 ≤
      (K + C) * (dirichlet t / energy t) + A ^ 2 / 2 ∧
    -(2 * (dirichlet t / energy t) + (2 * A + K)) * energy t ≤ deriv energy t := by
  let d₀ : ℝ → ℝ := fun s => dirichlet s - r * (s - t)
  have hd₀ : d₀ t = dirichlet t := by simp [d₀]
  have hd : HasDerivAt d₀
      (-2 * (∫ x, (z x) ^ 2 ∂μ) + 2 * (∫ x, z x * (V x * u x) ∂μ)) t := by
    convert hD.sub (((hasDerivAt_id t).sub_const t).const_mul r) using 1 <;> simp [d₀, Pi.sub_def]
  obtain ⟨hN, hElower⟩ := integral_frequency_differential_bounds μ u z V R
    henergy hpositive (hd₀.trans hdirichlet) (hd₀.symm ▸ hDnonneg)
    (hd₀.symm ▸ hE) hd hA hV hR
  rw [hd₀] at hN hElower
  refine ⟨?_, hElower⟩
  have hrem := div_le_div_of_nonneg_right hr hpositive.le
  rw [hD.deriv, hd.deriv] at *
  calc
    _ = ((-2 * (∫ x, (z x) ^ 2 ∂μ) + 2 * (∫ x, z x * (V x * u x) ∂μ)) *
        energy t - dirichlet t * deriv energy t) / (energy t) ^ 2 + r / energy t := by
      field_simp
      ring
    _ ≤ K * (dirichlet t / energy t) + A ^ 2 / 2 + C * dirichlet t / energy t :=
      add_le_add hN hrem
    _ = _ := by ring

end DifferentialGeometry.Analysis
